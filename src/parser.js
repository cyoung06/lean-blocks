'use strict';
// ============================================================================
// parser.js — a Lean-flavoured surface syntax for libraries.
// Commands: inductive, def, theorem, axiom, namespace/end, open,
//           infix/infixl/infixr/prefix notation. Terms: application, fun,
//           ∀/Π binders, arrows, let, named arguments (x := e), holes.
// There are no numerals and no built-in notation: `=` etc. are declared.
// ============================================================================

class ParseError extends Error { constructor(msg, tok) { super(msg); this.line = tok ? tok.line : 0; this.col = tok ? tok.col : 0 } }

const KEYWORDS = new Set(['inductive', 'where', 'def', 'theorem', 'lemma', 'axiom', 'namespace', 'end', 'open', 'fun', 'let', 'Prop', 'Type', 'Sort', 'import', 'infix', 'infixl', 'infixr', 'prefix', 'section', 'sorry', 'example', 'world']);
const COMMANDS = new Set(['inductive', 'def', 'theorem', 'lemma', 'axiom', 'namespace', 'end', 'open', 'import', 'infix', 'infixl', 'infixr', 'prefix', 'section', 'example', 'world']);
const FIXED_SYMS = [':=', '=>', '->', '→', '∀', '(', ')', '{', '}', ':', ',', '|', '@', '_', '?', ';', '*', 'λ', '↦'];

const isIdStart = c => /[\p{L}_]/u.test(c) && c !== 'λ';
const isIdRest = c => /[\p{L}\p{N}_'!?₀-₉ₐ-ₜ]/u.test(c) && c !== 'λ';

class Parser {
  constructor(src, ops = []) {
    this.src = src; this.pos = 0; this.ops = ops; this.cache = new Map(); this.layout = [null];
    this.lineStarts = [0];
    for (let i = 0; i < src.length; i++) if (src[i] === '\n') this.lineStarts.push(i + 1);
    this.lastLine = -1;
  }
  lc(p) { let lo = 0, hi = this.lineStarts.length - 1; while (lo < hi) { const m = (lo + hi + 1) >> 1; if (this.lineStarts[m] <= p) lo = m; else hi = m - 1 } return { line: lo + 1, col: p - this.lineStarts[lo] } }
  skipWs(p) {
    const s = this.src;
    for (;;) {
      while (p < s.length && /\s/.test(s[p])) p++;
      if (s.startsWith('--', p)) { while (p < s.length && s[p] !== '\n') p++; continue }
      if (s.startsWith('/-', p)) { let depth = 1; p += 2; while (p < s.length && depth) { if (s.startsWith('/-', p)) { depth++; p += 2 } else if (s.startsWith('-/', p)) { depth--; p += 2 } else p++ } continue }
      return p;
    }
  }
  scan(p0) {
    const key = p0;
    if (this.cache.has(key)) return this.cache.get(key);
    const s = this.src;
    const p = this.skipWs(p0);
    const { line, col } = this.lc(p);
    const prevNl = s.slice(p0, p).includes('\n') || p === this.skipWs(0);
    let tok;
    if (p >= s.length) tok = { k: 'eof', v: '', start: p, end: p };
    else {
      const c = s[p];
      // user operators (longest match first)
      let best = null;
      for (const o of this.ops) if (s.startsWith(o.sym, p) && (!best || o.sym.length > best.sym.length)) best = o;
      const fixed = FIXED_SYMS.filter(x => s.startsWith(x, p)).sort((a, b) => b.length - a.length)[0];
      if (best && fixed && fixed.length > best.sym.length) best = null;
      if (best && !(isIdStart(best.sym[0]) && isIdRest(s[p + best.sym.length] || ' '))) tok = { k: 'op', v: best.sym, op: best, start: p, end: p + best.sym.length };
      else if (c === '"') { let e = p + 1; while (e < s.length && s[e] !== '"') e++; tok = { k: 'str', v: s.slice(p + 1, e), start: p, end: e + 1 } }
      else if (/[0-9]/.test(c)) { let e = p; while (e < s.length && /[0-9]/.test(s[e])) e++; tok = { k: 'num', v: s.slice(p, e), start: p, end: e } }
      else if (isIdStart(c)) {
        let e = p;
        for (;;) { while (e < s.length && isIdRest(s[e])) e++; if (s[e] === '.' && isIdStart(s[e + 1] || ' ')) { e++; continue } break }
        const v = s.slice(p, e);
        tok = { k: v === '_' ? 'sym' : KEYWORDS.has(v) ? 'kw' : 'id', v, start: p, end: e };
      } else {
        const sym = FIXED_SYMS.filter(x => s.startsWith(x, p)).sort((a, b) => b.length - a.length)[0];
        if (!sym) throw new ParseError(`unexpected character '${c}'`, { line, col });
        tok = { k: 'sym', v: sym === '->' ? '→' : sym === 'λ' ? 'fun' : sym === '↦' ? '=>' : sym, start: p, end: p + sym.length };
        if (tok.v === 'fun') tok.k = 'kw';
      }
    }
    tok.line = line; tok.col = col; tok.nl = prevNl;
    this.cache.set(key, tok);
    return tok;
  }
  peek() { return this.scan(this.pos) }
  next() { const t = this.peek(); this.pos = t.end; return t }
  is(v, k) { const t = this.peek(); return t.v === v && (!k || t.k === k) && t.k !== 'str' }
  accept(v) { if (this.is(v)) return this.next(); return null }
  expect(v) { const t = this.peek(); if (t.v !== v || t.k === 'str') throw new ParseError(`expected '${v}' but found '${t.v || 'end of file'}'`, t); return this.next() }
  ident() { const t = this.peek(); if (t.k !== 'id' && !(t.k === 'sym' && t.v === '_')) throw new ParseError(`expected a name but found '${t.v || 'end of file'}'`, t); return this.next() }
  addOp(o) { this.ops.push(o); this.cache.clear() }

  // layout: a token starting a new line at or left of the current layout
  // column ends the term (used for `let` blocks and new commands).
  stops(t) {
    if (t.k === 'eof') return true;
    if (t.k === 'kw' && COMMANDS.has(t.v) && t.nl) return true;
    const col = this.layout[this.layout.length - 1];
    return col !== null && t.nl && t.col <= col;
  }
  withLayout(col, f) { this.layout.push(col); try { return f() } finally { this.layout.pop() } }

  // ---------------- commands ----------------
  // skip to the next command keyword at the start of a line
  recover() { for (;;) { const t = this.peek(); if (t.k === 'eof' || (t.k === 'kw' && COMMANDS.has(t.v) && t.nl && t.start > this.errAt)) return; this.pos = t.end } }
  parseFile() {
    const cmds = [];
    while (this.peek().k !== 'eof') cmds.push(this.command());
    return cmds;
  }
  command() {
    const t = this.peek();
    const at = { line: t.line, start: t.start };
    const gap = this.src.slice(this.prevEnd || 0, t.start);
    const dm = [...gap.matchAll(/\/--([\s\S]*?)-\//g)].pop();
    const doc = dm ? dm[1].trim() : null;
    const fin = c => { c.line = at.line; c.start = at.start; c.end = this.peek().k === 'eof' ? this.src.length : this.peek().start; c.text = this.src.slice(c.start, c.end).replace(/\/--[\s\S]*?-\/\s*$/, '').trimEnd(); c.doc = doc; this.prevEnd = this.pos; return c };
    if (t.k !== 'kw') throw new ParseError(`expected a command (def, theorem, inductive, …) but found '${t.v}'`, t);
    this.next();
    switch (t.v) {
      case 'import': while (!this.peek().nl && this.peek().k !== 'eof') this.next(); return fin({ k: 'import' });
      case 'namespace': return fin({ k: 'namespace', name: this.ident().v });
      case 'world': {
        const nt = this.next(); if (nt.k !== 'str') throw new ParseError('expected a quoted world name', nt);
        const flags = []; while (!this.peek().nl && (this.peek().k === 'id' || this.peek().k === 'kw')) flags.push(this.next().v);
        return fin({ k: 'world', name: nt.v, flags });
      }
      case 'section': if (this.peek().k === 'id' && !this.peek().nl) this.next(); return fin({ k: 'section' });
      case 'end': { const n = (this.peek().k === 'id' && !this.peek().nl) ? this.next().v : null; return fin({ k: 'end', name: n }) }
      case 'open': {
        const ns = this.ident().v; let names = null;
        if (this.is('(') && !this.peek().nl) { this.next(); names = []; while (!this.is(')')) names.push(this.ident().v); this.expect(')') }
        return fin({ k: 'open', ns, names });
      }
      case 'infix': case 'infixl': case 'infixr': case 'prefix': {
        this.expect(':'); const pt = this.next(); const prec = pt.v === 'max' ? 1024 : +pt.v;
        if (!(prec >= 0)) throw new ParseError('expected a precedence', pt);
        const st = this.next(); if (st.k !== 'str') throw new ParseError('expected a quoted symbol', st);
        this.expect('=>'); const fn = this.ident().v;
        const op = { kind: t.v, sym: st.v.trim(), prec, fnName: fn };
        this.addOp(op);
        return fin({ k: 'notation', op });
      }
      case 'axiom': {
        const name = this.ident().v; const binders = this.binders(); this.expect(':');
        const type = this.withLayout(0, () => this.term());
        return fin({ k: 'axiom', name, binders, type });
      }
      case 'def': case 'theorem': case 'lemma': case 'example': {
        const name = t.v === 'example' ? '_example' : this.ident().v; const binders = this.binders();
        let type = null; if (this.accept(':')) type = this.withLayout(0, () => this.term());
        let body = null;
        if (this.accept(':=')) {
          if (this.is('sorry') || this.is('?')) { const h = this.next(); if (h.v === '?' && this.peek().k === 'id' && !this.peek().nl) this.next(); body = null }
          else body = this.withLayout(0, () => this.term());
        }
        return fin({ k: t.v === 'def' ? 'def' : 'theorem', name, binders, type, body });
      }
      case 'inductive': {
        const name = this.ident().v; const binders = this.binders();
        let type = null; if (this.accept(':')) type = this.withLayout(0, () => this.term());
        this.expect('where');
        const ctors = [];
        while (this.is('|')) {
          this.next(); const cn = this.ident().v; const cb = this.binders();
          let ct = null; if (this.accept(':')) ct = this.withLayout(0, () => this.term());
          ctors.push({ name: cn, binders: cb, type: ct });
        }
        return fin({ k: 'inductive', name, binders, type, ctors });
      }
    }
    throw new ParseError(`unexpected '${t.v}'`, t);
  }
  binders() {
    const bs = [];
    for (;;) {
      const t = this.peek();
      if (t.v !== '(' && t.v !== '{') break;
      const close = t.v === '(' ? ')' : '}'; const bi = t.v === '(' ? 'default' : 'implicit';
      this.next(); const names = [];
      while (!this.is(':')) names.push(this.ident().v);
      this.expect(':'); const type = this.withLayout(null, () => this.term()); this.expect(close);
      for (const n of names) bs.push({ name: n, type, bi });
    }
    return bs;
  }

  // ---------------- terms (Pratt) ----------------
  term(minPrec = 0) {
    let left = this.lead();
    for (;;) {
      const t = this.peek();
      if (this.stops(t)) break;
      if (t.k === 'sym' && t.v === '→') {
        if (25 < minPrec) break;
        this.next(); const rhs = this.term(25);
        left = { k: 'arrow', dom: left, cod: rhs, at: t }; continue;
      }
      if (t.k === 'op' && t.op.kind !== 'prefix') {
        const o = t.op; if (o.prec < minPrec) break;
        this.next(); const rhs = this.term(o.kind === 'infixr' ? o.prec : o.prec + 1);
        left = { k: 'app', fn: { k: 'id', name: o.fnName, at: t }, args: [{ term: left }, { term: rhs }], at: t }; continue;
      }
      if (this.canStartArg(t) && 1024 >= minPrec) {
        const args = [];
        while (!this.stops(this.peek()) && this.canStartArg(this.peek())) args.push(this.arg());
        left = left.k === 'app' && !left.closed ? { ...left, args: [...left.args, ...args] } : { k: 'app', fn: left, args, at: t };
        continue;
      }
      break;
    }
    return left;
  }
  canStartArg(t) {
    if (t.k === 'id') return true;
    if (t.k === 'op' && t.op.kind === 'prefix') return true;
    if (t.k === 'kw') return ['fun', 'Prop', 'Type', 'Sort'].includes(t.v);
    if (t.k === 'sym') return ['(', '_', '?', '@'].includes(t.v);
    return false;
  }
  arg() {
    const t = this.peek();
    if (t.v === '(' && t.k === 'sym') {
      const save = this.pos; this.next();
      const n = this.peek();
      if (n.k === 'id') { this.next(); if (this.is(':=')) { this.next(); const v = this.withLayout(null, () => this.term()); this.expect(')'); return { named: n.v, term: v } } }
      this.pos = save;
    }
    return { term: this.lead(true) };
  }
  binderGroup(allowBare) {
    // returns list of {name, type|null, bi}
    const out = [];
    for (;;) {
      const t = this.peek();
      if (t.v === '(' || t.v === '{') {
        const close = t.v === '(' ? ')' : '}'; const bi = t.v === '(' ? 'default' : 'implicit';
        this.next(); const names = [];
        while (!this.is(':') && !this.is(close)) names.push(this.ident().v);
        let type = null; if (this.accept(':')) type = this.withLayout(null, () => this.term());
        this.expect(close);
        names.forEach(n => out.push({ name: n, type, bi }));
      } else if (allowBare && (t.k === 'id' || (t.k === 'sym' && t.v === '_'))) {
        const names = [];
        while (this.peek().k === 'id' || (this.peek().k === 'sym' && this.peek().v === '_')) names.push(this.next().v);
        let type = null;
        if (this.is(':')) { this.next(); type = this.withLayout(null, () => this.term()) }
        names.forEach(n => out.push({ name: n, type, bi: 'default' }));
        if (type) break;
      } else break;
    }
    return out;
  }
  lead(argMode = false) {
    const t = this.peek();
    if (t.k === 'eof') throw new ParseError('unexpected end of file', t);
    if (t.k === 'kw') {
      switch (t.v) {
        case 'fun': {
          this.next(); const bs = this.binderGroup(true);
          if (!bs.length) throw new ParseError('expected binders after fun', this.peek());
          this.expect('=>'); const body = this.term(0);
          return { k: 'fun', binders: bs, body, at: t };
        }
        case 'let': {
          this.next(); const name = this.ident().v; let type = null;
          if (this.accept(':')) type = this.withLayout(t.col, () => this.term());
          this.expect(':=');
          const val = this.withLayout(t.col, () => this.term());
          this.accept(';');
          const body = this.term(0);
          return { k: 'let', name, type, val, body, at: t };
        }
        case 'Prop': this.next(); return { k: 'sort', l: 0, at: t };
        case 'Type': {
          this.next(); const n = this.peek();
          if (!argMode && n.k === 'num' && !n.nl) { this.next(); return { k: 'sort', l: +n.v + 1, at: t } }
          if (!argMode && n.v === '*' && !n.nl) { this.next(); return { k: 'sort', l: SORT_STAR, at: t } }
          return { k: 'sort', l: 1, at: t };
        }
        case 'Sort': {
          this.next(); const n = this.next();
          if (n.v === '*') return { k: 'sort', l: SORT_STAR, at: t };
          if (n.k === 'num') return { k: 'sort', l: +n.v, at: t };
          throw new ParseError('expected Sort n or Sort*', n);
        }
        case 'sorry': this.next(); return { k: 'shole', name: 'sorry', at: t };
      }
      throw new ParseError(`unexpected keyword '${t.v}'`, t);
    }
    if (t.k === 'num') throw new ParseError('numerals are not built in — everything is defined in the library', t);
    if (t.k === 'op' && t.op.kind === 'prefix') {
      this.next(); const a = this.term(t.op.prec);
      return { k: 'app', fn: { k: 'id', name: t.op.fnName, at: t }, args: [{ term: a }], at: t, closed: true };
    }
    if (t.k === 'id') { this.next(); return { k: 'id', name: t.v, at: t } }
    if (t.k === 'sym') {
      switch (t.v) {
        case '_': this.next(); return { k: 'hole', at: t };
        case '?': { this.next(); let name = '_'; if (this.peek().k === 'id' && this.peek().start === t.end) name = this.next().v; return { k: 'shole', name, at: t } }
        case '@': { this.next(); const n = this.ident(); return { k: 'id', name: n.v, explicit: true, at: t } }
        case '∀': {
          this.next(); const bs = this.binderGroup(true); this.expect(',');
          const body = this.term(0);
          return { k: 'pi', binders: bs, body, at: t };
        }
        case '(': case '{': {
          // binder group followed by → ?   (x y : A) → B   /  {x : A} → B
          const save = this.pos;
          const close = t.v === '(' ? ')' : '}';
          this.next();
          const names = [];
          while (this.peek().k === 'id' || (this.peek().k === 'sym' && this.peek().v === '_')) names.push(this.next().v);
          if (names.length && this.is(':')) {
            this.next();
            const type = this.withLayout(null, () => this.term());
            this.expect(close);
            if (this.is('→')) {
              this.next(); const body = this.term(25);
              return { k: 'pi', binders: names.map(n => ({ name: n, type, bi: close === ')' ? 'default' : 'implicit' })), body, at: t };
            }
            if (close === ')' && names.length === 1) return { k: 'ascribe', term: { k: 'id', name: names[0], at: t }, type, at: t, closed: true };
            throw new ParseError('expected → after binder', this.peek());
          }
          this.pos = save;
          if (close === '}') throw new ParseError('unexpected {', t);
          this.next();
          const e = this.withLayout(null, () => this.term());
          if (this.accept(':')) { const ty = this.withLayout(null, () => this.term()); this.expect(')'); return { k: 'ascribe', term: e, type: ty, at: t, closed: true } }
          this.expect(')');
          return e.k === 'app' ? { ...e, closed: true } : e;
        }
      }
    }
    throw new ParseError(`unexpected '${t.v}'`, t);
  }
}
