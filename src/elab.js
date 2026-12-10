'use strict';
// ============================================================================
// elab.js — elaborates parsed commands into the environment.
// Implicit arguments are solved by unification; every finished declaration
// is re-checked by the kernel (kernelCheck) before it is added.
// ============================================================================

class ElabError extends Error { constructor(msg, at) { super(msg); this.line = at ? at.line : 0; this.col = at ? at.col : 0 } }

// Name resolution state for one library load.
class Scope {
  constructor() { this.ns = []; this.opens = []; this.allNs = new Set(); this.world = null; this.worlds = [] }
  prefix() { return this.ns.join('.') }
}
function resolveGlobal(name, sc) {
  const cands = [];
  for (let i = sc.ns.length; i >= 0; i--) { const p = sc.ns.slice(0, i).join('.'); cands.push(p ? p + '.' + name : name) }
  for (const c of cands) if (ENV.get(c)) return c;
  for (const o of sc.opens) {
    if (o.names && !o.names.includes(name.split('.')[0])) continue;
    for (let i = sc.ns.length; i >= 0; i--) {
      const p = sc.ns.slice(0, i).join('.');
      const c = (p ? p + '.' : '') + o.ns + '.' + name;
      if (ENV.get(c)) return c;
    }
  }
  return null;
}
// display scope: every namespace ever entered is treated as open
function computeDisplayNames(sc) {
  const disp = { ns: [], opens: sc.opens.slice() };
  const nsList = [...sc.allNs];
  ENV.display = new Map();
  const resolveDisp = n => {
    if (ENV.get(n)) return n;
    for (const ns of nsList) if (ENV.get(ns + '.' + n)) return ns + '.' + n;
    for (const o of disp.opens) {
      if (o.names && !o.names.includes(n.split('.')[0])) continue;
      for (const ns of ['', ...nsList]) { const c = (ns ? ns + '.' : '') + o.ns + '.' + n; if (ENV.get(c)) return c }
    }
    return null;
  };
  for (const d of ENV.list) {
    const parts = d.name.split('.');
    let best = d.name;
    for (let k = 1; k <= parts.length; k++) { const cand = parts.slice(parts.length - k).join('.'); if (resolveDisp(cand) === d.name) { best = cand; break } }
    ENV.display.set(d.name, best);
  }
}

// --------------------------- term elaboration ------------------------------
// cx: { ids: [fvar ids], names: [{name, fv}] , sc }
function cxPush(cx, name, fv) { return { ids: [...cx.ids, fv.id], names: [...cx.names, { name, fv }], sc: cx.sc } }
function lookupLocal(cx, name) { for (let i = cx.names.length - 1; i >= 0; i--) if (cx.names[i].name === name) return cx.names[i].fv; return null }

function ensureHasType(term, exp, at, what) {
  const t = inferType(term);
  if (!isDefEq(t, exp, true)) throw new ElabError(`type mismatch${what ? ' in ' + what : ''}:\n  ${pp(term)}\nhas type\n  ${pp(t)}\nbut is expected to have type\n  ${pp(exp)}`, at);
}
function elabType(e, cx) { const t = elab(e, null, cx); ensureSort(inferType(t)); return t }

function elab(e, exp, cx) {
  switch (e.k) {
    case 'sort': { const s = Sort(e.l); if (exp) ensureHasType(s, exp, e.at); return s }
    case 'hole': return newMeta(exp || newMeta(Sort(META_SORT), cx.ids, { name: 'τ' }), cx.ids, { name: '_' });
    case 'shole': throw new ElabError('holes (? / sorry) are only allowed as a whole proof body', e.at);
    case 'id': case 'app': {
      const fnE = e.k === 'id' ? e : e.fn;
      let head, explicit = false;
      if (fnE.k === 'id') {
        explicit = !!fnE.explicit;
        const lv = !fnE.explicit && lookupLocal(cx, fnE.name);
        if (lv) head = lv;
        else {
          const g = resolveGlobal(fnE.name, cx.sc);
          if (!g) throw new ElabError(`unknown identifier '${fnE.name}'`, fnE.at);
          head = Const(g);
        }
      } else head = elab(fnE, null, cx);
      return elabApp(head, e.k === 'app' ? e.args : [], exp, cx, explicit, e.at);
    }
    case 'fun': {
      let expT = exp; const xs = []; let cx2 = cx;
      for (const b of e.binders) {
        let dom = null, pi = null;
        if (expT) { const w = whnf(instMV(expT)); if (w.t === 'pi') { pi = w; dom = w.dom } }
        if (b.type) {
          const bt = elabType(b.type, cx2);
          if (dom && !isDefEq(dom, bt)) throw new ElabError(`binder ${b.name} is annotated with ${pp(bt)} but ${pp(dom)} was expected`, e.at);
          dom = bt;
        }
        if (!dom) dom = newMeta(Sort(META_SORT), cx2.ids, { name: 'τ' });
        const x = newFVar(b.name, headBeta(instMV(dom)), null, b.bi);
        xs.push(x); cx2 = cxPush(cx2, b.name, x);
        expT = pi ? instantiate(pi.body, x) : null;
      }
      const body = elab(e.body, expT, cx2);
      const r = mkLam(xs, body);
      if (exp) ensureHasType(r, exp, e.at);
      return r;
    }
    case 'pi': {
      const xs = []; let cx2 = cx;
      for (const b of e.binders) {
        const dom = b.type ? elabType(b.type, cx2) : newMeta(Sort(META_SORT), cx2.ids, { name: 'τ' });
        const x = newFVar(b.name, dom, null, b.bi); xs.push(x); cx2 = cxPush(cx2, b.name, x);
      }
      const body = elabType(e.body, cx2);
      const r = mkPi(xs, body);
      if (exp) ensureHasType(r, exp, e.at);
      return r;
    }
    case 'arrow': {
      const d = elabType(e.dom, cx), c = elabType(e.cod, cx);
      const r = Pi('_', d, c);
      if (exp) ensureHasType(r, exp, e.at);
      return r;
    }
    case 'let': {
      const ty = e.type ? elabType(e.type, cx) : null;
      const v = elab(e.val, ty, cx);
      const T = ty || instMV(inferType(v));
      const x = newFVar(e.name, T, v);
      const body = elab(e.body, exp, cxPush(cx, e.name, x));
      return Let(e.name, T, v, abstract(body, x.id));
    }
    case 'ascribe': {
      const T = elabType(e.type, cx);
      const v = elab(e.term, T, cx);
      ensureHasType(v, T, e.at);
      if (exp) ensureHasType(v, exp, e.at);
      return v;
    }
  }
  throw new ElabError('cannot elaborate ' + e.k, e.at);
}

function elabApp(head, args, exp, cx, explicit, at) {
  const positional = args.filter(a => !a.named).map(a => a.term);
  const named = new Map(args.filter(a => a.named).map(a => [a.named, a.term]));
  let f = head, ty = inferType(head), pi = 0;
  let pending = [];
  const flush = () => {
    for (const p of pending) {
      const dom = instMV(p.dom);
      const v = elab(p.arg, dom, cx);
      if (!isDefEq(p.meta, v)) throw new ElabError(`argument ${p.name} of ${pp(head)}: ${pp(v)} does not fit`, p.arg.at || at);
      processPostponed(false);
    }
    pending = [];
  };
  for (;;) {
    let w = ty.t === 'pi' ? ty : whnf(instMV(ty));
    if (w.t !== 'pi' && pending.length && (pi < positional.length || named.size)) { flush(); w = whnf(instMV(ty)) }
    if (w.t !== 'pi') break;
    if (named.has(w.name)) {
      const m = newMeta(w.dom, cx.ids, { name: w.name });
      pending.push({ arg: named.get(w.name), meta: m, dom: w.dom, name: w.name }); named.delete(w.name);
      f = App(f, m); ty = instantiate(w.body, m); continue;
    }
    if (w.bi === 'implicit' && !explicit) {
      const m = newMeta(w.dom, cx.ids, { name: w.name });
      f = App(f, m); ty = instantiate(w.body, m); continue;
    }
    if (pi < positional.length) {
      const m = newMeta(w.dom, cx.ids, { name: w.name });
      pending.push({ arg: positional[pi++], meta: m, dom: w.dom, name: w.name });
      f = App(f, m); ty = instantiate(w.body, m); continue;
    }
    break;
  }
  if (pi < positional.length) throw new ElabError(`${pp(head)} is applied to too many arguments`, at);
  if (named.size) throw new ElabError(`${pp(head)} has no argument named '${[...named.keys()][0]}'`, at);
  if (exp) { const s = snapshot(); if (!isDefEq(ty, exp, true)) restore(s) }
  flush();
  if (exp) ensureHasType(f, exp, at, pp(head));
  return f;
}

function finishTerm(t, at, what) {
  const failed = processPostponed(true);
  if (failed.length) { const c = failed[0]; throw new ElabError(`cannot unify ${pp(c.a)} with ${pp(c.b)}${what ? ' in ' + what : ''}`, at) }
  t = instMV(t);
  if (t.mv) {
    const ms = [...collectMetas(t)].map(id => meta(id));
    throw new ElabError(`could not infer ${ms.map(m => '?' + m.name).join(', ')}${what ? ' in ' + what : ''} — add more arguments or annotations`, at);
  }
  return t;
}

// --------------------------- commands ------------------------------------
function elabBinders(bs, cx) {
  const xs = [];
  for (const b of bs) { const T = finishTerm(elabType(b.type, cx), b.type.at, 'binder ' + b.name); const x = newFVar(b.name, T, null, b.bi); xs.push(x); cx = cxPush(cx, b.name, x) }
  return { xs, cx };
}
// Load a whole library text into a fresh environment.
// Returns { env, decls:[...], errors:[...] }.
function loadLibrary(sources) {
  const env = new Env(); setEnv(env); resetState(); env.worlds = [];
  const sc = new Scope();
  const errors = [];
  const ops = [];
  for (const { name: file, text } of sources) {
    const P = new Parser(text, ops);
    for (;;) {
      let c = null;
      try { if (P.peek().k === 'eof') break; P.errAt = P.peek().start; c = P.command() }
      catch (e) { errors.push({ file, line: e.line || 0, msg: e.message }); try { P.recover() } catch (e2) { break } continue }
      try { elabCommand(c, sc, file) }
      catch (e) { errors.push({ file, line: e.line || c.line, msg: e.message, decl: c.name }); if (!(e instanceof ElabError || e instanceof TypeError_ || e instanceof ParseError)) console.error(e) }
    }
  }
  computeDisplayNames(sc);
  return { env, errors, scope: sc };
}
function qualify(sc, n) { const p = sc.prefix(); return p ? p + '.' + n : n }
function parseDoc(doc) {
  if (!doc) return null;
  const lines = doc.split('\n').map(l => l.trim());
  const hint = lines.filter(l => /^hint:/i.test(l)).map(l => l.replace(/^hint:\s*/i, '')).join(' ');
  const intro = lines.filter(l => !/^hint:/i.test(l)).join(' ').replace(/\s+/g, ' ').trim();
  return { intro, hint };
}
function elabCommand(c, sc, file) {
  if (c.k === 'world') { sc.world = { name: c.name, flags: c.flags, index: sc.worlds.length, doc: parseDoc(c.doc) }; sc.worlds.push(sc.world); ENV.worlds = sc.worlds; return }
  const before = ENV.list.length;
  try { return elabCommand_(c, sc, file) }
  finally {
    for (let i = before; i < ENV.list.length; i++) {
      const d = ENV.list[i]; d.world = sc.world;
      if (i === before || (d.kind !== 'ctor' && !d.generated)) d.doc = d.doc || parseDoc(c.doc);
      if ((d.kind === 'thm' || d.kind === 'def') && !d.generated && sc.world && (c.doc || (sc.world.flags.includes('all') && d.kind === 'thm'))) d.isLevel = true;
    }
  }
}
function elabCommand_(c, sc, file) {
  const cx0 = { ids: [], names: [], sc };
  const src = { file, line: c.line, text: c.text };
  DEFEQ_FUEL = 0;
  switch (c.k) {
    case 'import': case 'section': return;
    case 'namespace': sc.ns.push(...c.name.split('.')); sc.allNs.add(sc.prefix()); return;
    case 'end': if (c.name) { const parts = c.name.split('.'); sc.ns.splice(sc.ns.length - parts.length, parts.length) } return;
    case 'open': {
      const full = resolveNamespace(c.ns, sc);
      sc.opens.push({ ns: full, names: c.names }); return;
    }
    case 'notation': {
      const g = resolveGlobal(c.op.fnName, sc);
      if (!g) throw new ElabError(`unknown identifier '${c.op.fnName}' in notation`, c);
      ENV.ops.push({ kind: c.op.kind, sym: c.op.sym, prec: c.op.prec, fn: g });
      return;
    }
    case 'axiom': {
      const name = qualify(sc, c.name);
      const { xs, cx } = elabBinders(c.binders, cx0);
      const T = finishTerm(elabType(c.type, cx), c.type.at, name);
      const type = mkPi(xs, T);
      kernelCheck(type, null);
      ENV.add({ name, kind: 'axiom', type, height: 0, src, paramCount: xs.length });
      return;
    }
    case 'def': case 'theorem': {
      const name = qualify(sc, c.name);
      const { xs, cx } = elabBinders(c.binders, cx0);
      let T = c.type ? finishTerm(elabType(c.type, cx), c.type.at, name) : null;
      if (!c.body) {
        if (!T) throw new ElabError('a statement without a proof needs a type', c);
        const type = mkPi(xs, T); kernelCheck(type, null);
        ENV.add({ name, kind: c.k === 'def' ? 'axiom' : 'thm', type, value: null, unproved: true, height: 0, src, paramCount: xs.length, isDef: c.k === 'def' });
        return;
      }
      let body = elab(c.body, T, cx);
      body = finishTerm(body, c.body.at, name);
      if (!T) T = finishTerm(inferType(body), c.body.at, name);
      const type = mkPi(xs, T), value = mkLam(xs, body);
      kernelCheck(type, value);
      if (c.name === '_example') return;
      ENV.add({ name, kind: c.k === 'def' ? 'def' : 'thm', type, value, height: c.k === 'def' ? constHeight(value) : 0, src, paramCount: xs.length });
      return;
    }
    case 'inductive': {
      const name = qualify(sc, c.name);
      const { xs, cx } = elabBinders(c.binders, cx0);
      const T = c.type ? finishTerm(elabType(c.type, cx), c.type.at, name) : Sort(1);
      // provisional constant so constructors can mention the type
      const tmp = ENV.add({ name, kind: 'ind', type: mkPi(xs, T), height: 0, provisional: true });
      const ctors = [];
      try {
        for (const k of c.ctors) {
          const cn = name + '.' + k.name;
          const r = elabBinders(k.binders, cx);
          const res = k.type ? elabType(k.type, r.cx) : mkApps(Const(name), xs);
          const ct = mkPi(r.xs, finishTerm(res, k.type ? k.type.at : c, cn));
          ctors.push({ name: cn, type: ct });
        }
      } finally { ENV.decls.delete(name); ENV.list.pop() }
      addInductive({ name, params: xs, type: T, ctors }, src);
      return;
    }
  }
}
function resolveNamespace(ns, sc) {
  for (let i = sc.ns.length; i >= 0; i--) {
    const p = sc.ns.slice(0, i).join('.'); const full = p ? p + '.' + ns : ns;
    if (ENV.list.some(d => d.name.startsWith(full + '.'))) return full;
  }
  return ns;
}
