'use strict';
// ============================================================================
// tt.js — a small dependent type theory with no built-in knowledge.
// Terms: sorts, constants, bound/free/meta variables, application, Π, λ, let.
// Everything else (numbers, equality, logic…) comes from inductive
// declarations written in the library language.
// ============================================================================

// Universe levels are plain integers: 0 = Prop, n+1 = Type n. Sorts are
// cumulative (Sort i ≤ Sort j when i ≤ j) and Prop is impredicative.
const SORT_STAR = 3;   // `Sort*` in source = Type 2
const REC_LEVEL = 4;   // large-elimination motives land in Type 3
const META_SORT = 6;   // the sort of not-yet-known types

// ---------- term constructors (with cached loose-bvar bound and flags) ------
const Sort = l => ({ t: 'sort', l, lb: 0, fv: false, mv: false });
const Const = n => ({ t: 'const', n, lb: 0, fv: false, mv: false });
const BVar = i => ({ t: 'bvar', i, lb: i + 1, fv: false, mv: false });
const FVar = id => ({ t: 'fvar', id, lb: 0, fv: true, mv: false });
const MVar = id => ({ t: 'mvar', id, lb: 0, fv: false, mv: true });
const App = (f, a) => ({ t: 'app', f, a, lb: Math.max(f.lb, a.lb), fv: f.fv || a.fv, mv: f.mv || a.mv });
const Pi = (name, dom, body, bi = 'default') => ({ t: 'pi', name, bi, dom, body, lb: Math.max(dom.lb, body.lb - 1, 0), fv: dom.fv || body.fv, mv: dom.mv || body.mv });
const Lam = (name, dom, body, bi = 'default') => ({ t: 'lam', name, bi, dom, body, lb: Math.max(dom.lb, body.lb - 1, 0), fv: dom.fv || body.fv, mv: dom.mv || body.mv });
const Let = (name, type, val, body) => ({ t: 'let', name, type, val, body, lb: Math.max(type.lb, val.lb, body.lb - 1, 0), fv: type.fv || val.fv || body.fv, mv: type.mv || val.mv || body.mv });

class TypeError_ extends Error { constructor(msg, info) { super(msg); this.info = info } }

function mkApps(f, args) { for (const a of args) f = App(f, a); return f }
function getAppFn(t) { while (t.t === 'app') t = t.f; return t }
function getAppArgs(t) { const a = []; while (t.t === 'app') { a.push(t.a); t = t.f } return a.reverse() }

function lift(t, k, d = 0) {
  if (k === 0 || t.lb <= d) return t;
  switch (t.t) {
    case 'bvar': return t.i >= d ? BVar(t.i + k) : t;
    case 'app': return App(lift(t.f, k, d), lift(t.a, k, d));
    case 'pi': return Pi(t.name, lift(t.dom, k, d), lift(t.body, k, d + 1), t.bi);
    case 'lam': return Lam(t.name, lift(t.dom, k, d), lift(t.body, k, d + 1), t.bi);
    case 'let': return Let(t.name, lift(t.type, k, d), lift(t.val, k, d), lift(t.body, k, d + 1));
    default: return t;
  }
}
// Replace bound variable 0 of `body` by v.
function instantiate(body, v) { return inst(body, v, 0) }
function inst(t, v, d) {
  if (t.lb <= d) return t;
  switch (t.t) {
    case 'bvar': return t.i === d ? lift(v, d) : t.i > d ? BVar(t.i - 1) : t;
    case 'app': return App(inst(t.f, v, d), inst(t.a, v, d));
    case 'pi': return Pi(t.name, inst(t.dom, v, d), inst(t.body, v, d + 1), t.bi);
    case 'lam': return Lam(t.name, inst(t.dom, v, d), inst(t.body, v, d + 1), t.bi);
    case 'let': return Let(t.name, inst(t.type, v, d), inst(t.val, v, d), inst(t.body, v, d + 1));
    default: return t;
  }
}
// Replace free variable `id` by bound variable d.
function abstract(t, id, d = 0) {
  if (!t.fv) return t;
  switch (t.t) {
    case 'fvar': return t.id === id ? BVar(d) : t;
    case 'app': return App(abstract(t.f, id, d), abstract(t.a, id, d));
    case 'pi': return Pi(t.name, abstract(t.dom, id, d), abstract(t.body, id, d + 1), t.bi);
    case 'lam': return Lam(t.name, abstract(t.dom, id, d), abstract(t.body, id, d + 1), t.bi);
    case 'let': return Let(t.name, abstract(t.type, id, d), abstract(t.val, id, d), abstract(t.body, id, d + 1));
    default: return t;
  }
}
function occursFVar(t, id) {
  if (!t.fv) return false;
  switch (t.t) {
    case 'fvar': return t.id === id;
    case 'app': return occursFVar(t.f, id) || occursFVar(t.a, id);
    case 'pi': case 'lam': return occursFVar(t.dom, id) || occursFVar(t.body, id);
    case 'let': return occursFVar(t.type, id) || occursFVar(t.val, id) || occursFVar(t.body, id);
    default: return false;
  }
}
function occursConst(t, n) {
  switch (t.t) {
    case 'const': return t.n === n;
    case 'app': return occursConst(t.f, n) || occursConst(t.a, n);
    case 'pi': case 'lam': return occursConst(t.dom, n) || occursConst(t.body, n);
    case 'let': return occursConst(t.type, n) || occursConst(t.val, n) || occursConst(t.body, n);
    default: return false;
  }
}
function collectFVars(t, out = new Set()) {
  if (!t.fv) return out;
  switch (t.t) {
    case 'fvar': out.add(t.id); break;
    case 'app': collectFVars(t.f, out); collectFVars(t.a, out); break;
    case 'pi': case 'lam': collectFVars(t.dom, out); collectFVars(t.body, out); break;
    case 'let': collectFVars(t.type, out); collectFVars(t.val, out); collectFVars(t.body, out); break;
  }
  return out;
}
// β-normalise everywhere (for display)
function betaAll(t) {
  switch (t.t) {
    case 'app': { const h = headBeta(t); if (h !== t) return betaAll(h); return App(betaAll(t.f), betaAll(t.a)) }
    case 'pi': return Pi(t.name, betaAll(t.dom), betaAll(t.body), t.bi);
    case 'lam': return Lam(t.name, betaAll(t.dom), betaAll(t.body), t.bi);
    case 'let': return Let(t.name, betaAll(t.type), betaAll(t.val), betaAll(t.body));
    default: return t;
  }
}
function usesVar0(t, d = 0) {
  if (t.lb <= d) return false;
  switch (t.t) {
    case 'bvar': return t.i === d;
    case 'app': return usesVar0(t.f, d) || usesVar0(t.a, d);
    case 'pi': case 'lam': return usesVar0(t.dom, d) || usesVar0(t.body, d + 1);
    case 'let': return usesVar0(t.type, d) || usesVar0(t.val, d) || usesVar0(t.body, d + 1);
  }
  return false;
}
function headBeta(t) {
  let fn = getAppFn(t);
  if (fn.t !== 'lam') return t;
  const args = getAppArgs(t); let i = 0;
  if (!args.length) return t;
  while (fn.t === 'lam' && i < args.length) fn = instantiate(fn.body, args[i++]);
  return headBeta(mkApps(fn, args.slice(i)));
}

// ---------- local context (global registry of free variables) ---------------
let LCTX = new Map(), fvarCounter = 0;
function newFVar(name, type, val = null, bi = 'default') {
  const id = 'x' + (++fvarCounter);
  LCTX.set(id, { name, type, val, bi });
  return FVar(id);
}
function local(id) { return LCTX.get(id) }
// Π / λ over a list of free variables (types may mention earlier ones).
function mkPi(xs, body, biOf) {
  for (let i = xs.length - 1; i >= 0; i--) { const l = LCTX.get(xs[i].id); body = Pi(l.name, l.type, abstract(body, xs[i].id), biOf ? biOf(i, l) : l.bi) }
  return body;
}
function mkLam(xs, body, biOf) {
  for (let i = xs.length - 1; i >= 0; i--) {
    const l = LCTX.get(xs[i].id);
    if (l.val) body = Let(l.name, l.type, l.val, abstract(body, xs[i].id));
    else body = Lam(l.name, l.type, abstract(body, xs[i].id), biOf ? biOf(i, l) : l.bi);
  }
  return body;
}

// ---------- metavariables ---------------------------------------------------
// A metavariable created in context [x1..xn] has closed type Π x1..xn, T and
// appears as `?m x1 … xn`. Opaque metas are holes the user must fill: they are
// never assigned by unification, only by their owner.
let MCTX = { metas: new Map(), trail: [], postponed: [], counter: 0 };
let CURRENT_ORIGIN = null;
function resetState() { LCTX = new Map(); MCTX = { metas: new Map(), trail: [], postponed: [], counter: 0 }; CURRENT_ORIGIN = null }
function saveState() { return { L: LCTX, M: MCTX, c: fvarCounter, o: CURRENT_ORIGIN } }
function loadState(st) { LCTX = st.L; MCTX = st.M; fvarCounter = st.c; CURRENT_ORIGIN = st.o }
function meta(id) { return MCTX.metas.get(id) }
function newMeta(type, ctx, opts = {}) {
  const id = 'm' + (++MCTX.counter);
  const xs = ctx.map(FVar);
  MCTX.metas.set(id, { id, type: mkPi(xs, type), ctxLen: ctx.length, ctx: ctx.slice(), name: opts.name || '?', opaque: !!opts.opaque, origin: opts.origin || null, val: undefined });
  return mkApps(MVar(id), xs);
}
function assignMeta(id, val) { const m = MCTX.metas.get(id); MCTX.trail.push({ id, old: m.val }); m.val = val; MCTX.nAssign = (MCTX.nAssign || 0) + 1 }
function snapshot() { return { n: MCTX.trail.length, p: MCTX.postponed.slice() } }
function restore(s) { while (MCTX.trail.length > s.n) { const e = MCTX.trail.pop(); MCTX.metas.get(e.id).val = e.old } MCTX.postponed = s.p }
function instMV(t) {
  if (!t.mv) return t;
  switch (t.t) {
    case 'mvar': { const m = meta(t.id); if (m.val !== undefined) { const v = instMV(m.val); if (v !== m.val) { MCTX.trail.push({ id: t.id, old: m.val }); m.val = v } return v } return t }
    case 'app': {
      const fn = getAppFn(t);
      if (fn.t === 'mvar' && meta(fn.id).val !== undefined) return instMV(headBeta(mkApps(instMV(fn), getAppArgs(t).map(instMV))));
      return App(instMV(t.f), instMV(t.a));
    }
    case 'pi': return Pi(t.name, instMV(t.dom), instMV(t.body), t.bi);
    case 'lam': return Lam(t.name, instMV(t.dom), instMV(t.body), t.bi);
    case 'let': return Let(t.name, instMV(t.type), instMV(t.val), instMV(t.body));
    default: return t;
  }
}
function occursMeta(t, id) {
  if (!t.mv) return false;
  switch (t.t) {
    case 'mvar': return t.id === id;
    case 'app': return occursMeta(t.f, id) || occursMeta(t.a, id);
    case 'pi': case 'lam': return occursMeta(t.dom, id) || occursMeta(t.body, id);
    case 'let': return occursMeta(t.type, id) || occursMeta(t.val, id) || occursMeta(t.body, id);
    default: return false;
  }
}
function collectMetas(t, out = new Set()) {
  if (!t.mv) return out;
  switch (t.t) {
    case 'mvar': out.add(t.id); break;
    case 'app': collectMetas(t.f, out); collectMetas(t.a, out); break;
    case 'pi': case 'lam': collectMetas(t.dom, out); collectMetas(t.body, out); break;
    case 'let': collectMetas(t.type, out); collectMetas(t.val, out); collectMetas(t.body, out); break;
  }
  return out;
}
function metaHead(t) { const f = getAppFn(t); return f.t === 'mvar' && meta(f.id).val === undefined ? f : null }

// ---------- environment ------------------------------------------------------
class Env {
  constructor() { this.decls = new Map(); this.list = []; this.ops = []; this.display = new Map() }
  add(d) {
    if (this.decls.has(d.name)) throw new TypeError_(`'${d.name}' is already declared`);
    d.index = this.list.length; this.decls.set(d.name, d); this.list.push(d); return d;
  }
  get(n) { return this.decls.get(n) }
}
let ENV = new Env();
function setEnv(e) { ENV = e }
function constHeight(t) {
  let h = 0;
  (function go(t) {
    switch (t.t) {
      case 'const': { const d = ENV.get(t.n); if (d && d.kind === 'def') h = Math.max(h, d.height); break }
      case 'app': go(t.f); go(t.a); break;
      case 'pi': case 'lam': go(t.dom); go(t.body); break;
      case 'let': go(t.type); go(t.val); go(t.body); break;
    }
  })(t);
  return h + 1;
}

// ---------- reduction --------------------------------------------------------
function whnfCore(t) {
  for (;;) {
    switch (t.t) {
      case 'app': {
        const fn = getAppFn(t);
        if (fn.t === 'lam') { t = headBeta(t); continue }
        if (fn.t === 'mvar') { const m = meta(fn.id); if (m.val !== undefined) { t = headBeta(mkApps(m.val, getAppArgs(t))); continue } return t }
        if (fn.t === 'fvar') { const l = LCTX.get(fn.id); if (l && l.val) { t = headBeta(mkApps(l.val, getAppArgs(t))); continue } return t }
        if (fn.t === 'let') { t = mkApps(instantiate(fn.body, fn.val), getAppArgs(t)); continue }
        if (fn.t === 'const') { const r = iota(fn, t); if (r) { t = r; continue } }
        return t;
      }
      case 'let': t = instantiate(t.body, t.val); continue;
      case 'mvar': { const m = meta(t.id); if (m.val !== undefined) { t = m.val; continue } return t }
      case 'fvar': { const l = LCTX.get(t.id); if (l && l.val) { t = l.val; continue } return t }
      default: return t;
    }
  }
}
function iota(fn, t) {
  const d = ENV.get(fn.n);
  if (!d || d.kind !== 'rec') return null;
  const args = getAppArgs(t);
  if (args.length <= d.majorIdx) return null;
  const major = whnf(args[d.majorIdx]);
  const mf = getAppFn(major);
  if (mf.t !== 'const') return null;
  const c = ENV.get(mf.n);
  if (!c || c.kind !== 'ctor' || c.ind !== d.ind) return null;
  const margs = getAppArgs(major);
  if (margs.length !== c.nparams + c.nfields) return null;
  return headBeta(mkApps(d.rules[c.cidx], [...args.slice(0, d.nparams + 1 + d.nminors), ...margs.slice(c.nparams), ...args.slice(d.majorIdx + 1)]));
}
function unfoldable(fn) { if (fn.t !== 'const') return null; const d = ENV.get(fn.n); return d && d.kind === 'def' ? d : null }
function unfold(t) { const fn = getAppFn(t); const d = unfoldable(fn); return d ? headBeta(mkApps(d.value, getAppArgs(t))) : t }
function whnf(t) {
  for (let i = 0; ; i++) {
    t = whnfCore(t);
    const d = unfoldable(getAppFn(t));
    if (!d) return t;
    t = unfold(t);
  }
}

// ---------- definitional equality / unification ------------------------------
let DEFEQ_FUEL = 0;
function isDefEq(a, b, leq = false) {
  if (a === b) return true;
  if (++DEFEQ_FUEL > 400000) throw new TypeError_('definitional equality check ran out of fuel');
  a = whnfCore(a); b = whnfCore(b);
  if (a === b) return true;
  if (a.t === 'sort' && b.t === 'sort') return leq ? a.l <= b.l : a.l === b.l;
  const am = metaHead(a), bm = metaHead(b);
  if (am || bm) return unifyMeta(a, b, am, bm, leq);
  if (a.t === 'pi' && b.t === 'pi') {
    if (!isDefEq(a.dom, b.dom)) return false;
    const x = newFVar(a.name, a.dom);
    return isDefEq(instantiate(a.body, x), instantiate(b.body, x), leq);
  }
  if (a.t === 'lam' && b.t === 'lam') {
    if (!isDefEq(a.dom, b.dom)) return false;
    const x = newFVar(a.name, a.dom);
    return isDefEq(instantiate(a.body, x), instantiate(b.body, x));
  }
  if (a.t === 'lam' && b.t !== 'pi' && b.t !== 'sort') { const x = newFVar(a.name, a.dom); return isDefEq(instantiate(a.body, x), App(b, x)) }
  if (b.t === 'lam' && a.t !== 'pi' && a.t !== 'sort') { const x = newFVar(b.name, b.dom); return isDefEq(App(a, x), instantiate(b.body, x)) }
  return lazyDelta(a, b, leq);
}
function sameHead(f, g) { return (f.t === 'const' && g.t === 'const' && f.n === g.n) || (f.t === 'fvar' && g.t === 'fvar' && f.id === g.id) }
function argsDefEq(a, b) {
  const aa = getAppArgs(a), ba = getAppArgs(b);
  if (aa.length !== ba.length) return false;
  const s = snapshot();
  for (let i = 0; i < aa.length; i++) if (!isDefEq(aa[i], ba[i])) { restore(s); return false }
  return true;
}
function lazyDelta(a, b, leq) {
  for (;;) {
    const fa = getAppFn(a), fb = getAppFn(b);
    if (sameHead(fa, fb) && argsDefEq(a, b)) return true;
    const da = unfoldable(fa), db = unfoldable(fb);
    if (!da && !db) break;
    if (da && db) {
      if (da.height > db.height) a = unfold(a);
      else if (db.height > da.height) b = unfold(b);
      else { a = unfold(a); b = unfold(b) }
    } else if (da) a = unfold(a); else b = unfold(b);
    a = whnfCore(a); b = whnfCore(b);
    const simple = x => (x.t === 'app' || x.t === 'const' || x.t === 'fvar') && !metaHead(x);
    if (!simple(a) || !simple(b)) return isDefEq(a, b, leq);
  }
  // Undecidable for now: a computation is blocked on an unknown (e.g. a
  // recursor whose major premise is a hole). Wait for it instead of failing.
  if ((a.mv || b.mv) && (stuckOnMeta(a) || stuckOnMeta(b))) { postpone(a, b, leq); return true }
  return proofIrrelevant(a, b);
}
function stuckOnMeta(t, depth = 0) {
  if (depth > 12 || !t.mv) return false;
  try {
    t = whnf(instMV(t));
    if (metaHead(t)) return true;
    const f = getAppFn(t);
    if (f.t === 'const') { const d = ENV.get(f.n); if (d && d.kind === 'rec') { const as = getAppArgs(t); if (as.length > d.majorIdx) return stuckOnMeta(as[d.majorIdx], depth + 1) } }
  } catch (e) { }
  return false;
}
function proofIrrelevant(a, b) {
  if (a.mv || b.mv) return false;
  try {
    const ta = inferType(a);
    if (whnf(inferType(ta)).t !== 'sort' || whnf(inferType(ta)).l !== 0) return false;
    return isDefEq(ta, inferType(b));
  } catch (e) { return false }
}
function postpone(a, b, leq) { MCTX.postponed.push({ a, b, leq, origin: CURRENT_ORIGIN }) }
function unifyMeta(a, b, am, bm, leq) {
  if (am && bm && am.id === bm.id && argsDefEq(a, b)) return true;
  // under cumulativity `?T ≤ Sort k` does not determine ?T: wait for more information
  if (leq && ((am && b.t === 'sort') || (bm && a.t === 'sort'))) { postpone(a, b, leq); return true }
  let failed = false;
  if (am && !meta(am.id).opaque) { const r = tryAssign(a, b); if (r === true) return true; if (r === false) failed = true }
  if (bm && !meta(bm.id).opaque) { const r = tryAssign(b, a); if (r === true) return true; if (r === false) failed = true }
  if (failed && !(am && bm)) return false;
  postpone(a, b, leq);
  return true;
}
// Try to solve ?m x1..xn := v (Miller pattern). null = not a pattern.
function tryAssign(ma, v) {
  const fn = getAppFn(ma), args = getAppArgs(ma);
  const ids = [];
  for (const x of args) { if (x.t !== 'fvar' || ids.includes(x.id)) return null; ids.push(x.id) }
  v = instMV(v);
  if (occursMeta(v, fn.id)) { v = instMV(whnf(v)); if (occursMeta(v, fn.id)) return false }
  const fvs = collectFVars(v);
  for (const id of fvs) if (!ids.includes(id)) {
    const l = LCTX.get(id);
    if (l && l.val) { /* let-bound: unfold it */ v = instMV(replaceFVar(v, id, l.val)); return tryAssign(ma, v) }
    // the variable only occurs inside other unknowns: undecided, not wrong
    if (!rigidFVars(v).has(id)) return null;
    return false;
  }
  const val = lamOverForMeta(args.map(a => a.id), v, fn.id);
  const s = snapshot();
  assignMeta(fn.id, val);
  try {
    const tv = inferType(v), tm = inferType(ma);
    if (!isDefEq(tv, tm, true)) {
      // a sort that is only an over-approximation (built from unknown types) is not evidence of failure
      const w = whnf(instMV(tv));
      if (!(w.t === 'sort' && w.l >= META_SORT)) { restore(s); return false }
    }
  } catch (e) { if (e instanceof TypeError_ && /fuel/.test(e.message)) throw e }
  return true;
}
// Restrict natural metas in v so that they no longer depend on variables outside
// `allowed`. Returns false if some forbidden variable occurs rigidly.
function pruneMetas(v, allowed) {
  const visit = t => {
    if (!t.fv) return true;
    const f = getAppFn(t);
    if (f.t === 'mvar' && meta(f.id).val === undefined) {
      const m = meta(f.id), args = getAppArgs(t);
      const bad = i => collectFVars(args[i]).size && [...collectFVars(args[i])].some(id => !allowed.includes(id));
      const badIdx = args.map((_, i) => i).filter(bad);
      if (!badIdx.length) return true;
      if (m.opaque || args.length !== m.ctxLen || badIdx.some(i => args[i].t !== 'fvar')) return false;
      const keep = m.ctx.filter((_, i) => !badIdx.includes(i));
      const drop = m.ctx.filter((_, i) => badIdx.includes(i));
      let T = m.type; for (const id of m.ctx) { const w = T.t === 'pi' ? T : whnf(T); T = instantiate(w.body, FVar(id)) }
      if (drop.some(id => occursFVar(T, id) || keep.some(k => occursFVar(LCTX.get(k).type, id)))) return false;
      const n = newMeta(T, keep, { name: m.name });
      assignMeta(f.id, mkLam(m.ctx.map(FVar), n));
      return true;
    }
    switch (t.t) {
      case 'app': return visit(t.f) && visit(t.a);
      case 'pi': case 'lam': return visit(t.dom) && visit(t.body);
      case 'let': return visit(t.type) && visit(t.val) && visit(t.body);
      case 'fvar': return allowed.includes(t.id) || !!LCTX.get(t.id)?.val;
      default: return true;
    }
  };
  return visit(v);
}
// Temporarily rewind to an earlier snapshot; returns a function that re-applies
// everything assigned after it.
function rewindTo(snap) {
  const saved = [];
  for (let i = snap.n; i < MCTX.trail.length; i++) { const id = MCTX.trail[i].id; saved.push([id, meta(id).val]) }
  const post = MCTX.postponed;
  restore(snap);
  return () => { for (const [id, v] of saved) assignMeta(id, v); MCTX.postponed = post };
}
// free variables that occur outside of (unassigned) metavariable arguments
// λ x1..xn. body as the solution of meta `selfId`. Binder types are only
// annotations (β-reduction ignores them); they are instantiated, and any that
// would mention the meta itself is replaced so no cyclic solution can arise.
function lamOverForMeta(ids, body, selfId) {
  let val = body;
  for (let i = ids.length - 1; i >= 0; i--) {
    const l = LCTX.get(ids[i]);
    let ty; try { ty = instMV(l.type) } catch (e) { ty = Sort(META_SORT) }
    if (occursMeta(ty, selfId)) ty = Sort(META_SORT);
    val = Lam(l.name, ty, abstract(val, ids[i]));
  }
  return val;
}
function rigidFVars(t, out = new Set()) {
  if (!t.fv) return out;
  if (metaHead(t)) return out;
  switch (t.t) {
    case 'fvar': out.add(t.id); break;
    case 'app': rigidFVars(t.f, out); rigidFVars(t.a, out); break;
    case 'pi': case 'lam': rigidFVars(t.dom, out); rigidFVars(t.body, out); break;
    case 'let': rigidFVars(t.type, out); rigidFVars(t.val, out); rigidFVars(t.body, out); break;
  }
  return out;
}
function replaceFVar(t, id, v) {
  if (!t.fv) return t;
  switch (t.t) {
    case 'fvar': return t.id === id ? v : t;
    case 'app': return App(replaceFVar(t.f, id, v), replaceFVar(t.a, id, v));
    case 'pi': return Pi(t.name, replaceFVar(t.dom, id, v), replaceFVar(t.body, id, v), t.bi);
    case 'lam': return Lam(t.name, replaceFVar(t.dom, id, v), replaceFVar(t.body, id, v), t.bi);
    case 'let': return Let(t.name, replaceFVar(t.type, id, v), replaceFVar(t.val, id, v), replaceFVar(t.body, id, v));
    default: return t;
  }
}
// Retry postponed constraints. Returns the constraints that failed.
// Retry postponed constraints; returns the ones that definitely fail.
// With final=true, stuck unknowns may be guessed (first-order approximation,
// smallest sort). Guesses are only kept if they cause no contradiction: a
// failure after guessing undoes every guess, since it is the guess's fault,
// not the user's.
function processPostponed(final = false) {
  const failed = [];
  let guessSnap = null;
  for (let iter = 0; iter < 64; iter++) {
    const list = MCTX.postponed;
    if (!list.length) break;
    MCTX.postponed = [];
    const trail0 = MCTX.nAssign || 0;
    const now = [];
    for (const c of list) {
      const prev = CURRENT_ORIGIN; CURRENT_ORIGIN = c.origin;
      try { if (!isDefEq(instMV(c.a), instMV(c.b), c.leq)) now.push(c) }
      catch (e) { now.push(Object.assign({ error: e.message }, c)) }
      CURRENT_ORIGIN = prev;
    }
    if (guessSnap && now.length) { restore(guessSnap); return failed }
    failed.push(...now);
    if ((MCTX.nAssign || 0) === trail0 && MCTX.postponed.length >= list.length) {
      if (!final) break;
      if (!guessSnap) guessSnap = snapshot();
      let progress = false;
      // prefer the smallest solution for sort constraints: Sort k ≤ ?m first
      const rest = MCTX.postponed.map(c => [instMV(c.a).t === 'sort' ? 0 : 1, c]).sort((x, y) => x[0] - y[0]).map(x => x[1]); MCTX.postponed = [];
      for (const c of rest) {
        if (!progress) {
          const sn = snapshot();
          let ok = false;
          try {
            ok = firstOrderApprox(instMV(c.a), instMV(c.b));
            if (!ok && c.leq) { const a0 = MCTX.nAssign || 0; ok = isDefEq(instMV(c.a), instMV(c.b), false) && (MCTX.nAssign || 0) > a0 }
          } catch (e) { ok = false }
          if (ok) { progress = true; continue }
          restore(sn);
        }
        MCTX.postponed.push(c);
      }
      if (!progress) break;
    }
  }
  return failed;
}
function firstOrderApprox(a, b) {
  for (const [x, y] of [[a, b], [b, a]]) {
    const m = metaHead(x);
    if (!m || meta(m.id).opaque) continue;
    const xa = getAppArgs(x), ya = getAppArgs(y), extra = xa.length - meta(m.id).ctxLen;
    if (extra <= 0 || ya.length < extra) continue;
    const s = snapshot();
    const yHead = mkApps(getAppFn(y), ya.slice(0, ya.length - extra));
    if (isDefEq(mkApps(m, xa.slice(0, meta(m.id).ctxLen)), yHead) && xa.slice(-extra).every((t, i) => isDefEq(t, ya[ya.length - extra + i]))) return true;
    restore(s);
  }
  return false;
}

// ---------- type inference / kernel checking --------------------------------
function ensureSort(t) {
  const w = whnf(instMV(t));
  if (w.t === 'sort') return w.l;
  if (metaHead(w)) return META_SORT;
  throw new TypeError_(`a type was expected, but this has type ${pp(t)}`);
}
function inferType(t, check = false) {
  switch (t.t) {
    case 'sort': return Sort(t.l + 1);
    case 'const': { const d = ENV.get(t.n); if (!d) throw new TypeError_(`unknown constant '${t.n}'`); return d.type }
    case 'fvar': { const l = LCTX.get(t.id); if (!l) throw new TypeError_('unknown local'); return l.type }
    case 'mvar': return meta(t.id).type;
    case 'bvar': throw new TypeError_('loose bound variable');
    case 'app': {
      const fn = getAppFn(t), args = getAppArgs(t);
      let ft = inferType(fn, check);
      for (let i = 0; i < args.length; i++) {
        let p = ft.t === 'pi' ? ft : whnf(ft);
        if (p.t !== 'pi') p = whnf(instMV(ft));
        if (p.t !== 'pi') throw new TypeError_(`${pp(fn)} is applied to too many arguments`);
        if (check) {
          const at = inferType(args[i], true);
          if (!isDefEq(at, p.dom, true)) throw new TypeError_(`argument ${pp(args[i])} has type ${pp(at)} but ${pp(fn)} expects ${pp(p.dom)}`);
        }
        ft = instantiate(p.body, args[i]);
      }
      return ft;
    }
    case 'pi': {
      const s1 = ensureSort(inferType(t.dom, check));
      const x = newFVar(t.name, t.dom);
      const s2 = ensureSort(inferType(instantiate(t.body, x), check));
      return Sort(s2 === 0 ? 0 : Math.max(s1, s2));
    }
    case 'lam': {
      if (check) ensureSort(inferType(t.dom, true));
      const x = newFVar(t.name, t.dom, null, t.bi);
      const bt = inferType(instantiate(t.body, x), check);
      return Pi(t.name, t.dom, abstract(bt, x.id), t.bi);
    }
    case 'let': {
      if (check) {
        ensureSort(inferType(t.type, true));
        const vt = inferType(t.val, true);
        if (!isDefEq(vt, t.type, true)) throw new TypeError_(`let value has type ${pp(vt)} but is declared as ${pp(t.type)}`);
      }
      const x = newFVar(t.name, t.type, t.val);
      const bt = inferType(instantiate(t.body, x), check);
      return instantiate(abstract(bt, x.id), t.val);
    }
  }
}
// The trusted entry point: a closed, meta-free term checked against a type.
function kernelCheck(type, value) {
  if (type.mv || (value && value.mv)) throw new TypeError_('term still contains unsolved holes');
  if (type.fv || type.lb || (value && (value.fv || value.lb))) throw new TypeError_('term is not closed');
  DEFEQ_FUEL = 0;
  ensureSort(inferType(type, true));
  if (value) {
    const vt = inferType(value, true);
    if (!isDefEq(vt, type, true)) throw new TypeError_(`value has type ${pp(vt)} but the declaration says ${pp(type)}`);
  }
  return true;
}

// ---------- inductive types ------------------------------------------------
// spec: { name, params:[FVar], type (in param context), ctors:[{name,type}] }
// ctor types live in the parameter context. Generates T, T.c…, T.rec, T.casesOn.
function addInductive(spec, src) {
  const { name, params } = spec;
  const P = params.length;
  const idx = [];
  let w = whnf(spec.type);
  while (w.t === 'pi') { const x = newFVar(w.name, w.dom, null, 'implicit'); idx.push(x); w = whnf(instantiate(w.body, x)) }
  if (w.t !== 'sort') throw new TypeError_(`the type of ${name} must end in a sort`);
  const level = w.l;
  const short = n => n.split('.').pop();
  const ind = ENV.add({ name, kind: 'ind', type: mkPi(params, spec.type), nparams: P, nindices: idx.length, level, ctors: [], height: 0, src });
  const ctorInfo = [];
  spec.ctors.forEach((c, ci) => {
    const fields = [];
    let ct = c.type;
    for (;;) { const cw = ct.t === 'pi' ? ct : whnf(ct); if (cw.t !== 'pi') { ct = cw; break } const x = newFVar(cw.name, cw.dom, null, cw.bi); fields.push(x); ct = instantiate(cw.body, x) }
    const rf = getAppFn(ct), ra = getAppArgs(ct);
    if (rf.t !== 'const' || rf.n !== name || ra.length !== P + idx.length) throw new TypeError_(`constructor ${c.name} must return ${name}`);
    for (let i = 0; i < P; i++) if (ra[i].t !== 'fvar' || ra[i].id !== params[i].id) throw new TypeError_(`constructor ${c.name} must keep the parameters of ${name} fixed`);
    const recs = [];
    fields.forEach((f, fi) => {
      const ft = LCTX.get(f.id).type;
      if (!occursConst(ft, name)) {
        if (level > 0) { const fl = ensureSort(inferType(ft)); if (fl > level) throw new TypeError_(`field of ${c.name} lives in a larger universe than ${name}`) }
        return;
      }
      // strictly positive: Π ys, name params idx
      let rt = ft; const ys = [];
      for (;;) { const rw = rt.t === 'pi' ? rt : whnf(rt); if (rw.t !== 'pi') { rt = rw; break } if (occursConst(rw.dom, name)) throw new TypeError_(`${name} occurs in a negative position in ${c.name}`); const y = newFVar(rw.name, rw.dom); ys.push(y); rt = instantiate(rw.body, y) }
      const h = getAppFn(rt), ha = getAppArgs(rt);
      if (h.t !== 'const' || h.n !== name || ha.slice(P).some(a => occursConst(a, name))) throw new TypeError_(`non-positive occurrence of ${name} in ${c.name}`);
      recs.push({ fi, ys, idx: ha.slice(P) });
    });
    ENV.add({ name: c.name, kind: 'ctor', type: mkPi(params, c.type, () => 'implicit'), ind: name, cidx: ci, nparams: P, nfields: fields.length, height: 0, src });
    ind.ctors.push(c.name);
    ctorInfo.push({ c, fields, recs, idx: ra.slice(P) });
  });
  // elimination level
  let large = level > 0;
  if (!large) {
    if (ctorInfo.length === 0) large = true;
    else if (ctorInfo.length === 1) {
      const ci = ctorInfo[0];
      large = ci.fields.every(f => {
        const ft = LCTX.get(f.id).type;
        let isProp = false; try { isProp = ensureSort(inferType(ft)) === 0 } catch (e) { }
        return isProp || ci.idx.some(a => a.t === 'fvar' && a.id === f.id);
      });
    }
  }
  const recName = name + '.rec';
  const major = newFVar('t', mkApps(Const(name), [...params, ...idx]));
  const motive = newFVar('motive', mkPi([...idx, major], Sort(large ? REC_LEVEL : 0)));
  const minors = [], ihsOf = [];
  ctorInfo.forEach(ci => {
    const ihs = ci.recs.map(r => {
      const f = ci.fields[r.fi];
      const ihT = mkPi(r.ys, mkApps(motive, [...r.idx, mkApps(f, r.ys)]));
      return newFVar('ih_' + LCTX.get(f.id).name, ihT);
    });
    ihsOf.push(ihs);
    const res = mkApps(motive, [...ci.idx, mkApps(Const(ci.c.name), [...params, ...ci.fields])]);
    minors.push(newFVar(short(ci.c.name), mkPi([...ci.fields, ...ihs], res)));
  });
  const recType = mkPi([...params, motive, ...minors, ...idx, major], mkApps(motive, [...idx, major]),
    (i) => i < P ? 'implicit' : i === P ? 'default' : i < P + 1 + minors.length ? 'default' : i < P + 1 + minors.length + idx.length ? 'implicit' : 'default');
  const rules = ctorInfo.map((ci, k) => {
    const ihVals = ci.recs.map(r => mkLam(r.ys, mkApps(Const(recName), [...params, motive, ...minors, ...r.idx, mkApps(ci.fields[r.fi], r.ys)])));
    return mkLam([...params, motive, ...minors, ...ci.fields], mkApps(minors[k], [...ci.fields, ...ihVals]));
  });
  ENV.add({ name: recName, kind: 'rec', type: recType, ind: name, nparams: P, nminors: minors.length, nindices: idx.length, majorIdx: P + 1 + minors.length + idx.length, rules, large, height: 0, src, generated: true });
  // casesOn: params, motive, indices, major, minors (without induction hypotheses)
  const cminors = ctorInfo.map(ci => newFVar(short(ci.c.name), mkPi(ci.fields, mkApps(motive, [...ci.idx, mkApps(Const(ci.c.name), [...params, ...ci.fields])]))));
  const adapted = ctorInfo.map((ci, k) => mkLam([...ci.fields, ...ihsOf[k]], mkApps(cminors[k], ci.fields)));
  const coBinders = [...params, motive, ...idx, major, ...cminors];
  const coBi = i => i < P ? 'implicit' : i === P ? 'default' : i < P + 1 + idx.length ? 'implicit' : 'default';
  const coVal = mkLam(coBinders, mkApps(Const(recName), [...params, motive, ...adapted, ...idx, major]), coBi);
  const coType = mkPi(coBinders, mkApps(motive, [...idx, major]), coBi);
  ENV.add({ name: name + '.casesOn', kind: 'def', type: coType, value: coVal, height: 1, src, generated: true });
  // Projections ("parts") for single-constructor, non-indexed types: part k of t
  // is casesOn t (fun fields => field k). A part is generated only where the
  // eliminator allows it: always for large elimination, otherwise only for
  // proof fields; a dependent field needs the parts it depends on.
  ind.parts = [];
  if (ctorInfo.length === 1 && idx.length === 0) {
    const ci = ctorInfo[0];
    const projOf = []; // field index -> projection constant name (or null)
    ci.fields.forEach((f, k) => {
      projOf[k] = null;
      let ft = LCTX.get(f.id).type;
      for (let j = 0; j < k; j++) if (occursFVar(ft, ci.fields[j].id)) { if (!projOf[j]) return; }
      let fieldSort; try { fieldSort = ensureSort(inferType(ft)) } catch (e) { return }
      if (!large && fieldSort !== 0) return;
      if (fieldSort > REC_LEVEL) return;
      const t = newFVar('t', mkApps(Const(name), params));
      const sub = (ty, tv) => { let r = ty; for (let j = 0; j < k; j++) if (projOf[j]) r = replaceFVar(r, ci.fields[j].id, mkApps(Const(projOf[j]), [...params, tv])); return r };
      const t2 = newFVar('t', mkApps(Const(name), params));
      const motive = mkLam([t2], sub(ft, t2));
      const minor = mkLam(ci.fields, f);
      const pname = name + '.part' + (k + 1);
      const value = mkLam([...params, t], mkApps(Const(name + '.casesOn'), [...params, motive, t, minor]), i => i < P ? 'implicit' : 'default');
      const type = mkPi([...params, t], sub(ft, t), i => i < P ? 'implicit' : 'default');
      try { kernelCheck(type, value) } catch (e) { return }
      ENV.add({ name: pname, kind: 'def', type, value, height: 2, src, generated: true, part: { ind: name, k } });
      projOf[k] = pname;
      ind.parts.push({ k, name: pname, field: LCTX.get(f.id).name });
    });
  }
  // T.open : {params} {C} (t : T params) (case_c : Π fields_c, C)… : C
  // "Open the box": prove C by assuming each constructor's contents. Allowed
  // into any C for large elimination, otherwise only into propositions.
  if (idx.length === 0) {
    const C = newFVar('C', Sort(large ? REC_LEVEL : 0), null, 'implicit');
    const t = newFVar('t', mkApps(Const(name), params));
    const cases = ctorInfo.map(ci => newFVar(short(ci.c.name), mkPi(ci.fields, C)));
    const tm = newFVar('_', mkApps(Const(name), params));
    const motive = mkLam([tm], C);
    const binders = [...params, C, t, ...cases];
    const bi = i => i <= P ? 'implicit' : 'default';
    const value = mkLam(binders, mkApps(Const(name + '.casesOn'), [...params, motive, t, ...cases]), bi);
    const type = mkPi(binders, C, bi);
    try { kernelCheck(type, value); ENV.add({ name: name + '.open', kind: 'def', type, value, height: 2, src, generated: true, openOf: name }); ind.open = name + '.open' } catch (e) { }
  }
  return ind;
}

// ---------- pretty printing --------------------------------------------------
function dispName(n) { return ENV.display.get(n) || n }
function metaLabel(fn, args) {
  const m = meta(fn.id);
  const extra = [];
  args.forEach((a, i) => { if (i >= m.ctxLen || !((a.t === 'fvar' && a.id === m.ctx[i]) || a.t === 'bvar')) extra.push(a) });
  return { name: '?' + (m.name || ''), extra, opaque: m.opaque };
}
// explicit-argument mask for a head (implicit args are hidden in display)
function explicitMask(fn, args) {
  const n = typeof args === 'number' ? args : args.length;
  let ty = null;
  try { ty = fn.t === 'const' ? ENV.get(fn.n)?.type : fn.t === 'fvar' ? LCTX.get(fn.id)?.type : null } catch (e) { }
  const mask = [];
  for (let i = 0; i < n; i++) {
    if (ty && ty.t !== 'pi') { try { ty = whnf(instMV(ty)) } catch (e) { ty = null } }
    if (ty && ty.t === 'pi') {
      mask.push(ty.bi !== 'implicit');
      if (!ty.body.lb) ty = ty.body;
      else if (typeof args !== 'number' && !args[i].lb) ty = instantiate(ty.body, args[i]);
      else ty = instantiate(ty.body, newFVar(ty.name, ty.dom));
    }
    else { mask.push(true); ty = null }
  }
  return mask;
}
function pp(t, names = [], prec = 0) {
  try { return ppx(instMV(t), names, prec) } catch (e) { return '…' }
}
function freshName(base, names) {
  if (!base || base === '_') base = 'x';
  let n = base; while (names.includes(n)) n += "'";
  return n;
}
function ppx(t, names, prec) {
  const paren = (s, p) => p < prec ? '(' + s + ')' : s;
  switch (t.t) {
    case 'sort': return t.l === 0 ? 'Prop' : t.l === 1 ? 'Type' : t.l >= SORT_STAR ? 'Sort*' : 'Type ' + (t.l - 1);
    case 'const': return dispName(t.n);
    case 'fvar': return LCTX.get(t.id)?.name || '?x';
    case 'bvar': return names[names.length - 1 - t.i] || '#' + t.i;
    case 'mvar': return '?' + (meta(t.id).name || '');
    case 'app': {
      const fn = getAppFn(t), args = getAppArgs(t);
      if (fn.t === 'mvar') {
        const { name, extra } = metaLabel(fn, args);
        if (!extra.length) return name;
        return paren([name, ...extra.map(a => ppx(a, names, 1025))].join(' '), 1024);
      }
      const mask = explicitMask(fn, args);
      const ex = args.filter((_, i) => mask[i]);
      if (fn.t === 'const') {
        const op = ENV.ops.find(o => o.fn === fn.n && ((o.kind === 'prefix' && ex.length === 1) || (o.kind !== 'prefix' && ex.length === 2)));
        if (op) {
          if (op.kind === 'prefix') return paren(op.sym + ppx(ex[0], names, op.prec), op.prec);
          const lp = op.kind === 'infixl' ? op.prec : op.prec + 1, rp = op.kind === 'infixr' ? op.prec : op.prec + 1;
          return paren(ppx(ex[0], names, lp) + ' ' + op.sym + ' ' + ppx(ex[1], names, rp), op.prec);
        }
      }
      if (!ex.length) return ppx(fn, names, prec);
      return paren([ppx(fn, names, 1024), ...ex.map(a => ppx(a, names, 1025))].join(' '), 1024);
    }
    case 'pi': {
      if (!usesVar0(t.body) && t.bi !== 'implicit') return paren(ppx(t.dom, names, 26) + ' → ' + ppx(t.body, [...names, '_'], 25), 25);
      const n = freshName(t.name, names);
      const b = t.bi === 'implicit' ? ['{', '}'] : ['(', ')'];
      return paren(`${b[0]}${n} : ${ppx(t.dom, names, 0)}${b[1]} → ${ppx(t.body, [...names, n], 25)}`, 25);
    }
    case 'lam': {
      const ns = []; let b = t; let nm = names;
      while (b.t === 'lam') { const n = freshName(b.name, nm); ns.push(n); nm = [...nm, n]; b = b.body }
      return paren(`fun ${ns.join(' ')} => ${ppx(b, nm, 0)}`, 0);
    }
    case 'let': {
      const n = freshName(t.name, names);
      return paren(`let ${n} := ${ppx(t.val, names, 0)}; ${ppx(t.body, [...names, n], 0)}`, 0);
    }
  }
  return '?';
}
