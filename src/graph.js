'use strict';
// ============================================================================
// graph.js — the visual language. A workspace is a set of scopes; each scope
// is a graph of blocks wired output → socket, with one goal sink.
//   head  : a constant / local variable / sort applied to `arity` explicit args
//   lam   : fun x y => …   (opens a nested scope whose goal is the body)
//   pi    : (x : A) → …    (domain sockets; nested scope builds the codomain)
//   arrow : A → B
//   goal  : the result of the scope
// Empty sockets become opaque holes; wiring is checked by unification, and a
// finished workspace is re-checked by the kernel.
// ============================================================================

const SOCK_W = 132, NODE_PAD = 16;
function nodeSockets(n) {
  switch (n.kind) {
    case 'head': return n.arity;
    case 'lam': return n.annot ? n.names.length : 0;
    case 'pi': return n.names.length;
    case 'arrow': return 2;
    case 'goal': return 1;
  }
  return 0;
}
function nodeWidth(n) { const k = nodeSockets(n); return Math.max(n.kind === 'goal' ? 200 : (n.kind === 'lam' || n.kind === 'pi') ? 214 : 168, NODE_PAD * 2 + k * SOCK_W) }
function nodeHeight(n) { return nodeSockets(n) ? 96 : 60 }

let WORK_UID = 0;
function newScope(work, parent, owner) {
  const id = 's' + (++work.next);
  work.scopes[id] = { id, parent, owner, nodes: [{ id: 'goal', kind: 'goal', inputs: [null], x: -100, y: 330 }] };
  return work.scopes[id];
}
function newNodeId(work) { return 'n' + (++work.next) }
function blankWork(decl) {
  const work = { decl: decl.name, scopes: {}, next: 0, mode: 'build' };
  work.scopes.s0 = { id: 's0', parent: null, owner: null, nodes: [{ id: 'goal', kind: 'goal', inputs: [null], x: -100, y: 360 }] };
  const names = paramNames(decl);
  names.forEach((nm, i) => work.scopes.s0.nodes.push({ id: newNodeId(work), kind: 'head', head: { l: 'p' + i }, arity: 0, inputs: [], x: (i - (names.length - 1) / 2) * 200 - 84, y: 0 }));
  return work;
}
function paramNames(decl) {
  const out = []; let t = decl.type;
  for (let i = 0; i < (decl.paramCount || 0) && t.t === 'pi'; i++) { out.push(t.name); t = t.body }
  return out;
}
// add local blocks for the binders of a lam / pi node's scope
function seedBinderScope(work, node) {
  const sc = work.scopes[node.scope];
  node.names.forEach((nm, j) => sc.nodes.push({ id: newNodeId(work), kind: 'head', head: { l: `${node.scope}.${j}` }, arity: 0, inputs: [], x: (j - (node.names.length - 1) / 2) * 200 - 84, y: 0 }));
}
function setBinderCount(work, node, k) {
  k = Math.max(1, Math.min(8, k));
  const sc = work.scopes[node.scope];
  while (node.names.length < k) {
    const j = node.names.length; node.names.push(['x', 'y', 'z', 'w', 'u', 'v', 'r', 's'][j] || 'x' + j);
    sc.nodes.push({ id: newNodeId(work), kind: 'head', head: { l: `${node.scope}.${j}` }, arity: 0, inputs: [], x: j * 200 - 84, y: 0 });
  }
  while (node.names.length > k) {
    const j = node.names.length - 1; node.names.pop();
    const dead = new Set(sc.nodes.filter(n => n.kind === 'head' && n.head.l === `${node.scope}.${j}`).map(n => n.id));
    removeNodes(work, sc, dead);
  }
  node.inputs.length = nodeSockets(node);
  for (let i = 0; i < node.inputs.length; i++) if (node.inputs[i] === undefined) node.inputs[i] = null;
}
function removeNodes(work, sc, ids) {
  for (const n of sc.nodes) if (ids.has(n.id) && (n.kind === 'lam' || n.kind === 'pi')) dropScope(work, n.scope);
  sc.nodes = sc.nodes.filter(n => !ids.has(n.id));
  for (const n of sc.nodes) n.inputs = n.inputs.map(s => ids.has(s) ? null : s);
}
function dropScope(work, sid) {
  const sc = work.scopes[sid]; if (!sc) return;
  for (const n of sc.nodes) if (n.kind === 'lam' || n.kind === 'pi') dropScope(work, n.scope);
  delete work.scopes[sid];
}
function dependsOn(sc, a, b) { // does node a (transitively) take input from b?
  const byId = new Map(sc.nodes.map(n => [n.id, n])); const seen = new Set();
  const go = id => { if (id === b) return true; if (seen.has(id)) return false; seen.add(id); const n = byId.get(id); return !!n && n.inputs.some(s => s && go(s)) };
  return go(a);
}

// ------------------------------- elaboration -------------------------------
function topoOrder(sc) {
  const byId = new Map(sc.nodes.map(n => [n.id, n])); const out = [], state = new Map();
  const visit = n => {
    if (state.get(n.id) === 2) return; if (state.get(n.id) === 1) return; // cycle: ignore edge
    state.set(n.id, 1);
    for (const s of n.inputs) if (s && byId.has(s)) visit(byId.get(s));
    state.set(n.id, 2); out.push(n);
  };
  sc.nodes.forEach(visit);
  return out;
}
function countExplicit(ty, ctx) {
  let k = 0;
  for (let i = 0; i < 24; i++) {
    let w; try { w = ty.t === 'pi' ? ty : whnf(instMV(ty)) } catch (e) { break }
    if (w.t !== 'pi') break;
    if (w.bi !== 'implicit') k++;
    ty = instantiate(w.body, newFVar(w.name, w.dom));
  }
  return k;
}
function declAllowed(d, cur) {
  if (!d || d.provisional) return false;
  // a user's own version of a definition is only visible inside its equivalence proofs
  if (d.synthetic && !(cur && cur.synthetic && cur.equivOf === d.equivOf)) return false;
  return !cur || d.index < cur.index;
}

function elabWork(work) {
  resetState(); DEFEQ_FUEL = 0;
  const decl = ENV.get(work.decl);
  const R = { work, decl, nodes: new Map(), scopes: new Map(), holes: [], errors: [], locals: new Map(), localKey: new Map(), typeNodes: [], complete: false, kernel: null, term: null };
  if (!decl) { R.fatal = 'declaration not found'; return R }
  let ty = decl.type; const params = [];
  for (let i = 0; i < (decl.paramCount || 0); i++) {
    const w = ty.t === 'pi' ? ty : whnf(ty);
    const x = newFVar(w.name, w.dom, null, w.bi); params.push(x);
    R.locals.set('p' + i, x); R.localKey.set(x.id, 'p' + i);
    ty = instantiate(w.body, x);
  }
  const deferred = [];
  const failedAll = []; // every constraint that failed, wherever it was retried
  const body = elabScope(R, work, work.scopes.s0, params.map(x => x.id), ty, deferred);
  while (deferred.length) {
    const d = deferred.shift();
    if (!work.scopes[d.scopeId]) continue;
    const t = elabScope(R, work, work.scopes[d.scopeId], d.ctx, d.goal, deferred);
    // occurs check: a body that (through solved unknowns) mentions its own
    // placeholder would make a cyclic term; leave it open instead
    let ti = null; try { ti = instMV(t) } catch (e) { }
    if (!ti || occursMeta(ti, d.holeId)) continue;
    assignMeta(d.holeId, lamOverForMeta(d.ctx, ti, d.holeId));
    try { failedAll.push(...processPostponed(false)) } catch (e) { }
  }
  // types of Π / → blocks are known once their scopes are built
  for (const NR of R.typeNodes) {
    try {
      const t = instMV(NR.term);
      if ([...collectMetas(t)].some(id => meta(id).opaque && meta(id).val === undefined)) continue;
      isDefEq(NR.type, inferType(t));
    } catch (e) { }
  }
  // Sockets whose value the rest of the graph already forces fill themselves:
  // there is nothing to choose, and leaving them open would make same-shaped
  // blocks look droppable when only one value can work.
  for (let round = 0; round < 20; round++) {
    let filled = 0;
    for (const NR of R.nodes.values()) NR.sockets.forEach(S => {
      if (!S || S.status !== 'empty' || !S.hole || meta(S.hole).val !== undefined) return;
      const ctx = R.scopes.get(NR.scope).ctx;
      const v = pinnedValue(S.hole, ctx);
      if (!v || instMV(v).mv) return; // only a fully known value fills a socket by itself
      const s = snapshot();
      try {
        assignMeta(S.hole, lamOverForMeta(ctx, v, S.hole));
        if (processPostponed(false).length) { restore(s); return }
        S.status = 'auto'; S.pinned = v; filled++;
      } catch (e) { restore(s) }
    });
    if (!filled) break;
  }
  R.preFinal = snapshot(); // trial checks run against the state before final guesses
  try { failedAll.push(...processPostponed(true)) } catch (e) { }
  for (const c of failedAll) {
    const msg = c.error || `cannot match\n  ${pp(c.a)}\nwith\n  ${pp(c.b)}`;
    // a failure is never dropped: without a known socket it lands on the root goal
    markError(R, c.origin || { scope: 's0', node: 'goal', slot: 0 }, msg);
  }
  R.stuck = MCTX.postponed.length;
  finalize(R, params, body);
  return R;
}
function markError(R, o, msg) {
  const NR = R.nodes.get(o.scope + '/' + o.node);
  if (!NR || !NR.sockets[o.slot]) return;
  const S = NR.sockets[o.slot];
  if (S.status !== 'error') { S.status = 'error'; S.msg = msg; R.errors.push({ ...o, msg }) }
  else if (!R.errors.some(e => e.scope === o.scope && e.node === o.node && e.slot === o.slot)) R.errors.push({ ...o, msg: S.msg || msg })
}
function elabScope(R, work, sc, ctx, goal, deferred) {
  R.scopes.set(sc.id, { id: sc.id, ctx: ctx.slice(), goal });
  let result = null;
  for (const n of topoOrder(sc)) {
    const NR = { node: n, scope: sc.id, sockets: [], term: null, type: null, error: null, maxArity: 0 };
    R.nodes.set(sc.id + '/' + n.id, NR);
    const feed = (slot, dom, name) => {
      const src = n.inputs[slot];
      const S = { dom, name, src: src || null, status: 'empty', msg: null, hole: null };
      NR.sockets[slot] = S;
      if (src) {
        const SN = R.nodes.get(sc.id + '/' + src);
        if (SN && SN.term && !SN.error) {
          CURRENT_ORIGIN = { scope: sc.id, node: n.id, slot };
          const s = snapshot(); let ok = false, msg = null;
          try { ok = isDefEq(SN.type, dom, true) } catch (e) { msg = e.message }
          CURRENT_ORIGIN = null;
          if (ok) { S.status = 'ok'; return SN.term }
          restore(s);
          S.status = 'error'; S.srcType = SN.type; S.msg = msg;
          R.errors.push({ scope: sc.id, node: n.id, slot, msg: null });
        } else { S.status = 'error'; S.msg = 'the block feeding this socket has a problem' }
      }
      const h = newMeta(dom, ctx, { name: name && name !== '_' ? name : 'goal', opaque: true });
      S.hole = getAppFn(h).id;
      R.holes.push({ scope: sc.id, node: n.id, slot, metaId: S.hole });
      return h;
    };
    try {
      switch (n.kind) {
        case 'head': {
          let head;
          if (n.head.c !== undefined) {
            const d = ENV.get(n.head.c);
            if (!d) throw new Error(`'${n.head.c}' does not exist in this library`);
            if (!declAllowed(d, R.decl)) throw new Error(`${dispName(d.name)} comes later in the library and cannot be used here`);
            head = Const(d.name);
          } else if (n.head.l !== undefined) {
            const x = R.locals.get(n.head.l);
            if (!x || !ctx.includes(x.id)) throw new Error('this variable is not in scope here');
            head = x;
          } else head = Sort(n.head.s);
          let f = head, ty = inferType(head), k = 0;
          for (;;) {
            let w = ty.t === 'pi' ? ty : whnf(instMV(ty));
            if (w.t !== 'pi' && k < n.arity && (metaHead(w) || stuckOnMeta(w))) {
              // result type not known yet (e.g. a motive still being built): assume a function
              // build the guessed function type in the unknown's own scope
              const wa = getAppArgs(w);
              const base = metaHead(w) && wa.every(a => a.t === 'fvar') ? wa.map(a => a.id) : ctx;
              const dom = newMeta(Sort(META_SORT), base, { name: 'τ' });
              const x = newFVar('x', dom);
              const cod = newMeta(Sort(META_SORT), [...base, x.id], { name: 'τ' });
              const piT = Pi('x', dom, abstract(cod, x.id));
              CURRENT_ORIGIN = { scope: sc.id, node: n.id, slot: k };
              const ok = isDefEq(w, piT);
              CURRENT_ORIGIN = null;
              if (ok) { w = piT; NR.speculative = true }
            }
            if (w.t !== 'pi') break;
            if (w.bi === 'implicit') { const m = newMeta(w.dom, ctx, { name: w.name }); f = App(f, m); ty = instantiate(w.body, m); continue }
            if (k >= n.arity) break;
            const arg = feed(k, w.dom, w.name); k++;
            f = App(f, arg); ty = instantiate(w.body, arg);
          }
          if (k < n.arity) { NR.overflow = n.arity - k; for (let i = k; i < n.arity; i++) NR.sockets[i] = { dom: null, name: '—', status: 'error', msg: 'this block does not take that many arguments (yet)', src: n.inputs[i] } }
          NR.term = f; NR.type = ty; NR.maxArity = k + countExplicit(ty, ctx);
          if (metaHead(whnf(instMV(ty))) || stuckOnMeta(ty)) NR.openEnded = true;
          break;
        }
        case 'lam': case 'pi': {
          const xs = [], ctx2 = ctx.slice();
          n.names.forEach((nm, j) => {
            let dom;
            if (n.kind === 'pi' || n.annot) dom = feed(j, Sort(META_SORT), nm);
            else dom = newMeta(Sort(META_SORT), ctx2, { name: 'τ' + nm });
            const x = newFVar(nm, dom); xs.push(x); ctx2.push(x.id);
            R.locals.set(`${n.scope}.${j}`, x); R.localKey.set(x.id, `${n.scope}.${j}`);
          });
          if (n.kind === 'lam') {
            const bodyTy = newMeta(Sort(META_SORT), ctx2, { name: 'β' });
            const hole = newMeta(bodyTy, ctx2, { name: 'body', opaque: true });
            NR.term = mkLam(xs, hole); NR.type = mkPi(xs, bodyTy);
            deferred.push({ scopeId: n.scope, ctx: ctx2, goal: bodyTy, holeId: getAppFn(hole).id });
          } else {
            const hole = newMeta(Sort(META_SORT), ctx2, { name: 'body', opaque: true });
            NR.term = mkPi(xs, hole); NR.type = newMeta(Sort(META_SORT + 1), ctx, { name: 'sort' });
            R.typeNodes.push(NR);
            sortConstraint(NR, sc.id, n.id);
            deferred.push({ scopeId: n.scope, ctx: ctx2, goal: Sort(META_SORT), holeId: getAppFn(hole).id });
          }
          NR.binders = xs;
          break;
        }
        case 'arrow': {
          const a = feed(0, Sort(META_SORT), 'A'), b = feed(1, Sort(META_SORT), 'B');
          NR.term = Pi('_', a, b); NR.type = newMeta(Sort(META_SORT + 1), ctx, { name: 'sort' });
          R.typeNodes.push(NR);
          sortConstraint(NR, sc.id, n.id);
          break;
        }
        case 'goal': {
          const g = feed(0, goal, 'goal');
          NR.term = g; NR.type = goal; result = g;
          break;
        }
      }
    } catch (e) {
      NR.error = e.message || String(e);
      NR.term = newMeta(newMeta(Sort(META_SORT), ctx, { name: 'τ' }), ctx, { name: 'error', opaque: true });
      NR.type = inferType(NR.term);
    }
  }
  if (!result) result = newMeta(goal, ctx, { name: 'goal', opaque: true });
  return result;
}
// A type builder's output is a type, so its own type is *some sort*: never a
// proposition or data type. (Postponed: the exact sort is known once filled.)
function sortConstraint(NR, scopeId, nodeId) {
  CURRENT_ORIGIN = { scope: scopeId, node: nodeId, slot: 0 };
  try { isDefEq(NR.type, Sort(META_SORT), true) } catch (e) { }
  CURRENT_ORIGIN = null;
}
function finalize(R, params, body) {
  const work = R.work;
  // reachability from each goal
  const reach = new Set();
  const visitScope = sid => {
    const sc = work.scopes[sid]; if (!sc) return;
    const byId = new Map(sc.nodes.map(n => [n.id, n]));
    const go = id => {
      const k = sid + '/' + id; if (reach.has(k)) return; reach.add(k);
      const n = byId.get(id); if (!n) return;
      n.inputs.forEach(s => s && go(s));
      if (n.kind === 'lam' || n.kind === 'pi') visitScope(n.scope);
    };
    go('goal');
  };
  visitScope('s0');
  R.reach = reach;
  for (const NR of R.nodes.values()) {
    NR.typeF = safe(() => betaAll(instMV(NR.type)));
    NR.reachable = reach.has(NR.scope + '/' + NR.node.id);
    for (const S of NR.sockets) {
      if (!S) continue;
      S.domF = S.dom ? safe(() => betaAll(instMV(S.dom))) : null;
      if (S.status === 'empty' && S.hole) { const v = pinnedValue(S.hole, R.scopes.get(NR.scope).ctx); S.pinned = v && !v.mv ? v : null }
      if (S.status === 'auto') S.pinned = safe(() => betaAll(instMV(S.pinned)));
      if (S.status === 'error' && !S.msg && S.srcType) S.msg = `expected\n  ${pp(S.dom)}\nbut this block gives\n  ${pp(S.srcType)}`;
    }
  }
  for (const e of R.errors) if (!e.msg) { const NR = R.nodes.get(e.scope + '/' + e.node); e.msg = NR?.sockets[e.slot]?.msg || 'type mismatch' }
  R.openHoles = R.holes.filter(h => {
    if (!R.reach.has(h.scope + '/' + h.node)) return false;
    const NR = R.nodes.get(h.scope + '/' + h.node);
    return NR.sockets[h.slot] && NR.sockets[h.slot].status === 'empty';
  });
  const nodeErrors = [...R.nodes.values()].filter(NR => NR.reachable && (NR.error || NR.overflow));
  const reachErrors = R.errors.filter(e => R.reach.has(e.scope + '/' + e.node));
  R.reachErrors = reachErrors; R.nodeErrors = nodeErrors;
  R.term = safe(() => instMV(mkLam(params, body)));
  if (!R.openHoles.length && !reachErrors.length && !nodeErrors.length && R.term && !R.term.mv) {
    try { kernelCheck(R.decl.type, R.term); R.kernel = { ok: true }; R.complete = true }
    catch (e) { R.kernel = { ok: false, msg: e.message } }
  } else if (!R.openHoles.length && !reachErrors.length && !nodeErrors.length && R.term && R.term.mv) {
    const ms = [...collectMetas(R.term)].map(id => meta(id)).filter(m => !m.opaque);
    R.unsolved = ms.map(m => '?' + m.name);
  }
}
function safe(f) { try { return f() } catch (e) { return null } }

// ------------------------------- suggestions --------------------------------
// What can go into socket (scope,node,slot)? Tries every local and every
// earlier declaration, applied to 0…n explicit arguments, against the socket.
function suggestFor(R, scopeId, nodeId, slot, limit = 40) {
  if (R.preFinal && !R.rewound) { const back = rewindTo(R.preFinal); R.rewound = true; try { return suggestFor(R, scopeId, nodeId, slot, limit) } finally { R.rewound = false; back() } }
  const NR = R.nodes.get(scopeId + '/' + nodeId);
  const S = NR && NR.sockets[slot];
  if (!S || !S.dom) return [];
  const ctx = R.scopes.get(scopeId).ctx;
  const dom = S.dom;
  const out = [];
  const tryHead = (head, base) => {
    let ty; try { ty = inferType(head) } catch (e) { return }
    const s = snapshot();
    try {
      let t = ty, f = head;
      for (let k = 0; k < 10; k++) {
        let w = t.t === 'pi' ? t : whnf(instMV(t));
        while (w.t === 'pi' && w.bi === 'implicit') { const m = newMeta(w.dom, ctx, { name: w.name }); f = App(f, m); t = instantiate(w.body, m); w = t.t === 'pi' ? t : whnf(instMV(t)) }
        const generic = !!metaHead(w.t === 'pi' ? w : safe(() => whnf(instMV(t))) || w);
        const s2 = snapshot();
        let ok = false, shown = null; DEFEQ_FUEL = 400000 - 40000;
        try {
          ok = isDefEq(t, dom, true);
          if (ok && S.hole) { assignMeta(S.hole, mkLam(ctx.map(FVar), f)); ok = !processPostponed(false).length }
          if (ok) shown = pp(t);
        } catch (e) { ok = false }
        restore(s2);
        if (ok) { out.push({ ...base, arity: k, exact: true, generic, result: shown }); break }
        if (w.t !== 'pi') break;
        const m = newMeta(w.dom, ctx, { name: w.name }); f = App(f, m); t = instantiate(w.body, m);
      }
    } catch (e) { }
    restore(s);
  };
  for (const id of ctx) { const key = R.localKey.get(id); if (key) tryHead(FVar(id), { kind: 'local', ref: { l: key }, label: local(id).name, local: true }) }
  for (let i = ENV.list.length - 1; i >= 0; i--) {
    const d = ENV.list[i];
    if (!declAllowed(d, R.decl)) continue;
    tryHead(Const(d.name), { kind: d.kind, ref: { c: d.name }, label: dispName(d.name) });
  }
  // builders
  let w = null; try { w = whnf(instMV(dom)) } catch (e) { }
  const builders = [];
  if (w && w.t === 'pi') {
    const names = []; let t = w;
    while (t.t === 'pi' && names.length < 6) { names.push(t.name && t.name !== '_' ? t.name : ['x', 'h', 'y', 'g'][names.length] || 'x'); t = instantiate(t.body, newFVar(t.name, t.dom)); t = t.t === 'pi' ? t : safe(() => whnf(instMV(t))) || t }
    builders.push({ kind: 'lam', names, label: 'function fun ' + names.join(' ') + ' ↦', exact: true, builder: true });
  }
  if (w && w.t === 'sort') {
    builders.push({ kind: 'arrow', label: 'type A → B', exact: true, builder: true });
    builders.push({ kind: 'pi', names: ['x'], label: 'type (x : A) → B', exact: true, builder: true });
    for (const l of [0, 1]) if (l + 1 <= w.l) builders.push({ kind: 'sort', ref: { s: l }, label: l ? 'Type' : 'Prop', exact: true, arity: 0 });
  }
  out.sort((a, b) => (b.exact - a.exact) || (a.generic - b.generic) || ((b.local || 0) - (a.local || 0)));
  return [...builders, ...out].slice(0, limit);
}
// Can `term : type` go into socket S? Checks the socket's type, then plugs the
// value into the socket's hole and replays every pending constraint, so a value
// that contradicts what the rest of the graph already requires is rejected.
// → 'yes' | 'no' (type does not fit) | 'value' (type fits, value contradicts)
function deepFits(R, scopeId, S, term, type) {
  if (!S || !S.dom || !S.hole) return 'no';
  if (R.preFinal && !R.rewound) { const back = rewindTo(R.preFinal); R.rewound = true; try { return deepFits(R, scopeId, S, term, type) } finally { R.rewound = false; back() } }
  const ctx = R.scopes.get(scopeId).ctx;
  const s = snapshot(); let res = 'no';
  try {
    DEFEQ_FUEL = 400000 - 40000;
    if (isDefEq(type, S.dom, true)) {
      if (meta(S.hole).val !== undefined) res = isDefEq(mkApps(MVar(S.hole), ctx.map(FVar)), term) && !processPostponed(false).length ? 'yes' : 'value';
      else { assignMeta(S.hole, mkLam(ctx.map(FVar), term)); res = processPostponed(false).length ? 'value' : 'yes' }
    }
  } catch (e) { res = 'no' }
  restore(s);
  return res;
}
// For a hole that the rest of the graph has already pinned to one value, that value.
function pinnedValue(holeId, ctx) {
  for (const c of MCTX.postponed) for (const [x, y] of [[c.a, c.b], [c.b, c.a]]) {
    const xi = safe(() => instMV(x)); if (!xi) continue;
    const f = getAppFn(xi);
    if (f.t !== 'mvar' || f.id !== holeId) continue;
    const args = getAppArgs(xi);
    if (args.length === ctx.length && args.every((a, i) => a.t === 'fvar' && a.id === ctx[i])) return safe(() => betaAll(instMV(y)));
  }
  return null;
}
// For a dragged output: which empty sockets in the scope accept it?
function compatibleSockets(R, scopeId, srcId) {
  if (R.preFinal && !R.rewound) { const back = rewindTo(R.preFinal); R.rewound = true; try { return compatibleSockets(R, scopeId, srcId) } finally { R.rewound = false; back() } }
  const SN = R.nodes.get(scopeId + '/' + srcId);
  const res = new Map();
  if (!SN || !SN.type) return res;
  const sc = R.work.scopes[scopeId];
  for (const NR of R.nodes.values()) {
    if (NR.scope !== scopeId) continue;
    NR.sockets.forEach((S, i) => {
      if (!S || !S.dom || S.src) return;
      if (NR.node.id === srcId || dependsOn(sc, srcId, NR.node.id)) { res.set(NR.node.id + ':' + i, 'cycle'); return }
      const v = deepFits(R, scopeId, S, SN.term, SN.type);
      res.set(NR.node.id + ':' + i, v === 'yes' ? 'yes' : v === 'value' ? 'value' : 'no');
    });
  }
  return res;
}

// ------------------------- exact placement checks ---------------------------
// The one true answer to "can this go here?": wire it in a copy of the
// workspace and run the full elaboration. Accepted iff that socket is fine and
// nothing else in the graph breaks. The live elaboration state is untouched.
function trialPlace(work, scopeId, destId, slot, srcIdOrNode, baseErrors) {
  const st = saveState();
  try {
    const w2 = JSON.parse(JSON.stringify(work));
    const sc = w2.scopes[scopeId];
    let srcId = srcIdOrNode;
    if (typeof srcIdOrNode === 'object') { const n = JSON.parse(JSON.stringify(srcIdOrNode)); sc.nodes.push(n); srcId = n.id }
    const dst = sc.nodes.find(n => n.id === destId);
    if (!dst || dst.inputs[slot] || srcId === destId || dependsOn(sc, srcId, destId)) return { ok: false, why: 'cycle' };
    dst.inputs[slot] = srcId;
    const R2 = elabWork(w2);
    const sk = R2.nodes.get(scopeId + '/' + destId)?.sockets[slot];
    if (!sk || sk.status === 'error') return { ok: false, why: 'type', msg: sk?.msg };
    const key = e => e.scope + '/' + e.node + ':' + e.slot;
    const base = new Set(Array.isArray(baseErrors) ? baseErrors.map(key) : []);
    const fresh = R2.errors.filter(e => !base.has(key(e)));
    const freshNode = [...R2.nodes.values()].find(x => (x.error || x.overflow) && !(x.scope === scopeId && x.node.id === srcId));
    if (fresh.length) return { ok: false, why: 'value', msg: fresh[0].msg, other: fresh[0] };
    if (freshNode && !(Array.isArray(baseErrors) && baseErrors.nodeErr && baseErrors.nodeErr.has(freshNode.scope + '/' + freshNode.node.id))) return { ok: false, why: 'value', msg: freshNode.error || 'too many arguments' };
    return { ok: true };
  } catch (e) { return { ok: false, why: 'error', msg: e.message } }
  finally { loadState(st) }
}

// --------------------------- term → graph -----------------------------------
function termKey(t) {
  switch (t.t) {
    case 'sort': return 'S' + t.l; case 'const': return 'C' + t.n; case 'fvar': return 'F' + t.id; case 'bvar': return 'B' + t.i; case 'mvar': return 'M' + t.id;
    case 'app': return '(' + termKey(t.f) + ' ' + termKey(t.a) + ')';
    case 'pi': return 'P[' + termKey(t.dom) + ']' + termKey(t.body);
    case 'lam': return 'L[' + termKey(t.dom) + ']' + termKey(t.body);
    case 'let': return 'T[' + termKey(t.val) + ']' + termKey(t.body);
  }
}
const niceName = n => (!n || n === '_') ? 'x' : n;
function workFromDecl(decl, wired = true) {
  resetState();
  const work = { decl: decl.name, scopes: {}, next: 0, mode: wired ? 'reference' : 'puzzle' };
  work.scopes.s0 = { id: 's0', parent: null, owner: null, nodes: [] };
  let v = decl.value;
  const keyOf = new Map();
  for (let i = 0; i < (decl.paramCount || 0); i++) {
    const x = newFVar(v.name, v.dom); keyOf.set(x.id, 'p' + i); v = instantiate(v.body, x);
  }
  buildScope(work, work.scopes.s0, v, keyOf, new Map());
  for (const sc of Object.values(work.scopes)) layoutScope(sc);
  if (!wired) for (const sc of Object.values(work.scopes)) for (const n of sc.nodes) n.inputs = n.inputs.map(() => null);
  return work;
}
function buildScope(work, sc, term, keyOf, letMap) {
  const memo = new Map();
  const add = node => { node.id = node.id || newNodeId(work); node.x = 0; node.y = 0; sc.nodes.push(node); return node.id };
  const headOf = fn => fn.t === 'const' ? { c: fn.n } : fn.t === 'fvar' ? { l: keyOf.get(fn.id) } : { s: fn.l };
  const nodeOf = t => {
    if (t.t === 'let') {
      const vid = nodeOf(t.val);
      const x = newFVar(t.name, t.type, t.val); letMap.set(x.id, { id: vid, scope: sc.id });
      return nodeOf(instantiate(t.body, x));
    }
    if (t.t === 'fvar' && letMap.has(t.id)) { const L = letMap.get(t.id); return L.scope === sc.id ? L.id : nodeOf(local(t.id).val) }
    const key = termKey(t);
    if (memo.has(key)) return memo.get(key);
    let id;
    if (t.t === 'lam' || (t.t === 'pi' && !(t.body.lb === 0 && t.bi !== 'implicit'))) {
      const kind = t.t; const names = [], xs = [], doms = [];
      let b = t;
      while (b.t === kind && (kind === 'lam' || !(b.body.lb === 0 && b.bi !== 'implicit')) && (kind === 'lam' || xs.length === 0 || b.dom.lb === 0 || true)) {
        if (kind === 'pi' && xs.length && collectFVars(b.dom).size && [...collectFVars(b.dom)].some(i => xs.some(x => x.id === i))) break;
        const x = newFVar(b.name, b.dom); names.push(niceName(b.name)); xs.push(x); doms.push(b.dom); b = instantiate(b.body, x);
      }
      const nid = newNodeId(work);
      const inner = { id: 's' + (++work.next), parent: sc.id, owner: nid, nodes: [] };
      work.scopes[inner.id] = inner;
      const node = { id: nid, kind, names, annot: false, scope: inner.id, inputs: kind === 'pi' ? doms.map(d => nodeOf(d)) : [] };
      id = add(node);
      xs.forEach((x, j) => keyOf.set(x.id, `${inner.id}.${j}`));
      buildScope(work, inner, b, keyOf, letMap);
    } else if (t.t === 'pi') {
      id = add({ kind: 'arrow', inputs: [nodeOf(t.dom), nodeOf(t.body)] });
    } else if (t.t === 'sort') {
      id = add({ kind: 'head', head: { s: t.l }, arity: 0, inputs: [] });
    } else {
      const fn = getAppFn(t), args = getAppArgs(t);
      if (fn.t === 'lam') return nodeOf(headBeta(t));
      if (fn.t === 'fvar' && letMap.has(fn.id)) return nodeOf(headBeta(mkApps(local(fn.id).val, args)));
      let ty = inferType(fn); const inputs = [];
      for (const a of args) {
        const w = ty.t === 'pi' ? ty : whnf(ty);
        if (w.bi !== 'implicit') inputs.push(nodeOf(a));
        ty = instantiate(w.body, a);
      }
      id = add({ kind: 'head', head: headOf(fn), arity: inputs.length, inputs });
    }
    memo.set(key, id);
    return id;
  };
  const g = nodeOf(term);
  sc.nodes.push({ id: 'goal', kind: 'goal', inputs: [g], x: 0, y: 0 });
}
function layoutScope(sc) {
  const byId = new Map(sc.nodes.map(n => [n.id, n])), rank = new Map();
  const r = n => { if (rank.has(n.id)) return rank.get(n.id); rank.set(n.id, 0); const v = n.inputs.length ? 1 + Math.max(0, ...n.inputs.filter(s => s && byId.has(s)).map(s => r(byId.get(s)))) : 0; rank.set(n.id, v); return v };
  sc.nodes.forEach(r);
  const goal = byId.get('goal');
  const maxR = Math.max(0, ...sc.nodes.filter(n => n.id !== 'goal').map(n => rank.get(n.id)));
  if (goal) rank.set('goal', maxR + 1);
  const rows = [];
  for (const n of sc.nodes) (rows[rank.get(n.id)] ??= []).push(n);
  const xs = new Map();
  rows.forEach((row, ri) => {
    if (!row) return;
    if (ri > 0) row.sort((a, b) => { const m = n => { const v = n.inputs.filter(s => xs.has(s)); return v.length ? v.reduce((s, id) => s + xs.get(id), 0) / v.length : 0 }; return m(a) - m(b) });
    const widths = row.map(nodeWidth), total = widths.reduce((a, b) => a + b, 0) + (row.length - 1) * 36;
    let x = -total / 2;
    row.forEach((n, i) => { n.x = Math.round(x); n.y = ri * 178; xs.set(n.id, x + widths[i] / 2); x += widths[i] + 36 });
  });
}
