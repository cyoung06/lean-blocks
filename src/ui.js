'use strict';
// ============================================================================
// ui.js — the block editor. Pure presentation over graph.js / tt.js.
// ============================================================================
const $ = id => document.getElementById(id);
const SVGNS = 'http://www.w3.org/2000/svg';
function el(tag, attrs = {}, parent) { const e = document.createElementNS(SVGNS, tag); for (const k in attrs) e.setAttribute(k, attrs[k]); if (parent) parent.append(e); return e }
function h(tag, attrs = {}, ...kids) {
  const e = document.createElement(tag);
  for (const k in attrs) { if (k === 'class') e.className = attrs[k]; else if (k.startsWith('on')) e[k] = attrs[k]; else if (k === 'html') e.innerHTML = attrs[k]; else e.setAttribute(k, attrs[k]) }
  for (const c of kids.flat()) if (c != null && c !== false) e.append(c.nodeType ? c : document.createTextNode(String(c)));
  return e;
}
const shorten = (s, n) => s && s.length > n ? s.slice(0, n - 1) + '…' : (s || '');

// ------------------------------ glyphs --------------------------------------
// A type is drawn as one polygon: an atom is a keyed silhouette, an
// application is a frame whose lower edge carries its arguments' outlines.
const pal = ['#537eaa', '#9b7650', '#628d80', '#8974ae', '#3f8f9e', '#728c52']; // no red-ish hues: red means error
let ATOMS = new Map();
function seedAtoms() { ATOMS = new Map(); for (const d of ENV.list) { const n = dispName(d.name); if (!ATOMS.has(n)) ATOMS.set(n, ATOMS.size) } }
function atomIdx(s) { if (ATOMS.has(s)) return ATOMS.get(s); let x = 7; for (const c of s) x = (x * 31 + c.codePointAt(0)) >>> 0; return 40 + x % 900 }
const isMetaS = t => typeof t === 'string' && t.startsWith('?');
const unknownT = t => Array.isArray(t) ? t.some(unknownT) : isMetaS(t);
const headS = t => Array.isArray(t) ? headS(t[0]) : t;
function col(t) { return unknownT(t) || headS(t) === '□' ? '#8294ac' : pal[atomIdx(headS(t)) % pal.length] }
// Holes cut into the current glyph (input slots of function types), and the
// leaves drawn so far (so each can be labelled with its name).
let HOLES = null, LEAVES = null;
function outline(t, x, y, w, h, time = 0) {
  let l = x - w / 2, r = x + w / 2, u = y - h / 2, b = y + h / 2, al = x - w * .12, ar = x + w * .12;
  // A function type looks like what it does: a plate with ONE hole shaped like
  // the input, on top of the result. a → b → c is a → (b → c), so the result of
  // the top plate is itself a function shape (a b-plate on a c body): curried.
  if (Array.isArray(t) && t[0] === 'Π' && t.length === 3) {
    let depth = 0; for (let q = t; Array.isArray(q) && q[0] === 'Π' && q.length === 3; q = q[2]) depth++;
    const ph = h * .42 / (1 + .55 * (depth - 1));
    const body = outline(t[2], x, u + ph + (h - ph) / 2, w, h - ph, time);
    if (HOLES) {
      const d = t[1], sw = Array.isArray(d) ? Math.min(w * .5, 60) : Math.min(w * .3, ph * .95);
      HOLES.push(outline(d, x, u + ph * .52, sw, ph * .64, time));
    }
    return [[ar, u], [r - w * .02, u], [r, u + ph * .2], [r, u + ph], ...body.slice(1), [l, u + ph], [l, u + ph * .2], [l + w * .02, u], [al, u]];
  }
  if (Array.isArray(t)) {
    let n = t.length, rail = h * .21, rb = u + rail, ct = rb + h * .10, ch = b - ct, weights = t.map(z => Array.isArray(z) ? Math.min(3, Math.sqrt(z.length)) : .6 + .14 * leafLen(z)), total = weights.reduce((a, b) => a + b, 0), bounds = [l];
    weights.forEach(v => bounds.push(bounds.at(-1) + w * v / total));
    let pts = [[ar, u], [r - w * .025, u], [r, u + rail * .28], [r, rb]];
    for (let i = n - 1; i >= 0; i--) { let step = bounds[i + 1] - bounds[i], child = outline(t[i], bounds[i] + step * .5, ct + ch / 2, step * .85, ch, time); pts.push([child[0][0], rb], ...child, [child.at(-1)[0], rb]) }
    pts.push([l, rb], [l, u + rail * .28], [l + w * .025, u], [al, u]); return pts;
  }
  if (t === '□') { if (LEAVES) LEAVES.push({ x, y, w, h, t }); return [[ar, u], [r, u], [r, b], [l, b], [l, u], [al, u], [al, u + h * .18], [ar, u + h * .18]] }
  if (LEAVES && !Array.isArray(t)) LEAVES.push({ x, y, w, h, t });
  if (isMetaS(t)) {
    // each distinct unknown gets its own wave (frequency, depth, side), all still wavy = "not yet known"
    const k = atomIdx(t), fr = 2 + k % 4, dp = .2 + (k >> 2) % 4 * .06, ph = (k % 7);
    let pts = [[ar, u], [r, u]];
    if ((k >> 4) % 2) { for (let i = 1; i <= 18; i++) { let q = i / 18; pts.push([r - w * dp * (.5 + .5 * Math.sin(q * Math.PI * fr + time + ph)) * Math.sin(q * Math.PI), u + q * h]) } pts.push([l, b]) }
    else { pts.push([r, b], [l, b]); for (let i = 1; i <= 18; i++) { let q = i / 18; pts.push([l + w * dp * (.5 + .5 * Math.sin(q * Math.PI * fr + time + ph)) * Math.sin(q * Math.PI), b - q * h]) } }
    pts.push([l, u], [al, u]); return pts;
  }
  return leafShape(atomIdx(t), x, y, w, h);
}
// Leaf silhouettes: 12 families × small variations. Every outline runs
// clockwise from just right of top-centre to just left of it, so it can hang
// from a parent frame's rail like any other child.
function leafShape(k, x, y, w, h) {
  const l = x - w / 2, r = x + w / 2, u = y - h / 2, b = y + h / 2, al = x - w * .12, ar = x + w * .12;
  const fam = k % 12, vi = Math.floor(k / 12), v = (vi % 5) / 5, cyc = Math.floor(vi / 5);
  const arc = (cx, cy, rx, ry, a0, a1, n = 10) => { const out = []; for (let i = 0; i <= n; i++) { const a = a0 + (a1 - a0) * i / n; out.push([cx + rx * Math.cos(a), cy + ry * Math.sin(a)]) } return out };
  switch (fam) {
    case 0: { // notched rectangles (the original families)
      const f = vi % 6, d = .11 + .24 * ((cyc % 37 + 1) / 38), vv = .22 + .27 * ((Math.floor(cyc / 37) % 19 + 1) / 20);
      if (f === 0) return [[ar, u], [r, u], [r, b], [l, b], [l, u + h * (vv + .25)], [l + w * d, u + h * (vv + .25)], [l + w * d, u + h * vv], [l, u + h * vv], [l, u], [al, u]];
      if (f === 1) return [[ar, u], [r - w * d, u], [r, u + h * vv], [r, b], [l, b], [l, u], [al, u]];
      if (f === 2) return [[ar, u], [r, u], [r, b - h * vv], [r - w * d, b - h * vv], [r - w * d, b], [l, b], [l, u], [al, u]];
      if (f === 3) return [[ar, u], [r, u], [r, b], [l, b], [l, u + h * vv], [l + w * d, u], [al, u]];
      if (f === 4) return [[ar, u], [r, u], [r, b], [x + w * d, b], [x, b - h * vv], [x - w * d, b], [l, b], [l, u], [al, u]];
      return [[ar, u], [r, u], [r, u + h * vv], [r - w * d, u + h * vv], [r - w * d, u + h * (vv + .24)], [r, u + h * (vv + .24)], [r, b], [l, b], [l, u], [al, u]];
    }
    case 1: return arc(x, y, w / 2, h / 2, -Math.PI / 2 + .25, Math.PI * 1.5 - .25, 24); // ellipse
    case 2: return [[x + w * .08, u + h * .08], [r, y], [x, b], [l, y], [x - w * .08, u + h * .08]]; // diamond
    case 3: return [[ar, u], [r, u], [x + w * .08 * v, b], [x - w * .08 * v, b], [l, u], [al, u]]; // triangle
    case 4: { const c = .18 + .1 * v; return [[ar, u], [r - w * c, u], [r, y], [r - w * c, b], [l + w * c, b], [l, y], [l + w * c, u], [al, u]] } // hexagon
    case 5: { const s = .45 + .2 * v; return [[ar, u], [r, u], [r, u + h * s], [x, b], [l, u + h * s], [l, u], [al, u]] } // house (pointing down)
    case 6: { const rr = Math.min(h / 2, w / 2); return [[ar, u], [r - rr, u], ...arc(r - rr, y, rr, h / 2, -Math.PI / 2, Math.PI / 2, 8).slice(1), [l + rr, b], ...arc(l + rr, y, rr, h / 2, Math.PI / 2, Math.PI * 1.5, 8).slice(1), [al, u]] } // pill
    case 7: { const c = .16 + .12 * v; return [[ar, u], [r, u], [r - w * c, b], [l + w * c, b], [l, u], [al, u]] } // trapezoid
    case 8: { const c = .25 + .2 * v; return [[ar, u], [r, u], [r, b], [x, b - h * c], [l, b], [l, u], [al, u]] } // chevron cut
    case 9: { const a = .3 + .08 * v, c = .3 + .08 * v; return [[ar, u], [r - w * a, u], [r - w * a, u + h * c], [r, u + h * c], [r, b - h * c], [r - w * a, b - h * c], [r - w * a, b], [l + w * a, b], [l + w * a, b - h * c], [l, b - h * c], [l, u + h * c], [l + w * a, u + h * c], [l + w * a, u], [al, u]] } // cross
    case 10: { const n = 3 + (vi % 2), out = [[ar, u], [r, u], [r, b - h * .2]]; for (let i = n - 1; i >= 0; i--) { const cx = l + w * (i + .5) / n; out.push(...arc(cx, b - h * .2, w / n / 2, h * .2, 0, Math.PI, 6)) } out.push([l, u], [al, u]); return out } // scalloped
    default: { const c = .22 + .12 * v; return [[ar, u], [r - w * c, u], [r, y], [r - w * c, b], [l, b], [l + w * c * .6, y], [l, u], [al, u]] } // arrow tag
  }
}
function glyph(t, x, y, w, h, time = 0) {
  const outer = HOLES; HOLES = [];
  const sub = pts => pts.map(([a, b], i) => `${i ? 'L' : 'M'}${a.toFixed(2)} ${b.toFixed(2)}`).join(' ') + ' Z';
  const main = sub(outline(t, x, y, w, h, time));
  const holes = HOLES.map(sub).join(' ');
  HOLES = outer;
  return holes ? main + ' ' + holes : main;
}
function leafLen(z) { const n = typeof z === 'string' && !z.startsWith('?') && !z.startsWith('#') ? z.split('.').pop() : '·'; return Math.min(9, n.length) }
function gsize(t) {
  if (!Array.isArray(t)) return [Math.max(30, 10 + 8.5 * leafLen(t)), 30];
  if (Array.isArray(t) && t[0] === 'Π') { let d = 0, q = t; while (Array.isArray(q) && q[0] === 'Π' && q.length === 3) { d++; q = q[2] } const [bw, bh] = gsize(q); return [Math.min(440, Math.max(60, bw + 8)), Math.min(96, bh + 22 * d)] }
  return [Math.min(440, 26 + t.reduce((a, z) => a + (Array.isArray(z) ? 26 * Math.sqrt(z.length) + 6 * z.length : 10 + 6 * leafLen(z)), 0)), 43];
}
// display tree of a term: heads with explicit arguments, Π/λ as frames
// Shapes show *values*, so data is drawn in computed form: `two`, `succ one`
// and `add one one` are the same value and get the same shape. Only data
// (inhabitants of a Type, not propositions or types) is normalised, and only
// when the result is built from constructors and variables.
const CANON = new Map();
function canonData(t) {
  if (t.mv || t.lb) return null;
  const key = termKey(t);
  if (CANON.has(key)) return CANON.get(key);
  let res = null;
  try {
    const ty = whnf(inferType(t));
    const hd = getAppFn(ty);
    const ind = hd.t === 'const' ? ENV.get(hd.n) : null;
    if (ind && ind.kind === 'ind' && ind.level > 0) {
      let size = 0;
      const nf = x => {
        if (++size > 40) throw 0;
        const w = whnf(x);
        if (w.t === 'fvar') return w;
        const f = getAppFn(w), as = getAppArgs(w);
        const c = f.t === 'const' ? ENV.get(f.n) : null;
        if (!c || c.kind !== 'ctor') throw 0;
        return mkApps(f, [...as.slice(0, c.nparams), ...as.slice(c.nparams).map(nf)]);
      };
      const n = nf(t);
      if (termKey(n) !== key) res = n;
    }
  } catch (e) { res = null }
  CANON.set(key, res);
  return res;
}
function dtree(t, depth = 0) {
  if (!t) return '?';
  try { t = instMV(t) } catch (e) { }
  // cut off deep structure as a single mark: wavy if anything unknown is inside
  const isHole = (t.t === 'mvar') || (t.t === 'app' && getAppFn(t).t === 'mvar'); // unknowns keep their own wave
  if (!isHole && (depth > 4 || (depth > 3 && (t.t === 'app' || t.t === 'pi' || t.t === 'lam')))) {
    if (!t.mv) return '…';
    const m = [...collectMetas(t)][0]; // too deep to draw: show the hidden unknown's own wave
    return m ? '?' + (meta(m)?.name || '') + '#' + m : '?…';
  }
  if (t.t === 'const' || (t.t === 'app' && getAppFn(t).t !== 'mvar')) { const c = canonData(t); if (c) t = c }
  switch (t.t) {
    case 'sort': return t.l === 0 ? 'Prop' : t.l === 1 ? 'Type' : t.l >= SORT_STAR ? 'Sort*' : 'Type ' + (t.l - 1);
    case 'const': return dispName(t.n);
    case 'fvar': return local(t.id)?.name || 'x';
    case 'bvar': return '#' + t.i;
    case 'mvar': return '?' + (meta(t.id)?.name || '') + '#' + t.id;
    case 'app': {
      const fn = getAppFn(t), args = getAppArgs(t);
      if (fn.t === 'mvar') { const ml = metaLabel(fn, args), nm = ml.name + '#' + fn.id; return ml.extra.length ? [nm, ...ml.extra.map(a => dtree(a, depth + 1))] : nm }
      const mask = explicitMask(fn, args), ex = args.filter((_, i) => mask[i]);
      return ex.length ? [dtree(fn, depth + 1), ...ex.map(a => dtree(a, depth + 1))] : dtree(fn, depth);
    }
    case 'pi': return ['Π', dtree(t.dom, depth + 1), dtree(t.body, depth + 1)];
    case 'lam': return ['λ', dtree(t.dom, depth + 1), dtree(t.body, depth + 1)];
    case 'let': return dtree(instantiate(t.body, t.val), depth);
  }
  return '?';
}
let ANIM = [];
// Short readable text for a leaf of the shape tree.
function leafNames(s) {
  if (typeof s !== 'string') return ['·'];
  if (s === '…' || s === '?…') return ['…'];
  if (s.startsWith('?')) return ['?'];
  if (s.startsWith('#')) return ['·'];
  if (s === '□') return [''];
  const n = s.split('.').pop();
  return [n, n.slice(0, 4), n.slice(0, 3), n.slice(0, 1)];
}
function tileEl(parent, dt, x, y, w, h, opts = {}) {
  const c = col(dt);
  const prev = LEAVES; LEAVES = [];
  const d = glyph(dt, x, y, w, h);
  const leaves = LEAVES; LEAVES = prev;
  const e = el('path', { d, class: 'tile', fill: opts.fill ?? (c + '38'), stroke: opts.stroke ?? c }, parent);
  if (unknownT(dt)) ANIM.push([e, dt, x, y, w, h]);
  if (!opts.noLabels) for (const lf of leaves) {
    // largest variant of the name that fits the leaf
    for (const txt of leafNames(lf.t)) {
      if (!txt) break;
      const fs = Math.min(lf.h * .5, (lf.w * .92) / (txt.length * .62));
      if (fs < 5.2 && txt.length > 1) continue;
      if (fs < 4.2) break;
      const te = el('text', { x: lf.x, y: lf.y + fs * .36, class: 'leaf', 'font-size': fs.toFixed(1), fill: txt === '?' ? '#5f7088' : col(lf.t) }, parent);
      te.textContent = txt;
      break;
    }
  }
  return e;
}
// A block whose output is itself a type (a statement) is drawn as a hollow
// MOLD of that type's shape: the shape its proofs/values will have.
function sortOf(t) { try { const w = whnf(instMV(t)); return w.t === 'sort' ? w.l : null } catch (e) { return null } }
// One rule for every block, whatever level it lives on: the big shape is its
// TYPE (what it fits into), the badge is the VALUE's own shape (what it is).
function outShape(NR) {
  const label = NR && NR.typeF ? pp(NR.typeF) : '?';
  let value = null; try { value = NR && NR.term ? betaAll(instMV(NR.term)) : null } catch (e) { }
  return { dt: dtree(NR && NR.typeF), vdt: value ? dtree(value, 2) : '?', value, label, mold: false };
}
function valueBadge(parent, vdt, x, y) {
  const g = el('g', { class: 'vbadge', transform: `translate(${x},${y})` }, parent);
  el('rect', { x: -13, y: -13, width: 26, height: 26, rx: 7, class: 'vbadge-bg' }, g);
  tileEl(g, vdt, 0, 0, Array.isArray(vdt) ? 22 : 16, Array.isArray(vdt) ? 18 : 16);
  return g;
}
// The extractable parts of a block's output (generated projections of
// single-constructor types, also through definitions like Prime → And).
function partsOf(NR) {
  if (!NR || !NR.typeF || !NR.term || NR.error) return [];
  let w; try { w = whnf(instMV(NR.typeF)) } catch (e) { return [] }
  const h = getAppFn(w); if (h.t !== 'const') return [];
  const d = ENV.get(h.n); if (!d || !d.parts || !d.parts.length) return [];
  const args = getAppArgs(w);
  return d.parts.filter(p => declAllowed(ENV.get(p.name), curDecl()) && !hiddenByWorld(ENV.get(p.name))).map(p => {
    let ty = null; try { ty = betaAll(instMV(inferType(mkApps(Const(p.name), [...args, NR.term])))) } catch (e) { }
    return { ...p, ty };
  }).filter(p => p.ty);
}
// Sealed propositions (no extractable parts) can be *opened* while proving
// another proposition: Exists → one case (w, h), Or → two cases, False → none.
function openableOf(NR) {
  if (!NR || !NR.typeF || !NR.term || NR.error) return null;
  let w; try { w = whnf(instMV(NR.typeF)) } catch (e) { return null }
  const h = getAppFn(w); if (h.t !== 'const') return null;
  const d = ENV.get(h.n);
  if (!d || d.kind !== 'ind' || d.level !== 0 || !d.open || !declAllowed(ENV.get(d.open), curDecl()) || hiddenByWorld(ENV.get(d.open))) return null;
  if (d.ctors.length === 1 && (d.parts || []).length) return null; // takes parts instead (e.g. And)
  if (d.ctors.length === 1 && !ENV.get(d.ctors[0]).nfields) return null; // nothing inside (True)
  return d;
}
function fieldNames(ctorName) {
  const c = ENV.get(ctorName); let t = c.type; const out = [];
  for (let i = 0; i < c.nparams && t.t === 'pi'; i++) t = instantiate(t.body, newFVar(t.name, t.dom));
  while (t.t === 'pi') {
    let nm = t.name && t.name !== '_' ? t.name : null;
    if (!nm) { let isProp = false; try { isProp = sortOf(inferType(t.dom)) === 0 } catch (e) { } nm = isProp ? 'h' : 'x' }
    let base = nm, k = 2; while (out.includes(nm)) nm = base + k++;
    out.push(nm); t = instantiate(t.body, newFVar(nm, t.dom));
  }
  return out;
}
// kind: 'prop' (statement) = one inner line · 'data' (data type) = dotted inner
// line · 'sort' (type of types) = double outline. One rung up = one more ring.
// Blueprint style: a type is the *plan* of its shape — the outline drawn on
// grid paper — with a small tag for its rung: P statement, T data type, ★ sort.
function blueprintEl(parent, dt, x, y, w, h, opts = {}) {
  const kind = opts.kind || 'prop', empty = opts.fill === '#f8faff';
  const c = empty ? '#8fb0d4' : (opts.stroke || col(dt));
  const g = el('g', { class: 'bp bp-' + kind }, parent);
  const outer = el('path', { d: glyph(dt, x, y, w, h), class: 'tile', fill: 'url(#bpgrid)', stroke: c, 'stroke-width': 1.6, 'stroke-dasharray': empty ? '4 3' : 'none' }, g);
  if (unknownT(dt)) ANIM.push([outer, dt, x, y, w, h]);
  if (!opts.noTag) {
    const tx = x + w / 2 - 1, ty = y - h / 2 + 1, r = Math.max(5.5, Math.min(8, h * .2));
    el('circle', { cx: tx, cy: ty, r, fill: kind === 'sort' ? '#6b4fa3' : kind === 'data' ? '#8a6a2f' : kind === 'any' ? '#8292a8' : '#2f6db0', stroke: '#fff', 'stroke-width': 1.2, 'pointer-events': 'none' }, g);
    const t = el('text', { x: tx, y: ty + r * .38, 'text-anchor': 'middle', 'font-size': r * 1.15, 'font-weight': 700, fill: '#fff', 'font-family': 'system-ui', 'pointer-events': 'none' }, g);
    t.textContent = kind === 'sort' ? '★' : kind === 'data' ? 'T' : kind === 'any' ? '?' : 'P';
  }
  return outer;
}
function moldEl(parent, dt, x, y, w, h, opts = {}) {
  if (S.typeStyle !== 'mold') return blueprintEl(parent, dt, x, y, w, h, opts);
  const c = opts.stroke || col(dt), kind = opts.kind || 'prop';
  const g = el('g', { class: 'mold mold-' + kind }, parent);
  const outer = el('path', { d: glyph(dt, x, y, w, h), class: 'tile', fill: opts.fill || '#ffffff', stroke: c, 'stroke-width': 2 }, g);
  const ring = (k, attrs) => el('path', { d: glyph(dt, x, y, w * k, h * k), fill: 'none', stroke: c, 'stroke-linejoin': 'round', 'pointer-events': 'none', ...attrs }, g);
  if (kind === 'sort') { ring(.86, { 'stroke-width': 1.6 }); ring(.62, { 'stroke-width': 1, opacity: .55, 'stroke-dasharray': '2 2' }) }
  else if (kind === 'data') ring(.72, { 'stroke-width': 1.1, opacity: .7, 'stroke-dasharray': '2 2' });
  else ring(.72, { 'stroke-width': 1, opacity: .55 });
  if (unknownT(dt)) ANIM.push([outer, dt, x, y, w, h]);
  return outer;
}
function miniBadge(vdt) {
  const sv = el('svg', { width: 18, height: 18, viewBox: '0 0 18 18', class: 'minibadge' });
  el('rect', { x: .5, y: .5, width: 17, height: 17, rx: 5, fill: '#fff', stroke: '#c9d3e0' }, sv);
  el('path', { d: glyph(vdt, 9, 9, 11, 11), fill: col(vdt) + '38', stroke: col(vdt), 'stroke-width': 1, 'stroke-linejoin': 'round' }, sv);
  return sv;
}
function miniGlyph(dt, size = 22, mold = false) {
  if (mold) {
    const sv = el('svg', { width: size + 4, height: size + 4, viewBox: `0 0 ${size + 4} ${size + 4}` });
    moldEl(sv, dt, (size + 4) / 2, (size + 4) / 2, size * .82, size * .82, { kind: mold === true ? 'prop' : mold });
    return sv;
  }
  const s = el('svg', { width: size + 4, height: size + 4, viewBox: `0 0 ${size + 4} ${size + 4}` });
  const [w, h] = Array.isArray(dt) ? [size, size * .8] : [size * .8, size * .8];
  el('path', { d: glyph(dt, (size + 4) / 2, (size + 4) / 2, w, h), fill: col(dt) + '38', stroke: col(dt), 'stroke-width': 1.2, 'stroke-linejoin': 'round' }, s);
  return s;
}
function bigGlyph(dt, W = 280, H = 120) {
  const s = el('svg', { width: W, height: H, viewBox: `0 0 ${W} ${H}` });
  const w = Array.isArray(dt) ? W - 30 : 80, hh = Array.isArray(dt) ? H - 20 : 80;
  tileEl(s, dt, W / 2, H / 2, w, hh).setAttribute('stroke-width', 1.6);
  return s;
}
function resultType(t) { let i = 0; while (i++ < 30) { const w = t.t === 'pi' ? t : null; if (!w) break; t = instantiate(w.body, newFVar(w.name, w.dom)) } return t }

// ------------------------------ multi-line terms ---------------------------
function ppLong(t, names = [], ind = 0, width = 88) {
  const one = ppx(t, names, 0);
  if (one.length + ind <= width) return one;
  const pad = ' '.repeat(ind + 2);
  const wrap = (s, x) => (x.t === 'app' && !(getAppFn(x).t === 'mvar' && !metaLabel(getAppFn(x), getAppArgs(x)).extra.length)) || x.t === 'lam' || x.t === 'pi' || x.t === 'let' ? '(' + s + ')' : s;
  switch (t.t) {
    case 'lam': {
      const ns = []; let b = t, nm = names;
      while (b.t === 'lam') { const n = freshName(b.name, nm); ns.push(n); nm = [...nm, n]; b = b.body }
      return `fun ${ns.join(' ')} =>\n${pad}${ppLong(b, nm, ind + 2, width)}`;
    }
    case 'let': { const n = freshName(t.name, names); return `let ${n} := ${ppLong(t.val, names, ind + 2, width)}\n${' '.repeat(ind)}${ppLong(t.body, [...names, n], ind, width)}` }
    case 'app': {
      const fn = getAppFn(t), args = getAppArgs(t);
      if (fn.t === 'mvar') return one;
      const mask = explicitMask(fn, args), ex = args.filter((_, i) => mask[i]);
      if (!ex.length) return one;
      const parts = ex.map(a => { const s = ppLong(a, names, ind + 3, width); return wrap(s, a).replace(/\n/g, '\n ') });
      return ppx(fn, names, 1024) + parts.map(p => '\n' + pad + p).join('');
    }
  }
  return one;
}

// ------------------------------ state ---------------------------------------
const STORE_KEY = 'shapeblocks.v1';
const S = { back: [], typeStyle: localStorage.getItem('shapeblocks.typeStyle') || 'blueprint', showHints: true, fits: null, hints: null, lib: null, libEdited: false, loadErrors: [], decl: null, store: { works: {}, solved: {} }, scope: 's0', R: null, sel: null, pick: null, views: {}, compat: null, refCache: new Map(), hist: {}, bottom: 'term', revealed: {}, geom: new Map(), search: '' };
function saveStore() {
  try { localStorage.setItem(STORE_KEY, JSON.stringify({ lib: S.libEdited ? S.lib : null, works: S.store.works, solved: S.store.solved, decl: S.decl })) } catch (e) { }
}
function loadStore() { try { return JSON.parse(localStorage.getItem(STORE_KEY) || '{}') } catch (e) { return {} } }
const curDecl = () => ENV.get(S.decl);
function modeOf() { return S.store.works[S.decl]?.mode || 'build' }
function curWork() {
  const d = curDecl(); if (!d) return null;
  const m = modeOf();
  if (m === 'reference') { if (!S.refCache.has(d.name)) S.refCache.set(d.name, workFromDecl(d, true)); return S.refCache.get(d.name) }
  const entry = S.store.works[d.name];
  if (!entry[m]) entry[m] = m === 'puzzle' && d.value ? workFromDecl(d, false) : blankWork(d);
  return entry[m];
}
const editable = () => modeOf() !== 'reference';
function isWorkspaceDecl(d) { return d && (d.kind === 'thm' || d.kind === 'def' || (d.kind === 'axiom' && d.unproved)) && !d.generated }

// ------------------------------ library ------------------------------------
function applyLibrary() {
  const r = loadLibrary([{ name: 'game.lean', text: S.lib[0] }, { name: 'primes.lean', text: S.lib[1] }]);
  S.loadErrors = r.errors;
  seedAtoms(); S.refCache = new Map(); CANON.clear();
  renderLevels();
  return r.errors;
}
// ---------------- definition equivalence ----------------
// A definition is only "built" if it means the same as the library's:
// either definitionally equal (checked by computation), or proven equal.
function isUserDef(d) { return d && d.kind === 'def' && d.value && !d.generated && !d.synthetic }
function defEquivalent(d, term) {
  if (!d.value || !term || term.mv) return null;
  DEFEQ_FUEL = 400000 - 80000;
  try { return isDefEq(term, d.value) } catch (e) { return false }
}
// ---- test cases: run both definitions on generated inputs and compare ----
// Inputs come from the constructors of each argument's type (nothing built in).
function enumValues(ty, depth) {
  let w; try { w = whnf(ty) } catch (e) { return null }
  const hd = getAppFn(w), ind = hd.t === 'const' ? ENV.get(hd.n) : null;
  if (!ind || ind.kind !== 'ind' || ind.level === 0 || ind.nindices) return null;
  const params = getAppArgs(w), out = [], seen = new Set();
  const build = (d) => {
    const res = [];
    for (const cn of ind.ctors) {
      const c = ENV.get(cn); let ct = c.type;
      for (const p of params) { const pw = ct.t === 'pi' ? ct : whnf(ct); ct = instantiate(pw.body, p) }
      // fields: each must be enumerable and not depend on earlier fields
      let combos = [[]], ok = true, cur = ct;
      for (let i = 0; i < c.nfields; i++) {
        const cw = cur.t === 'pi' ? cur : whnf(cur);
        if (cw.body.lb) { ok = false; break }
        if (d === 0) { ok = false; break }
        const vals = enumValues(cw.dom, d - 1);
        if (!vals || !vals.length) { ok = false; break }
        combos = combos.flatMap(cb => vals.map(v => [...cb, v])).slice(0, 12);
        cur = cw.body;
      }
      if (ok) for (const cb of combos) res.push(mkApps(Const(cn), [...params, ...cb]));
    }
    return res;
  };
  for (const v of build(depth)) { const k = termKey(v); if (!seen.has(k)) { seen.add(k); out.push(v) } }
  return out.slice(0, 6);
}
// full evaluation to constructors; throws if stuck or too big
function evalData(t) {
  let size = 0;
  const nf = x => {
    if (++size > 4000) throw new Error('too big');
    const w = whnf(x), f = getAppFn(w), as = getAppArgs(w);
    const c = f.t === 'const' ? ENV.get(f.n) : null;
    if (!c || c.kind !== 'ctor') throw new Error('stuck');
    return mkApps(f, [...as.slice(0, c.nparams), ...as.slice(c.nparams).map(nf)]);
  };
  return nf(t);
}
// compact printing: a chain of one unary constructor reads as `succ³ zero`
function ppValue(t) {
  const f = getAppFn(t), as = getAppArgs(t);
  const c = f.t === 'const' ? ENV.get(f.n) : null;
  if (c && c.kind === 'ctor' && c.nfields === 1) {
    let n = 0, x = t;
    while (getAppFn(x).t === 'const' && getAppFn(x).n === f.n) { n++; x = getAppArgs(x).at(-1) }
    if (n > 1) return `${dispName(f.n)}${String(n).split('').map(ch => '⁰¹²³⁴⁵⁶⁷⁸⁹'[ch]).join('')} ${ppValue(x)}`;
  }
  return pp(t);
}
// Is a closed statement true? Bounded search: try to build a proof from the
// type's own constructors (small witnesses only). 'T' | 'F' | '?' (unknown).
function truthOf(P) {
  let budget = 3000;
  const go = (P, depth) => {
    if (--budget < 0 || depth > 6) return '?';
    let w; try { w = whnf(P) } catch (e) { return '?' }
    if (w.t === 'pi') {
      if (!w.body.lb) { // A → B
        const a = go(w.dom, depth + 1); if (a === 'F') return 'T';
        const b = go(w.body, depth + 1); if (b === 'T') return 'T';
        return a === 'T' && b === 'F' ? 'F' : '?';
      }
      const vals = enumValues(w.dom, 4); if (!vals) return '?'; // ∀ x, … over small values
      let all = 'T';
      for (const v of vals) { const r = go(instantiate(w.body, v), depth + 1); if (r === 'F') return 'F'; if (r === '?') all = '?' }
      return all;
    }
    const hd = getAppFn(w), ind = hd.t === 'const' ? ENV.get(hd.n) : null;
    if (!ind || ind.kind !== 'ind') return '?';
    const args = getAppArgs(w), params = args.slice(0, ind.nparams), idx = args.slice(ind.nparams);
    let unknown = false;
    for (const cn of ind.ctors) {
      const c = ENV.get(cn); let ct = c.type;
      for (const p of params) ct = instantiate((ct.t === 'pi' ? ct : whnf(ct)).body, p);
      // depth-first over fields: data fields get small values, proof fields must be true
      const fill = (ct, k) => {
        if (k === c.nfields) {
          const ra = getAppArgs(ct).slice(ind.nparams);
          try { return ra.every((a, i) => isDefEq(a, idx[i])) ? 'T' : 'F' } catch (e) { return '?' }
        }
        const cw = ct.t === 'pi' ? ct : whnf(ct);
        let isProp = false; try { isProp = ensureSort(inferType(cw.dom)) === 0 } catch (e) { return '?' }
        if (isProp) { const r = go(cw.dom, depth + 1); if (r !== 'T') return r; return fill(instantiate(cw.body, Const('True')), k + 1) }
        const vals = enumValues(cw.dom, 4); if (!vals) return '?';
        let res = 'F';
        for (const v of vals) { const r = fill(instantiate(cw.body, v), k + 1); if (r === 'T') return 'T'; if (r === '?') res = '?' }
        return res;
      };
      const r = fill(ct, 0);
      if (r === 'T') return 'T';
      if (r === '?') unknown = true;
    }
    return unknown ? '?' : 'F';
  };
  DEFEQ_FUEL = 0;
  return go(P, 0);
}
function runStatementTests(d, term, argTys) {
  const pools = argTys.map(t => enumValues(t, 3));
  if (pools.some(p => !p || !p.length)) return { untestable: 'some argument has no small values to try' };
  let combos = [[]];
  for (const p of pools) combos = combos.flatMap(cb => p.map(v => [...cb, v]));
  combos = combos.slice(0, 30);
  const rows = [];
  for (const args of combos) {
    const want = truthOf(mkApps(Const(d.name), args)), mine = truthOf(mkApps(term, args));
    if (want === '?' || mine === '?') continue;
    rows.push({ args, mine, want, truth: true, ok: mine === want });
  }
  return { rows, passed: rows.filter(r => r.ok).length, total: rows.length };
}
function runTests(d, term) {
  const xs = []; let ty = d.type;
  const argTys = [];
  while (true) { let w; try { w = ty.t === 'pi' ? ty : whnf(ty) } catch (e) { break } if (w.t !== 'pi') break; if (w.body.lb) return { untestable: 'an argument type depends on an earlier argument' }; argTys.push(w.dom); ty = w.body }
  let level = null; try { level = ensureSort(inferType(ty)) } catch (e) { }
  const statement = level === 1 && sortOf(ty) === 0;
  if (!statement && (level === 0 || level === null || sortOf(ty) !== null)) return { untestable: 'it produces a type' };
  if (statement) return runStatementTests(d, term, argTys);
  if (enumValues(ty, 1) === null) return { untestable: 'its result is not a data type built from constructors' };
  const pools = argTys.map(t => enumValues(t, 4));
  if (pools.some(p => !p || !p.length)) return { untestable: 'some argument type has no constructor-built values to try' };
  let combos = [[]];
  for (const p of pools) combos = combos.flatMap(cb => p.map(v => [...cb, v]));
  combos.sort((a, b) => a.reduce((s, v) => s + termKey(v).length, 0) - b.reduce((s, v) => s + termKey(v).length, 0));
  combos = combos.slice(0, 30);
  const rows = [];
  for (const args of combos) {
    let mine = null, want = null, err = null;
    DEFEQ_FUEL = 0;
    try { want = evalData(mkApps(Const(d.name), args)) } catch (e) { err = 'library version could not be evaluated' }
    try { mine = evalData(mkApps(term, args)) } catch (e) { err = err || 'your version got stuck (it does not compute to a value)' }
    rows.push({ args, mine, want, err, ok: !err && termKey(mine) === termKey(want) });
  }
  return { rows, passed: rows.filter(r => r.ok).length, total: rows.length };
}
// ---------------- worlds & levels ----------------
function levelList() { return ENV.list.filter(d => d.isLevel) }
function levelPos(d) { const ls = levelList().filter(x => x.world === d.world); return { k: ls.indexOf(d) + 1, n: ls.length } }
function unlocked(flag) {
  const d = curDecl(); const wi = d && d.world ? d.world.index : (ENV.worlds || []).length;
  return (ENV.worlds || []).some(w => w.index <= wi && w.flags.includes(flag)) || !(ENV.worlds || []).length;
}
// blocks a world has not introduced yet stay out of the palette and suggestions
function hiddenByWorld(d) {
  if (!d) return false;
  if ((d.kind === 'rec' || (d.generated && /\.casesOn$/.test(d.name))) && !unlocked('rec')) return true;
  if (d.part && !unlocked('parts')) return true;
  if (d.openOf && !unlocked('open')) return true;
  return false;
}
function defaultDecl() {
  const ls = levelList();
  return (ls.find(d => !S.store.solved[d.name]) || ls.at(-1) || ENV.list.find(isWorkspaceDecl) || ENV.list[0])?.name;
}

// ------------------------------ open / refresh ------------------------------
function openDecl(name, mode) {
  const d = ENV.get(name); if (!d) return;
  S.decl = name; S.scope = 's0'; S.sel = null; if (S.pick) cancelPick(); S.compat = null;
  if (isWorkspaceDecl(d)) {
    if (!S.store.works[name]) S.store.works[name] = { mode: d.value && d.world && d.world.flags.includes('puzzle') ? 'puzzle' : 'build' };
    if (mode) S.store.works[name].mode = mode;
    if (modeOf() === 'reference' && !d.value) S.store.works[name].mode = 'build';
    if (modeOf() === 'puzzle' && !d.value) S.store.works[name].mode = 'build';
  }
  refresh(true);
}
function refresh(fit) {
  const d = curDecl();
  $('indcard').hidden = isWorkspaceDecl(d);
  if (!isWorkspaceDecl(d)) { S.R = null; renderInfoCard(d); renderAll(); return }
  const w = curWork();
  if (!w.scopes[S.scope]) S.scope = 's0';
  if (editable()) {
    const key = S.decl + '|' + modeOf(), js = JSON.stringify(w);
    const hst = S.hist[key] ||= { last: js, stack: [] };
    if (hst.last !== js) { hst.stack.push(hst.last); if (hst.stack.length > 100) hst.stack.shift(); hst.last = js }
  }
  S.R = elabWork(w);
  S.R.equiv = null; S.R.tests = null;
  if (S.R.complete && editable() && isUserDef(d)) {
    S.R.equiv = defEquivalent(d, S.R.term);
    if (S.R.equiv !== true) { try { S.R.tests = runTests(d, S.R.term) } catch (e) { S.R.tests = { untestable: 'tests could not run' } } }
  }
  const testsPass = t => t && t.total > 0 && t.passed === t.total;
  const doneNow = S.R.complete && editable() && (!isUserDef(d) || S.R.equiv === true || testsPass(S.R.tests));
  if (doneNow && !S.store.solved[d.name]) { S.store.solved[d.name] = true; setTimeout(() => celebrate(d), 60); toast(isUserDef(d) ? (S.R.equiv === true ? '✓ Built: same as the library definition.' : `✓ Built: all ${S.R.tests.total} test cases match the library definition.`) : '✓ Proved, and the kernel agrees.', 'good'); renderLevels() }
  const fresh = !S.views[viewKey()];
  renderAll();
  if (fit || fresh) fitView();
  saveStore();
  computeHints();
}
let HINT_JOB = 0;
// In the background, find sockets that exactly one block in this scope fits.
function computeHints() {
  const job = ++HINT_JOB;
  S.hints = new Map(); applyHints();
  if (!S.R || !editable()) return;
  const work = curWork(), sc = curScope(), base = baseErrs(), R = S.R, scope = S.scope;
  const sockets = [];
  sc.nodes.forEach(n => n.inputs.forEach((x, i) => { if (!x) { const Sk = R.nodes.get(scope + '/' + n.id)?.sockets[i]; if (Sk && Sk.dom && Sk.status === 'empty') sockets.push([n.id, i, Sk]) } }));
  const srcs = sc.nodes.filter(n => n.kind !== 'goal');
  let si = 0;
  const step = () => {
    if (job !== HINT_JOB || S.R !== R) return;
    const t0 = performance.now();
    while (si < sockets.length && performance.now() - t0 < 12) {
      const [id, i, Sk] = sockets[si++];
      // a hint = the only block whose shape visibly matches; failing that, the only block that fits at all
      const visible = [], any = [];
      for (const src of srcs) {
        if (src.id === id || dependsOn(sc, src.id, id)) continue;
        const SN = R.nodes.get(scope + '/' + src.id); if (!SN || !SN.term || SN.error) continue;
        if (deepFits(R, scope, Sk, SN.term, SN.type) === 'no') continue; // cheap type filter
        if (!trialPlace(work, scope, id, i, src.id, base).ok) continue;
        any.push(src.id);
        if (fitKind(SN, Sk) === 'visible') visible.push(src.id);
        if (visible.length > 1 && any.length > 1) break;
      }
      const pick = visible.length === 1 ? visible[0] : (!visible.length && any.length === 1 ? any[0] : null);
      if (pick) { S.hints.set(id + ':' + i, pick); applyHints() }
    }
    if (si < sockets.length) setTimeout(step, 0);
  };
  setTimeout(step, 30);
}
function applyHints() {
  for (const e of document.querySelectorAll('#nodes .hint1, #nodes .hint-src')) e.classList.remove('hint1', 'hint-src');
  if (!S.hints || !S.showHints) return;
  for (const [k, src] of S.hints) {
    const [id, slot] = k.split(':');
    document.querySelector(`#nodes [data-socket="${id}"][data-slot="${slot}"]`)?.classList.add('hint1');
    document.querySelector(`#nodes [data-out="${src}"]`)?.classList.add('hint-src');
  }
}
// ---------------- Solved! ----------------
function puzzleDecls() { return levelList() }
function nextUnsolved(after) {
  const ds = puzzleDecls(), i = ds.findIndex(x => x.name === after);
  return [...ds.slice(i + 1), ...ds.slice(0, Math.max(0, i))].find(x => !S.store.solved[x.name]);
}
function celebrate(d) {
  const box = $('solved'); if (!box) return;
  const w = curWork(); let blocks = 0, wires = 0;
  for (const sc of Object.values(w.scopes)) for (const n of sc.nodes) { if (n.kind !== 'goal' && !(n.kind === 'head' && n.head.l !== undefined)) blocks++; wires += n.inputs.filter(Boolean).length }
  const how = isUserDef(d) ? (S.R.equiv === true ? 'same as the library definition, by computation' : `all ${S.R.tests?.total || 0} test cases match the library`) : 'proof checked by the kernel';
  const nxt = nextUnsolved(d.name), ds = puzzleDecls(), done = ds.filter(x => S.store.solved[x.name]).length;
  box.replaceChildren(
    h('div', { class: 'confetti' }, ...Array.from({ length: 70 }, (_, i) => h('i', { style: `left:${Math.random() * 100}%;background:${pal[i % pal.length]};animation-delay:${(Math.random() * .6).toFixed(2)}s;animation-duration:${(1.6 + Math.random() * 1.4).toFixed(2)}s;transform:rotate(${Math.random() * 360}deg);${i % 3 ? '' : 'border-radius:50%;'}` }))),
    h('div', { class: 'card-solved' },
      h('div', { class: 'big' }, 'Solved!'),
      h('div', { class: 'what' }, dispName(d.name)),
      h('div', { class: 'how' }, '✓ ' + how),
      h('div', { class: 'stats' }, `${blocks} block${blocks === 1 ? '' : 's'} · ${wires} wire${wires === 1 ? '' : 's'} · ★ ${done}/${ds.length} solved`),
      h('div', { class: 'row', style: 'justify-content:center;margin-top:14px' },
        h('button', { onclick: () => { box.hidden = true } }, 'Stay here'),
        nxt ? h('button', { class: 'primary', onclick: () => { box.hidden = true; openDecl(nxt.name) } }, 'Next: ' + dispName(nxt.name) + ' →') : h('span', { class: 'ok' }, 'Everything solved! 🎉'))));
  box.hidden = false;
}
function renderProgress() {
  const el_ = $('progress'); if (!el_) return;
  const ds = puzzleDecls(), done = ds.filter(x => S.store.solved[x.name]).length;
  el_.textContent = `★ ${done}/${ds.length} solved`;
}
function richText(t) { return t.split('`').map((p, i) => i % 2 ? h('code', { class: 'ic' }, p) : p) }
function renderLevelBar() {
  const bar = $('levelbar'); if (!bar) return;
  const d = curDecl();
  if (!d || !d.world || !(d.isLevel || d.doc)) { bar.hidden = true; return }
  bar.hidden = false; bar.replaceChildren();
  const pos = d.isLevel ? levelPos(d) : null;
  bar.append(h('div', { class: 'lb-head' }, h('span', { class: 'lb-world' }, d.world.name), pos ? h('span', { class: 'lb-num' }, `Level ${pos.k}/${pos.n}`) : null, h('span', { class: 'lb-title' }, dispName(d.name))));
  if (d.doc && d.doc.intro) bar.append(h('div', { class: 'lb-intro' }, ...richText(d.doc.intro)));
  if (d.doc && d.doc.hint) {
    const hb = h('button', { class: 'lb-hintbtn' }, 'Hint');
    const ht = h('div', { class: 'lb-hint', hidden: '' }, ...richText(d.doc.hint));
    hb.onclick = () => { ht.hidden = !ht.hidden };
    bar.append(hb, ht);
  }
}
function renderAll() { renderProgress(); renderLevelBar(); renderHeader(); renderCrumbs(); renderModes(); renderCanvas(); renderInspector(); renderBottom(); renderPalette(); renderLevelsSel() }

// ------------------------------ header / levels -----------------------------
function renderHeader() {
  const d = curDecl();
  $('declName').textContent = d ? dispName(d.name) + ' : ' + shorten(pp(d.type), 90) : '';
  const st = $('status');
  st.className = 'pill';
  if (!S.R) { st.textContent = d ? ({ ind: 'inductive type', ctor: 'constructor', rec: 'recursor', axiom: 'axiom' }[d.kind] || d.kind) : ''; return }
  const R = S.R;
  const T = R.tests;
  if (R.complete && isUserDef(d) && editable() && R.equiv !== true) {
    if (T && T.total && T.passed === T.total) { st.textContent = `✓ all ${T.total} tests pass`; st.classList.add('good') }
    else if (T && T.total) { st.textContent = `${T.passed}/${T.total} tests pass`; st.classList.add('bad') }
    else { st.textContent = 'differs from the library definition'; st.classList.add('warn') }
  }
  else if (R.complete) { st.textContent = modeOf() === 'reference' ? '✓ reference · kernel-checked' : isUserDef(d) ? '✓ same as the library definition' : '✓ proved · kernel-checked'; st.classList.add('good') }
  else if (R.reachErrors.length || R.nodeErrors.length) { st.textContent = (R.reachErrors.length + R.nodeErrors.length) + ' problem(s)'; st.classList.add('bad') }
  else if (R.openHoles.length) { st.textContent = R.openHoles.length + ' open socket' + (R.openHoles.length > 1 ? 's' : ''); st.classList.add('warn') }
  else if (R.kernel && !R.kernel.ok) { st.textContent = 'kernel rejected'; st.classList.add('bad') }
  else { st.textContent = R.unsolved ? 'cannot infer ' + R.unsolved.join(', ') : 'incomplete'; st.classList.add('warn') }
}
function renderLevels() {
  const box = $('levels'); box.replaceChildren();
  for (const w of ENV.worlds || []) {
    const ls = levelList().filter(d => d.world === w); if (!ls.length) continue;
    const done = ls.filter(d => S.store.solved[d.name]).length;
    const g = h('div', { class: 'group world' }, h('h3', {}, w.name, h('span', {}, `${done}/${ls.length}`)));
    if (w.doc && w.doc.intro) g.append(h('p', { class: 'wdoc' }, ...richText(w.doc.intro)));
    const chips = h('div', { class: 'chips' });
    ls.forEach((d, i) => chips.append(h('button', { class: 'chip level' + (S.store.solved[d.name] ? ' done' : ''), 'data-decl': d.name, title: dispName(d.name) + ' : ' + pp(d.type), onclick: () => openDecl(d.name) }, S.store.solved[d.name] ? '✓' : String(i + 1))));
    g.append(chips);
    box.append(g);
  }
  if (S.loadErrors.length) box.prepend(h('div', { class: 'card' }, h('div', { class: 'err' }, S.loadErrors.length + ' library error(s) — open “Library source” to fix.')));
}
function renderLevelsSel() { for (const e of document.querySelectorAll('.level')) e.classList.toggle('on', e.dataset.decl === S.decl) }

// ------------------------------ crumbs / modes ------------------------------
function scopeLabel(work, sid) {
  const sc = work.scopes[sid]; if (!sc || !sc.parent) return dispName(work.decl);
  const owner = work.scopes[sc.parent].nodes.find(n => n.id === sc.owner);
  return owner ? nodeTitle(owner) : 'scope';
}
function renderCrumbs() {
  const c = $('crumbs'); c.replaceChildren();
  const w = S.R && curWork(); if (!w) return;
  const chain = []; for (let s = S.scope; s; s = w.scopes[s]?.parent) chain.unshift(s);
  if (S.back.length) { const b = S.back.at(-1); c.append(h('button', { class: 'backbtn', onclick: () => { S.back.pop(); openDecl(b.decl, b.mode); if (b.scope && curWork()?.scopes[b.scope]) enterScope(b.scope) } }, '← back to ' + dispName(b.decl))) }
  chain.forEach((sid, i) => { if (i) c.append(h('span', { class: 'sep' }, '›')); c.append(h('button', { onclick: () => enterScope(sid) }, shorten(scopeLabel(w, sid), 30))) });
}
function renderModes() {
  const d = curDecl(), show = isWorkspaceDecl(d);
  $('modes').style.display = show ? '' : 'none';
  for (const b of $('modes').children) { b.classList.toggle('on', show && b.dataset.mode === modeOf()); b.disabled = (b.dataset.mode !== 'build') && !(d && d.value) }
  $('clearWork').style.display = show && editable() ? '' : 'none';
  $('tidy').style.display = show ? '' : 'none'; $('hintsBtn').style.display = show && editable() ? '' : 'none'; $('fit').style.display = show ? '' : 'none';
}
function enterScope(sid) { setTimeout(computeHints, 0); S.scope = sid; S.sel = null; if (S.pick) cancelPick(); S.compat = null; const fresh = !S.views[viewKey()]; renderAll(); if (fresh) fitView() }

// ------------------------------ canvas --------------------------------------
const viewKey = () => S.decl + '|' + modeOf() + '|' + S.scope;
function view() { return S.views[viewKey()] ||= { x: 300, y: 60, k: 1 } }
function applyView() { const v = view(); $('world').setAttribute('transform', `translate(${v.x},${v.y}) scale(${v.k})`) }
function toWorld(e) { const r = $('svg').getBoundingClientRect(), v = view(); return { x: (e.clientX - r.left - v.x) / v.k, y: (e.clientY - r.top - v.y) / v.k } }
function nodeTitle(n) {
  switch (n.kind) {
    case 'head': if (n.head.c !== undefined) return dispName(n.head.c); if (n.head.l !== undefined) { const x = S.R?.locals.get(n.head.l); return x ? local(x.id).name : n.head.l } return n.head.s === 0 ? 'Prop' : n.head.s === 1 ? 'Type' : 'Type ' + (n.head.s - 1);
    case 'lam': return 'fun ' + n.names.join(' ') + ' ↦';
    case 'pi': return 'type (' + n.names.join(' ') + ' : _) → _';
    case 'arrow': return 'type A → B';
    case 'goal': return S.scope === 's0' ? '⊢ result' : '⊢ body';
  }
  return n.kind;
}
function nodeSub(n, NR) {
  if (n.kind === 'head') {
    if (n.head.l !== undefined) return 'variable';
    if (n.head.s !== undefined) return 'sort';
    const d = ENV.get(n.head.c); return d ? ({ thm: 'theorem', def: 'definition', ctor: 'constructor', ind: 'type', rec: 'recursor', axiom: 'axiom' }[d.kind] || d.kind) : '';
  }
  if (n.kind === 'lam' || n.kind === 'pi') { const k = holesIn(n.scope); return k ? `${k} open inside` : '✓ inside' }
  return '';
}
function holesIn(sid) { if (!S.R) return 0; const w = curWork(); const ids = new Set(); const walk = s => { ids.add(s); for (const x of Object.values(w.scopes)) if (x.parent === s) walk(x.id) }; walk(sid); return S.R.openHoles.filter(hh => ids.has(hh.scope)).length + S.R.reachErrors.filter(e => ids.has(e.scope)).length }
function renderCanvas() {
  const gN = $('nodes'), gW = $('wires'); gN.replaceChildren(); gW.replaceChildren(); $('overlay').replaceChildren();
  ANIM = []; S.geom = new Map();
  const w = S.R && curWork(); if (!w) return;
  const sc = w.scopes[S.scope]; if (!sc) return;
  for (const n of sc.nodes) drawNode(gN, n, S.R.nodes.get(S.scope + '/' + n.id));
  renderWires();
  applyCompat();
  applyFits();
  applyHints();
  applyView();
}
function drawNode(gN, n, NR) {
  const H = nodeHeight(n), k = nodeSockets(n);
  // each socket is as wide as the type it shows (types may be long)
  const sockDt = [], sockW = [];
  for (let i = 0; i < k; i++) { const Sk = NR && NR.sockets[i]; const dt = Sk && Sk.domF ? dtree(Sk.domF) : '?'; sockDt.push(dt); sockW.push(Math.max(SOCK_W, gsize(dt)[0] + 40)) }
  const W = Math.max(nodeWidth(n) - k * SOCK_W + sockW.reduce((a, b) => a + b, 0), nodeWidth(n));
  const isLocal = n.kind === 'head' && n.head.l !== undefined;
  const err = NR && (NR.error || NR.overflow);
  const selN = S.sel && S.sel.type === 'node' && S.sel.id === n.id;
  const done = n.kind === 'goal' && NR && NR.sockets[0] && NR.sockets[0].status === 'ok' && !holesIn(S.scope);
  const g = el('g', { class: `node ${n.kind}${isLocal ? ' local' : ''}${err ? ' err' : ''}${selN ? ' sel' : ''}${NR && !NR.reachable ? ' dim' : ''}${done ? ' done' : ''}`, transform: `translate(${n.x},${n.y})`, 'data-node': n.id }, gN);
  el('rect', { x: 0, y: 4, width: W, height: H, rx: 11, fill: '#26344a', opacity: .07 }, g);
  const body = el('rect', { class: 'nbody grab', x: 0, y: 0, width: W, height: H, rx: 11, 'data-grab': n.id }, g);
  el('title', {}, body).textContent = NR ? (NR.error || (NR.term ? pp(NR.term) : '')) : '';
  const geo = { x: n.x, y: n.y, w: W, h: H, sockets: [], out: null };
  let off = (W - sockW.reduce((a, b) => a + b, 0)) / 2;
  for (let i = 0; i < k; i++) {
    const Sk = NR && NR.sockets[i];
    const dt = sockDt[i], sw = sockW[i];
    const [gw, gh] = gsize(dt);
    const cx = off + sw / 2, cy = 27; off += sw;
    const filled = !!n.inputs[i];
    const isSel = S.sel && S.sel.type === 'socket' && S.sel.id === n.id && S.sel.slot === i;
    const auto = !filled && Sk && Sk.status === 'auto';
    const cls = `socket ${filled ? 'filled' : auto ? 'auto' : 'empty'}${Sk && Sk.status === 'error' ? ' err' : ''}${isSel ? ' sel' : ''}`;
    const sg = el('g', { class: cls, transform: `translate(${cx},${cy})`, 'data-socket': n.id, 'data-slot': i }, g);
    el('rect', { class: 'hit', x: -sw / 2 + 6, y: -26, width: sw - 12, height: 52 }, sg);
    const c = col(dt);
    tileEl(sg, dt, 0, 0, gw, gh, { fill: filled ? c + '48' : auto ? c + '1c' : '#f8faff', stroke: filled || auto ? c : '#93a7c0' });
    if (filled) { const srcNR = S.R.nodes.get(S.scope + '/' + n.inputs[i]); if (srcNR) valueBadge(sg, outShape(srcNR).vdt, -gw / 2 - 12, -10) }
    else if (auto && Sk.pinned) valueBadge(sg, dtree(Sk.pinned, 2), -gw / 2 - 12, -10);
    else if (Sk && Sk.hole && meta(Sk.hole)) valueBadge(sg, '?' + (meta(Sk.hole).name || '') + '#' + Sk.hole, -gw / 2 - 12, -10);
    const label = (Sk ? (Sk.name && Sk.name !== '_' && Sk.name !== 'goal' ? Sk.name + (Sk.pinned ? ' := ' : ' : ') : (Sk.pinned ? ':= ' : '')) + (Sk.pinned ? pp(Sk.pinned) : Sk.domF ? pp(Sk.domF) : '?') : '');
    const lt = el('text', { class: 'slabel' + (Sk && Sk.status === 'error' ? ' err' : ''), x: cx, y: cy + 33 }, g); lt.textContent = shorten(label, Math.floor(sw / 7));
    el('title', {}, sg).textContent = label + (Sk && Sk.msg ? '\n\n' + Sk.msg : '') + (filled ? '\n(drag to detach)' : auto ? '\n(filled in automatically: the rest of the graph forces this value)' : '\n(click for suggestions)');
    geo.sockets.push({ x: n.x + cx, y: n.y + cy, w: gw, h: gh });
  }
  // title
  const tt = el('text', { class: 'ntitle', x: W / 2, y: k ? 84 : 26 }, g); tt.textContent = shorten(nodeTitle(n), Math.floor(W / 8.4));
  if (!k) { const st = el('text', { class: 'nsub', x: (n.kind === 'lam' || n.kind === 'pi') ? 12 : W / 2, y: 44, 'text-anchor': (n.kind === 'lam' || n.kind === 'pi') ? 'start' : 'middle' }, g); st.textContent = nodeSub(n, NR) }
  // controls
  const ctls = [];
  if (editable() && n.kind === 'head' && NR && (n.arity > 0 || NR.maxArity > 0 || NR.openEnded)) {
    ctls.push(['−', 'arity-', 'one argument fewer']);
    if (n.arity < NR.maxArity || NR.openEnded) ctls.push(['+', 'arity+', 'apply to one more argument']);
  }
  if (n.kind === 'lam' || n.kind === 'pi') {
    if (editable()) { if (n.kind === 'lam') ctls.push(['τ', 'annot', 'show binder type sockets']); ctls.push(['−', 'bind-', 'one binder fewer'], ['+', 'bind+', 'one more binder']) }
    ctls.push(['↘', 'enter', 'open this scope']);
  }
  ctls.forEach(([sym, act, tip], i) => {
    const cx = W - 16 - (ctls.length - 1 - i) * 22, cy = H - 15;
    const cg = el('g', { class: 'ctl', 'data-ctl': act, 'data-node': n.id, transform: `translate(${cx},${cy})` }, g);
    el('rect', { x: -9, y: -9, width: 18, height: 18, rx: 5 }, cg); el('text', { x: 0, y: 4 }, cg).textContent = sym; el('title', {}, cg).textContent = tip;
  });
  if (n.kind === 'head' && NR && (NR.maxArity > 0 || n.arity > 0)) { const at = el('text', { class: 'ar', x: 10, y: H - 10 }, g); at.textContent = `${n.arity}/${NR.maxArity}${NR.openEnded ? '+' : ''} args` }
  if (err) {
    const bg = el('g', { transform: 'translate(0,0)' }, g);
    el('circle', { cx: 0, cy: 0, r: 9, fill: '#b4524f' }, bg); el('text', { class: 'badge', x: 0, y: 3.5 }, bg).textContent = '!';
    el('title', {}, bg).textContent = NR.error || 'too many arguments';
  }
  // output
  if (n.kind !== 'goal' && NR) {
    const shp = outShape(NR), dt = shp.dt;
    const [ow, oh] = gsize(dt);
    const oy = H + oh / 2 - 8;
    const og = el('g', { class: 'out' + (shp.mold ? ' is-mold' : ''), 'data-out': n.id, transform: `translate(${W / 2},${oy})` }, g);
    el('rect', { x: -ow / 2 - 6, y: -oh / 2 - 4, width: ow + 12, height: oh + 8, fill: 'transparent' }, og);
    const t = tileEl(og, dt, 0, 0, ow, oh);
    valueBadge(og, shp.vdt, -ow / 2 - 17, 8);
    if (S.pick === n.id) { t.setAttribute('stroke-width', 3.2); t.setAttribute('stroke', '#2d5e96') }
    el('title', {}, og).textContent = (shp.value ? shorten(pp(shp.value), 120) + '\n  : ' : '') + shp.label + '\n(badge = the value · shape = its type · drag into a socket)';
    const ol = el('text', { class: 'olabel', x: W / 2, y: oy + oh / 2 + 14 }, g); ol.textContent = shorten(shp.label, 44);
    geo.out = { x: n.x + W / 2, y: n.y + oy, w: ow, h: oh };
    // part handles: drag one to use just that part of the output
    if (!shp.mold && editable()) partsOf(NR).forEach((p, i) => {
      const pdt = dtree(p.ty), px = W / 2 + ow / 2 + 22 + i * 34;
      el('path', { d: `M${W / 2 + ow / 2 + 2} ${oy} L${px - 12} ${oy}`, class: 'partlink' }, g);
      const pg = el('g', { class: 'part', 'data-part': n.id + ':' + p.name, transform: `translate(${px},${oy})` }, g);
      el('rect', { x: -15, y: -15, width: 30, height: 30, rx: 6, class: 'partbg' }, pg);
      tileEl(pg, pdt, 0, 0, 22, 20);
      el('title', {}, pg).textContent = `part ${p.k + 1}: ${pp(p.ty)}\n(drag into a socket to use just this part)`;
    });
    const opn = !shp.mold && editable() ? openableOf(NR) : null;
    if (opn) {
      const px = W / 2 + ow / 2 + 24;
      el('path', { d: `M${W / 2 + ow / 2 + 2} ${oy} L${px - 13} ${oy}`, class: 'partlink' }, g);
      const og2 = el('g', { class: 'part openh', 'data-open': n.id + ':' + opn.name, transform: `translate(${px},${oy})` }, g);
      el('rect', { x: -15, y: -15, width: 30, height: 30, rx: 6, class: 'partbg' }, og2);
      el('path', { d: 'M-9 -2 L-9 9 L9 9 L9 -2 Z M-11 -7 L11 -7 L11 -2 L-11 -2 Z', class: 'boxicon' }, og2);
      const k = opn.ctors.length;
      el('title', {}, og2).textContent = `open this ${dispName(opn.name)}: drag into the socket you are proving.\n` + (k === 0 ? 'No cases: it proves that socket immediately.' : k === 1 ? 'You get its contents (' + fieldNames(opn.ctors[0]).join(', ') + ') inside a new scope.' : `Splits into ${k} cases.`);
    }
  }
  S.geom.set(n.id, geo);
}
function wirePath(o, s) {
  const x1 = o.x, y1 = o.y + o.h / 2 - 1, x2 = s.x, y2 = s.y - s.h / 2 + 1;
  const dy = Math.max(40, Math.abs(y2 - y1) * .5);
  return `M${x1} ${y1} C${x1} ${y1 + dy} ${x2} ${y2 - dy} ${x2} ${y2}`;
}
function focusIds() {
  const ids = new Set();
  if (S.hover) ids.add(S.hover);
  if (S.sel) ids.add(S.sel.id);
  if (S.pick) ids.add(S.pick);
  return ids;
}
function renderWires() {
  const gW = $('wires'), gT = $('wiresTop'); gW.replaceChildren(); gT.replaceChildren();
  const w = curWork(); const sc = w && w.scopes[S.scope]; if (!sc) return;
  const focus = focusIds();
  for (const n of sc.nodes) n.inputs.forEach((src, i) => {
    if (!src) return;
    const a = S.geom.get(src), b = S.geom.get(n.id);
    if (!a || !a.out || !b || !b.sockets[i]) return;
    const SN = S.R.nodes.get(S.scope + '/' + src), Sk = S.R.nodes.get(S.scope + '/' + n.id)?.sockets[i];
    const attrs = { d: wirePath(a.out, b.sockets[i]), class: 'wire' + (Sk && Sk.status === 'error' ? ' err' : ''), stroke: col(dtree(SN?.typeF)) };
    const p = el('path', attrs, gW);
    if (n.kind === 'lam' || n.kind === 'pi') p.setAttribute('stroke-dasharray', '5 4');
    if (focus.has(src) || focus.has(n.id)) {
      // shown above the blocks, so you can see exactly where it starts and ends
      el('path', { ...attrs, class: attrs.class + ' wire-focus' }, gT);
      el('circle', { cx: a.out.x, cy: a.out.y + a.out.h / 2, r: 3.5, fill: attrs.stroke }, gT);
      el('circle', { cx: b.sockets[i].x, cy: b.sockets[i].y - b.sockets[i].h / 2, r: 3.5, fill: attrs.stroke }, gT);
    }
  });
}
function moveNodeGeom(n) {
  const g = document.querySelector(`#nodes [data-node="${n.id}"]`); if (g) g.setAttribute('transform', `translate(${n.x},${n.y})`);
  const geo = S.geom.get(n.id); if (!geo) return;
  const dx = n.x - geo.x, dy = n.y - geo.y;
  geo.x = n.x; geo.y = n.y; geo.sockets.forEach(s => { s.x += dx; s.y += dy }); if (geo.out) { geo.out.x += dx; geo.out.y += dy }
  renderWires();
}
function applyCompat() {
  for (const s of document.querySelectorAll('#nodes .socket')) {
    s.classList.remove('c-yes', 'c-maybe', 'c-no', 'c-cycle', 'c-value', 'c-pending');
    if (!S.compat) continue;
    const v = S.compat.get(s.dataset.socket + ':' + s.dataset.slot);
    if (v) s.classList.add('c-' + v);
  }
}
function fitView() {
  const r = $('svg').getBoundingClientRect(); if (!r.width) return;
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (const g of S.geom.values()) { x0 = Math.min(x0, g.x); y0 = Math.min(y0, g.y - 10); x1 = Math.max(x1, g.x + g.w); y1 = Math.max(y1, g.y + g.h + (g.out ? g.out.h + 24 : 0)) }
  if (!isFinite(x0)) { S.views[viewKey()] = { x: r.width / 2, y: 60, k: 1 }; applyView(); return }
  const k = Math.max(.25, Math.min(1.15, (r.width - 60) / (x1 - x0), (r.height - 50) / (y1 - y0)));
  S.views[viewKey()] = { k, x: r.width / 2 - k * (x0 + x1) / 2, y: Math.max(24, r.height / 2 - k * (y0 + y1) / 2) };
  applyView();
}

// ------------------------------ edits ---------------------------------------
function curScope() { return curWork().scopes[S.scope] }
function findNode(id) { return curScope().nodes.find(n => n.id === id) }
function connect(destId, slot, srcId) {
  if (!editable()) return false;
  const work = curWork(), sc = curScope(), node = findNode(destId);
  if (!node) return false;
  if (srcId === destId) { toast("A block can't feed its own input.", 'bad'); return false }
  if (dependsOn(sc, srcId, destId)) { toast('That wire would make a loop: this block already feeds into the block you are taking the value from.', 'bad'); return false }
  if (node.inputs[slot]) { toast('That socket is already connected. Drag its wire away first.', 'bad'); return false }
  const DR = S.R.nodes.get(S.scope + '/' + destId), SN = S.R.nodes.get(S.scope + '/' + srcId);
  const Sk0 = DR && DR.sockets[slot];
  const res = trialPlace(work, S.scope, destId, slot, srcId, baseErrs());
  if (!res.ok) {
    let msg;
    if (res.why === 'value' && Sk0 && Sk0.pinned) msg = `The type ${pp(Sk0.domF)} fits, but the blocks already wired below need this to be exactly\n  ${pp(Sk0.pinned)}\nand this block is\n  ${pp(SN.term)}`;
    else if (res.why === 'value') { const o = res.other, ON = o && S.R.nodes.get(o.scope + '/' + o.node); msg = `The type fits, but this value would break the wire into ${ON ? nodeTitle(ON.node) : 'another block'}${o && ON?.sockets[o.slot]?.name ? "'s socket " + ON.sockets[o.slot].name : ''}:\n` + (res.msg || '') }
    else msg = res.msg || `expected\n  ${Sk0 && Sk0.domF ? pp(Sk0.domF) : '?'}\nbut this block gives\n  ${SN && SN.typeF ? pp(SN.typeF) : '?'}`;
    const srcNode = findNode(srcId);
    let wantsFn = false; try { wantsFn = Sk0 && Sk0.domF && whnf(instMV(Sk0.dom)).t === 'pi' } catch (e) { }
    if (srcNode && (srcNode.kind === 'arrow' || srcNode.kind === 'pi') && wantsFn) msg = `This block builds the TYPE ${SN && SN.term ? pp(SN.term) : 'A → B'}, not a function of that type.\nTo give a function (a proof of an implication), use a "fun x ↦" block.`;
    S.compat = null; S.pick = null; renderAll();
    toast("Doesn't fit here:\n" + msg, 'bad');
    return false;
  }
  node.inputs[slot] = srcId;
  S.pick = null; S.compat = null;
  S.sel = { type: 'socket', id: destId, slot };
  refresh();
  return true;
}
function undo() {
  if (!editable()) return;
  const key = S.decl + '|' + modeOf(), hst = S.hist[key];
  if (!hst || !hst.stack.length) { toast('Nothing to undo.', ''); return }
  const js = hst.stack.pop(); hst.last = js;
  S.store.works[S.decl][modeOf()] = JSON.parse(js);
  S.sel = null; cancelPick();
  refresh(); toast('Undone.', '');
}
function disconnect(destId, slot) { const n = findNode(destId); if (!n || !editable()) return; n.inputs[slot] = null; refresh() }
function deleteNode(id) {
  if (!editable()) return;
  const n = findNode(id); if (!n || n.kind === 'goal') return;
  removeNodes(curWork(), curScope(), new Set([id]));
  S.sel = null; refresh();
}
function makeNode(item, x, y) {
  const work = curWork();
  const id = newNodeId(work);
  let n;
  switch (item.kind) {
    case 'lam': case 'pi': {
      const names = (item.names && item.names.length ? item.names : ['x']).slice();
      n = { id, kind: item.kind, names, annot: false, inputs: [] };
      n.scope = newScope(work, S.scope, id).id;
      seedBinderScope(work, n);
      break;
    }
    case 'arrow': n = { id, kind: 'arrow', inputs: [] }; break;
    case 'sort': n = { id, kind: 'head', head: { s: item.ref.s }, arity: 0, inputs: [] }; break;
    case 'local': n = { id, kind: 'head', head: { l: item.ref.l }, arity: item.arity ?? 0, inputs: [] }; break;
    default: {
      const d = ENV.get(item.ref.c);
      n = { id, kind: 'head', head: { c: item.ref.c }, arity: item.arity ?? countExplicit(d.type, []), inputs: [] };
    }
  }
  n.inputs = Array(nodeSockets(n)).fill(null);
  n.x = Math.round(x - nodeWidth(n) / 2); n.y = Math.round(y);
  curScope().nodes.push(n);
  return n;
}
function placeAbove(n, destId, slot) {
  const geo = S.geom.get(destId), s = geo?.sockets[slot];
  if (!s) return;
  const W = nodeWidth(n), H = nodeHeight(n);
  let x = s.x - W / 2, y = geo.y - H - 110;
  const others = curScope().nodes.filter(m => m !== n);
  for (let tries = 0; tries < 30; tries++) {
    const hit = others.find(m => x < m.x + nodeWidth(m) + 20 && x + W + 20 > m.x && y < m.y + nodeHeight(m) + 60 && y + H + 60 > m.y);
    if (!hit) break;
    x = tries % 2 ? hit.x - W - 30 : hit.x + nodeWidth(hit) + 30;
    if (tries > 6) y -= 60;
  }
  n.x = Math.round(x); n.y = Math.round(y);
}
// put `item` into socket (destId, slot): pick the arity that fits
function applyInto(item, destId, slot) {
  if (!editable()) return;
  const dest = findNode(destId); if (!dest || dest.inputs[slot]) { toast('That socket is already connected.', 'bad'); return }
  if (item.arity === undefined && (item.kind !== 'lam' && item.kind !== 'pi' && item.kind !== 'arrow')) {
    const sug = suggestFor(S.R, S.scope, destId, slot, 1000);
    const m = sug.find(s => s.ref && JSON.stringify(s.ref) === JSON.stringify(item.ref));
    if (m) item = { ...item, arity: m.arity };
  }
  if (item.kind === 'lam' && !item.names) { const b = suggestFor(S.R, S.scope, destId, slot, 1).find(s => s.kind === 'lam'); if (b) item = { ...item, names: b.names } }
  const n = makeNode(item, 0, 0);
  placeAbove(n, destId, slot);
  const ok = connect(destId, slot, n.id);
  if (!ok) { refresh() }
}
function setArity(id, delta) {
  const n = findNode(id), NR = S.R.nodes.get(S.scope + '/' + id); if (!n) return;
  const max = NR.openEnded ? n.arity + 1 : NR.maxArity;
  n.arity = Math.max(0, Math.min(max, n.arity + delta));
  n.inputs.length = n.arity; for (let i = 0; i < n.arity; i++) if (n.inputs[i] === undefined) n.inputs[i] = null;
  refresh();
}

// ------------------------------ pointer handling ----------------------------
let DRAG = null;
function socketAt(p) {
  let best = null, dist = Infinity;
  for (const [id, g] of S.geom) g.sockets.forEach((s, i) => {
    const dx = Math.abs(p.x - s.x), dy = Math.abs(p.y - s.y);
    if (dx <= Math.max(SOCK_W, s.w + 40) / 2 && dy <= s.h / 2 + 18 && dx + dy < dist) { best = { id, slot: i }; dist = dx + dy }
  });
  return best;
}
function baseErrs() { const a = S.R.errors.slice(); a.nodeErr = new Set([...S.R.nodes.values()].filter(x => x.error || x.overflow).map(x => x.scope + '/' + x.node.id)); return a }
let COMPAT_JOB = 0;
// Light up exactly the sockets where a drop would be accepted. Each socket is
// checked with the same trial the drop itself runs, a few per frame.
function computeCompat(src) {
  const job = ++COMPAT_JOB;
  S.compat = new Map();
  const work = curWork(), sc = curScope(), base = baseErrs();
  const todo = [];
  for (const n of sc.nodes) n.inputs.forEach((x, i) => {
    if (x) return;
    const Sk = S.R.nodes.get(S.scope + '/' + n.id)?.sockets[i];
    if (!Sk || !Sk.dom) return;
    if (n.id === src || dependsOn(sc, src, n.id)) { S.compat.set(n.id + ':' + i, 'cycle'); return }
    S.compat.set(n.id + ':' + i, 'pending'); todo.push([n.id, i]);
  });
  applyCompat();
  const step = () => {
    if (job !== COMPAT_JOB || !S.compat) return;
    const t0 = performance.now();
    while (todo.length && performance.now() - t0 < 14) {
      const [id, i] = todo.shift();
      S.compat.set(id + ':' + i, trialPlace(work, S.scope, id, i, src, base).ok ? 'yes' : 'no');
    }
    applyCompat();
    if (todo.length) setTimeout(step, 0);
  };
  setTimeout(step, 0);
}
function computeCompatNode(makeNode_, srcId) {
  const job = ++COMPAT_JOB;
  S.compat = new Map();
  const work = curWork(), sc = curScope(), base = baseErrs(), todo = [];
  for (const n of sc.nodes) n.inputs.forEach((x, i) => {
    if (x) return;
    const Sk = S.R.nodes.get(S.scope + '/' + n.id)?.sockets[i];
    if (!Sk || !Sk.dom) return;
    if (n.id === srcId || dependsOn(sc, srcId, n.id)) { S.compat.set(n.id + ':' + i, 'cycle'); return }
    S.compat.set(n.id + ':' + i, 'pending'); todo.push([n.id, i]);
  });
  applyCompat();
  const step = () => {
    if (job !== COMPAT_JOB || !S.compat) return;
    const t0 = performance.now();
    while (todo.length && performance.now() - t0 < 14) { const [id, i] = todo.shift(); S.compat.set(id + ':' + i, trialPlace(work, S.scope, id, i, makeNode_(), base).ok ? 'yes' : 'no') }
    applyCompat();
    if (todo.length) setTimeout(step, 0);
  };
  setTimeout(step, 0);
}
// Open a sealed proposition into socket (destId, slot): T.open src (fun fields => □) …
function openInto(destId, slot, srcId, ind) {
  const sc = curScope(), made = [];
  const O = makeNode({ kind: 'const', ref: { c: ind.open }, arity: 1 + ind.ctors.length }, 0, 0); made.push(O.id);
  O.inputs[0] = srcId;
  const taken = new Set((S.R.scopes.get(S.scope)?.ctx || []).map(id => local(id)?.name));
  const fresh = nm => { let n = nm, k = 2; while (taken.has(n)) n = nm + k++; taken.add(n); return n };
  const lams = ind.ctors.map((c, i) => {
    const names = fieldNames(c).map(fresh);
    if (!names.length) return null;
    const L = makeNode({ kind: 'lam', names }, 0, 0); made.push(L.id);
    O.inputs[1 + i] = L.id;
    return L;
  });
  if (!connect(destId, slot, O.id)) { removeNodes(curWork(), sc, new Set(made)); refresh(); return }
  placeAbove(O, destId, slot); renderAll();
  lams.forEach((L, i) => { if (L) placeAbove(L, O.id, 1 + i) });
  renderAll(); saveStore();
  const live = lams.filter(Boolean);
  if (!ind.ctors.length) toast(`Done: ${dispName(ind.name)} has no cases, so it proves this socket by itself.`, 'good');
  else if (live.length === 1 && ind.ctors.length === 1) { enterScope(live[0].scope); toast(`Opened. You now have ${live[0].names.join(', ')}. Prove the same goal here.`, 'good') }
  else toast(`Split into ${ind.ctors.length} cases. Open each fun block and prove the goal in each.`, 'good');
}
function startWire(src, e, detached) {
  DRAG = { type: 'wire', src, moved: !!detached, detached, sx: e.clientX, sy: e.clientY, pid: e.pointerId };
  computeCompat(src);
}
function onPointerDown(e) {
  if (e.button !== 0) return;
  const t = e.target;
  if (t.closest('[data-ctl]')) return;
  const out = t.closest('[data-out]'), sock = t.closest('[data-socket]'), grab = t.closest('[data-grab]'), part = t.closest('[data-part]');
  const p = toWorld(e);
  const opnH = t.closest('[data-open]');
  if (opnH && editable()) {
    const cut = opnH.dataset.open.indexOf(':'), srcId = opnH.dataset.open.slice(0, cut), ind = ENV.get(opnH.dataset.open.slice(cut + 1));
    DRAG = { type: 'wire', src: srcId, open: ind, moved: false, sx: e.clientX, sy: e.clientY, pid: e.pointerId };
    computeCompatNode(() => ({ id: 'trialOpen', kind: 'head', head: { c: ind.open }, arity: 1 + ind.ctors.length, inputs: [srcId, ...ind.ctors.map(() => null)], x: 0, y: 0 }), srcId);
    $('svg').setPointerCapture(e.pointerId); e.preventDefault(); return;
  }
  if (part && editable()) {
    const cut = part.dataset.part.indexOf(':'), srcId = part.dataset.part.slice(0, cut), pname = part.dataset.part.slice(cut + 1);
    const src = findNode(srcId); if (!src) return;
    const pn = makeNode({ kind: 'const', ref: { c: pname }, arity: 1 }, src.x + nodeWidth(src) / 2 + 60, src.y + nodeHeight(src) + 120);
    pn.inputs[0] = srcId;
    refresh();
    startWire(pn.id, e, false); DRAG.auto = pn.id;
    $('svg').setPointerCapture(e.pointerId); e.preventDefault(); return;
  }
  if (out && editable()) startWire(out.dataset.out, e, false);
  else if (sock) DRAG = { type: 'socket', id: sock.dataset.socket, slot: +sock.dataset.slot, sx: e.clientX, sy: e.clientY, moved: false };
  else if (grab) { const n = findNode(grab.dataset.grab); DRAG = { type: 'move', n, ox: n.x - p.x, oy: n.y - p.y, sx: e.clientX, sy: e.clientY, moved: false } }
  else { const v = view(); DRAG = { type: 'pan', sx: e.clientX, sy: e.clientY, vx: v.x, vy: v.y, moved: false }; $('stage').classList.add('panning') }
  $('svg').setPointerCapture(e.pointerId);
  e.preventDefault();
}
function onPointerMove(e) {
  if (!DRAG) return;
  const far = Math.hypot(e.clientX - DRAG.sx, e.clientY - DRAG.sy) > 4;
  if (far) DRAG.moved = true;
  const p = toWorld(e);
  switch (DRAG.type) {
    case 'move': if (DRAG.moved) { DRAG.n.x = Math.round(p.x + DRAG.ox); DRAG.n.y = Math.round(p.y + DRAG.oy); moveNodeGeom(DRAG.n) } break;
    case 'pan': { const v = view(); v.x = DRAG.vx + e.clientX - DRAG.sx; v.y = DRAG.vy + e.clientY - DRAG.sy; applyView(); break }
    case 'socket': {
      const n = findNode(DRAG.id);
      if (DRAG.moved && editable() && n && n.inputs[DRAG.slot]) {
        const src = n.inputs[DRAG.slot]; n.inputs[DRAG.slot] = null;
        S.R = elabWork(curWork()); renderCanvas();
        startWire(src, e, true);
      }
      break;
    }
    case 'wire': {
      if (!DRAG.moved) break;
      const o = S.geom.get(DRAG.src)?.out; if (!o) break;
      if (!DRAG.path) DRAG.path = el('path', { class: 'dragwire' }, $('overlay'));
      DRAG.path.setAttribute('d', wirePath(o, { x: p.x, y: p.y, h: 0 }));
      const tgt = socketAt(p);
      for (const s of document.querySelectorAll('#nodes .socket.hover')) s.classList.remove('hover');
      if (tgt) document.querySelector(`#nodes [data-socket="${tgt.id}"][data-slot="${tgt.slot}"]`)?.classList.add('hover');
      break;
    }
  }
}
function onPointerUp(e) {
  if (!DRAG) return;
  const D = DRAG; DRAG = null;
  $('stage').classList.remove('panning');
  const p = toWorld(e);
  switch (D.type) {
    case 'move': if (!D.moved) { cancelPick(); select({ type: 'node', id: D.n.id }) } else saveStore(); break;
    case 'pan': if (!D.moved) { cancelPick(); select(null) } break;
    case 'socket': {
      if (D.moved) break;
      if (S.pick) { const src = S.pick; cancelPick(); connect(D.id, D.slot, src) }
      else select({ type: 'socket', id: D.id, slot: D.slot });
      break;
    }
    case 'wire': {
      D.path?.remove();
      if (!D.moved && D.open) { renderAll(); toast('Drag the box into the socket you want to prove.', ''); break }
      if (!D.moved && D.auto) { S.sel = { type: 'node', id: D.auto }; cancelPick(); renderAll(); toast('Part taken out as its own block.', ''); break }
      if (!D.moved) {
        if (S.sel && S.sel.type === 'socket' && S.fits && S.fits.dest === S.sel.id && S.fits.slot === S.sel.slot && ['visible', 'unfold', 'wild'].includes(S.fits.map.get(D.src))) { connect(S.sel.id, S.sel.slot, D.src); break }
        if (S.pick === D.src) { cancelPick(); renderCanvas(); break } // second click on the same output disarms
        S.pick = D.src; select({ type: 'node', id: D.src }); computeCompat(D.src); showPickHint(); break;
      }
      const tgt = socketAt(p);
      S.compat = null;
      if (D.open) { if (tgt && !findNode(tgt.id).inputs[tgt.slot]) openInto(tgt.id, tgt.slot, D.src, D.open); else renderAll(); break }
      if (D.auto) { // a part was dragged: keep its projection block only if it got connected
        const ok = tgt && !findNode(tgt.id).inputs[tgt.slot] && connect(tgt.id, tgt.slot, D.src);
        if (!ok) { removeNodes(curWork(), curScope(), new Set([D.auto])); refresh() }
        else { const an = findNode(D.auto); if (an) { placeAbove(an, tgt.id, tgt.slot); renderAll(); saveStore() } }
        break;
      }
      if (tgt && !findNode(tgt.id).inputs[tgt.slot]) { if (!connect(tgt.id, tgt.slot, D.src) && D.detached) refresh() }
      else if (tgt) { if (D.detached) refresh(); else renderAll(); toast('That socket is already connected. Drag its wire away first.', 'bad') }
      else if (D.detached) { refresh(); toast('Wire removed.', '') }
      else renderAll();
    }
  }
}
function onDblClick(e) {
  const grab = e.target.closest('[data-grab]'); if (!grab) return;
  const n = findNode(grab.dataset.grab);
  if (n && (n.kind === 'lam' || n.kind === 'pi')) enterScope(n.scope);
}
function onCtl(e) {
  const c = e.target.closest('[data-ctl]'); if (!c) return;
  e.stopPropagation();
  const n = findNode(c.dataset.node); if (!n) return;
  switch (c.dataset.ctl) {
    case 'arity+': setArity(n.id, 1); break;
    case 'arity-': setArity(n.id, -1); break;
    case 'bind+': setBinderCount(curWork(), n, n.names.length + 1); refresh(); break;
    case 'bind-': setBinderCount(curWork(), n, n.names.length - 1); refresh(); break;
    case 'annot': n.annot = !n.annot; n.inputs = Array(nodeSockets(n)).fill(null); refresh(); break;
    case 'enter': enterScope(n.scope); break;
  }
}
function onWheel(e) {
  e.preventDefault();
  const v = view();
  if (e.ctrlKey || e.metaKey) {
    const r = $('svg').getBoundingClientRect(), mx = e.clientX - r.left, my = e.clientY - r.top;
    const k2 = Math.max(.2, Math.min(2.2, v.k * Math.exp(-e.deltaY * .0025)));
    v.x = mx - (mx - v.x) * k2 / v.k; v.y = my - (my - v.y) * k2 / v.k; v.k = k2;
  } else { v.x -= e.deltaX; v.y -= e.deltaY }
  applyView();
}
const HINT_DEFAULT = 'Drag blocks from the left · drag an output into a socket · double-click fun blocks to open them · scroll to pan, ⌘/Ctrl-scroll to zoom';
function showPickHint() {
  const n = findNode(S.pick); const hint = $('hint');
  hint.textContent = `Connecting from ${n ? nodeTitle(n) : 'block'}: click a lit socket · click the output again, empty space, or Esc to cancel`;
  hint.classList.add('armed');
}
function cancelPick() { S.pick = null; S.compat = null; COMPAT_JOB++; const hint = $('hint'); hint.textContent = HINT_DEFAULT; hint.classList.remove('armed'); applyCompat() }
function select(sel) {
  S.sel = sel; renderCanvas(); renderInspector();
  if (sel && sel.type === 'socket' && editable()) { const n = findNode(sel.id); if (n && !n.inputs[sel.slot]) computeFits(sel.id, sel.slot) }
}
// How does an output fit a socket, as seen by eye?
//  'visible' : same outer shape (or the socket's shape is still unknown)
//  'unfold'  : fits only after unfolding a definition (e.g. Le … into Exists …)
//  'wild'    : the output's own type is still unknown (wavy) and would fit anything
function fitKind(SN, Sk) {
  const out = SN && SN.typeF ? dtree(SN.typeF) : '?', want = Sk && Sk.domF ? dtree(Sk.domF) : '?';
  if (isMetaS(headS(out))) return 'wild';
  if (isMetaS(headS(want)) || headS(out) === headS(want)) return 'visible';
  return 'unfold';
}
let FITS_JOB = 0;
// which blocks' outputs could go into the selected socket? (exact checks, a few per frame)
function computeFits(destId, slot) {
  const job = ++FITS_JOB;
  S.fits = { dest: destId, slot, map: new Map() };
  const work = curWork(), sc = curScope(), base = baseErrs();
  const todo = sc.nodes.filter(n => n.kind !== 'goal' && n.id !== destId && !dependsOn(sc, n.id, destId)).map(n => n.id);
  for (const id of todo) S.fits.map.set(id, 'pending');
  sc.nodes.forEach(n => { if (!S.fits.map.has(n.id)) S.fits.map.set(n.id, 'no') });
  applyFits();
  const step = () => {
    if (job !== FITS_JOB || !S.fits) return;
    const t0 = performance.now();
    const Sk = S.R.nodes.get(S.scope + '/' + destId)?.sockets[slot];
    while (todo.length && performance.now() - t0 < 14) {
      const id = todo.shift();
      const ok = trialPlace(work, S.scope, destId, slot, id, base).ok;
      S.fits.map.set(id, ok ? fitKind(S.R.nodes.get(S.scope + '/' + id), Sk) : 'no');
    }
    applyFits();
    if (todo.length) setTimeout(step, 0);
  };
  setTimeout(step, 0);
}
function applyFits() {
  const active = S.fits && S.sel && S.sel.type === 'socket' && S.sel.id === S.fits.dest && S.sel.slot === S.fits.slot;
  for (const g of document.querySelectorAll('#nodes [data-node]')) {
    g.classList.remove('f-yes', 'f-no', 'f-weak');
    if (!active) continue;
    const v = S.fits.map.get(g.dataset.node);
    if (v === 'visible') g.classList.add('f-yes'); else if (v === 'unfold' || v === 'wild') g.classList.add('f-weak'); else if (v === 'no') g.classList.add('f-no');
  }
}

// palette dragging
let PDRAG = null;
function startPaletteDrag(item, e) {
  PDRAG = { item, sx: e.clientX, sy: e.clientY, ghost: null };
  e.preventDefault();
}
window.addEventListener('pointermove', e => {
  if (DRAG) return;
  if (!PDRAG) return;
  if (!PDRAG.ghost && Math.hypot(e.clientX - PDRAG.sx, e.clientY - PDRAG.sy) > 5) { PDRAG.ghost = h('div', { class: 'ghost' }, PDRAG.item.label); document.body.append(PDRAG.ghost) }
  if (PDRAG.ghost) {
    PDRAG.ghost.style.left = e.clientX + 10 + 'px'; PDRAG.ghost.style.top = e.clientY + 8 + 'px';
    for (const s of document.querySelectorAll('#nodes .socket.hover')) s.classList.remove('hover');
    const r = $('svg').getBoundingClientRect();
    if (e.clientX > r.left && e.clientX < r.right && e.clientY > r.top && e.clientY < r.bottom) { const tgt = socketAt(toWorld(e)); if (tgt) document.querySelector(`#nodes [data-socket="${tgt.id}"][data-slot="${tgt.slot}"]`)?.classList.add('hover') }
  }
});
window.addEventListener('pointerup', e => {
  if (!PDRAG) return;
  const P = PDRAG; PDRAG = null;
  if (P.ghost) {
    P.ghost.remove();
    if (!editable() || !S.R) return;
    const r = $('svg').getBoundingClientRect();
    if (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom) return;
    const p = toWorld(e), tgt = socketAt(p);
    if (tgt && !findNode(tgt.id).inputs[tgt.slot]) applyInto({ ...P.item }, tgt.id, tgt.slot);
    else { makeNode({ ...P.item }, p.x, p.y - 30); refresh(); if (tgt) toast('That socket is already connected, so the block was just placed on the canvas.', '') }
  } else paletteClick(P.item);
});
function paletteClick(item) {
  if (!editable() || !S.R) return;
  if (S.sel && S.sel.type === 'socket' && !findNode(S.sel.id)?.inputs[S.sel.slot]) { applyInto({ ...item }, S.sel.id, S.sel.slot); return }
  const r = $('svg').getBoundingClientRect(), v = view();
  makeNode({ ...item }, (r.width / 2 - v.x) / v.k + (Math.random() - .5) * 60, (r.height / 3 - v.y) / v.k);
  refresh();
}

// ------------------------------ palette -------------------------------------
function paletteSummary(d) {
  try {
    if (d.kind === 'def' && d.value && !d.generated) {
      const { res } = telescope(d);
      if (sortOf(res) === null) { const ex = definitionExamples(d, 2); if (ex && ex.length) return '\n\ne.g. ' + ex.map(e => `${dispName(d.name)}${e.args.length ? ' ' + e.args.map(argText).join(' ') : ''} = ${ppValue(e.v)}`).join(',  ') }
      else { const u = unfoldingOf(d); if (u) return '\n\nmeans: ' + pp(u.rhs) }
    }
    if (d.kind === 'ctor') return `\n\nbuilds a ${dispName(d.ind)}`;
  } catch (e) { }
  return '';
}
function renderPalette() {
  const box = $('palette'); box.replaceChildren();
  const d = curDecl();
  if (!S.R || !d) { box.append(h('p', { class: 'card' }, 'Open a theorem or definition to build with blocks.')); return }
  const q = S.search.toLowerCase();
  const match = s => !q || s.toLowerCase().includes(q);
  const item = (it, label, typ, dt, cls = '', mold = false, self = null) => h('div', { class: 'item ' + cls, title: typ, onpointerdown: e => startPaletteDrag({ ...it, label }, e) }, self ? miniBadge(self) : null, miniGlyph(dt, 22, mold), h('div', { class: 'tx' }, h('span', { class: 'nm' }, label), typ ? h('span', { class: 'ty' }, typ) : null));
  // context
  const scR = S.R.scopes.get(S.scope);
  if (scR) {
    const g = h('div', { class: 'group' }, h('h3', {}, 'In scope'));
    for (const id of scR.ctx) { const L = local(id), key = S.R.localKey.get(id); if (!key || !match(L.name)) continue; const ty = betaAll(instMV(L.type)); g.append(item({ kind: 'local', ref: { l: key } }, L.name, pp(ty), dtree(ty, 2), 'local', false, L.name)) }
    if (g.children.length > 1) box.append(g);
  }
  const bg = h('div', { class: 'group' }, h('h3', {}, 'Builders'));
  const showTypes = unlocked('types');
  [[{ kind: 'lam' }, 'function  fun x ↦ …', 'a function = a proof of A → B (opens a scope)', ['λ', '?', '?']], [{ kind: 'pi' }, 'type  (x : A) → B', 'builds a type (whose type is Prop/Type)', ['Π', '?', '?']], [{ kind: 'arrow' }, 'type  A → B', 'builds a type (whose type is Prop/Type)', ['Π', '?', '?']], [{ kind: 'sort', ref: { s: 0 } }, 'Prop', 'the type of propositions', 'Prop'], [{ kind: 'sort', ref: { s: 1 } }, 'Type', 'the type of data types', 'Type']]
    .forEach(([it, l, ty, dt]) => { if (match(l) && (it.kind === 'lam' || showTypes)) bg.append(item(it, l, ty, it.kind === 'sort' ? 'Type' : dt)) });
  if (bg.children.length > 1) box.append(bg);
  const groups = [['Types', x => x.kind === 'ind'], ['Constructors', x => x.kind === 'ctor'], ['Definitions', x => x.kind === 'def' && !x.generated], ['Theorems', x => x.kind === 'thm' || x.kind === 'axiom'], ['Eliminators', x => x.kind === 'rec' || x.generated]];
  for (const [title, f] of groups) {
    const g = h('div', { class: 'group' }, h('h3', {}, title));
    const ds = ENV.list.filter(x => f(x) && declAllowed(x, d) && !hiddenByWorld(x) && match(dispName(x.name)));
    if (title === 'Theorems') ds.reverse();
    for (const x of ds) g.append(item({ kind: 'const', ref: { c: x.name } }, dispName(x.name), pp(x.type) + paletteSummary(x), dtree(x.type, 2), '', false, dispName(x.name)));
    if (ds.length) box.append(g);
  }
}

// ------------------------------ inspector -----------------------------------
function renderInspector() {
  const box = $('inspector'); box.replaceChildren();
  const d = curDecl(); if (!d || !S.R) return;
  const R = S.R, scR = R.scopes.get(S.scope), w = curWork();
  // goal + context
  if (scR) {
    const goal = betaAll(instMV(scR.goal));
    const c = h('div', { class: 'card' }, h('h2', {}, S.scope === 's0' ? 'Goal' : 'Goal of this scope', h('span', { class: 'sub' }, shorten(scopeLabel(w, S.scope), 34))));
    c.append(h('div', { class: 'typebox' }, bigGlyph(dtree(goal), 290, 96)));
    const ctx = h('div', { class: 'ctx' });
    for (const id of scR.ctx) { const L = local(id), key = R.localKey.get(id); ctx.append(h('div', { title: 'click to add a block', onclick: () => key && paletteClick({ kind: 'local', ref: { l: key }, label: L.name }) }, h('span', { class: 'n' }, L.name), ' : ', pp(betaAll(instMV(L.type))))) }
    c.append(ctx, h('div', { class: 'goalline' }, h('b', {}, '⊢ '), pp(goal)));
    box.append(c);
  }
  // selection
  if (S.sel) {
    const NR = R.nodes.get(S.scope + '/' + S.sel.id);
    if (NR && S.sel.type === 'socket') box.append(socketCard(NR, S.sel.slot));
    else if (NR) box.append(nodeCard(NR));
  } else box.append(h('div', { class: 'card' }, h('p', {}, editable() ? 'Click an empty socket to see what fits it. Drag outputs (the shapes under blocks) into sockets.' : 'Reference view is read-only. Double-click fun blocks to look inside.')));
  // status
  const st = h('div', { class: 'card' }, h('h2', {}, 'Status'));
  if (R.complete && isUserDef(d) && editable()) {
    if (R.equiv === true) st.append(h('p', { class: 'ok' }, '✓ Same as the library definition: equal by computation (kernel-checked).'));
    else if (R.tests && R.tests.untestable) st.append(h('p', {}, `Not the same as the library definition by computation, and it cannot be tested: ${R.tests.untestable}. Only an exact match counts here.`));
    else if (R.tests) {
      const T = R.tests;
      st.append(h('p', { class: T.passed === T.total ? 'ok' : '' }, T.passed === T.total ? `✓ All ${T.total} test cases match the library definition.` : `${T.passed} of ${T.total} test cases match the library definition.`));
      const tbl = h('div', { class: 'tests' });
      const rows = [...T.rows.filter(r => !r.ok), ...T.rows.filter(r => r.ok)].slice(0, 12);
      for (const r of rows) tbl.append(h('div', { class: 'trow ' + (r.ok ? 'pass' : 'fail') }, h('span', { class: 'tmark' }, r.ok ? '✓' : '✗'), h('span', { class: 'targs' }, dispName(d.name) + ' ' + r.args.map(a => { const v = ppValue(a); return v.includes(' ') ? '(' + v + ')' : v }).join(' ')), h('span', { class: 'tval' }, r.err ? r.err : r.truth ? (r.ok ? (r.mine === 'T' ? 'true' : 'false') : `yours: ${r.mine === 'T' ? 'true' : 'false'}, expected ${r.want === 'T' ? 'true' : 'false'}`) : r.ok ? '= ' + ppValue(r.mine) : `gives ${ppValue(r.mine)}, expected ${ppValue(r.want)}`)));
      st.append(tbl);
    }
  } else if (R.complete) st.append(h('p', { class: 'ok' }, '✓ Complete. The kernel re-checked the whole term.'));
  for (const e of R.reachErrors) st.append(h('div', { class: 'err', style: 'cursor:pointer', onclick: () => jump(e.scope, e.node, e.slot) }, e.msg));
  for (const NR of R.nodeErrors) st.append(h('div', { class: 'err', style: 'cursor:pointer', onclick: () => jump(NR.scope, NR.node.id) }, nodeTitle(NR.node) + ': ' + (NR.error || 'too many arguments')));
  if (R.kernel && !R.kernel.ok) st.append(h('div', { class: 'err' }, 'Kernel: ' + R.kernel.msg));
  if (R.unsolved) st.append(h('div', { class: 'err' }, 'Cannot infer ' + R.unsolved.join(', ') + '. Annotate a binder type (τ on fun blocks) or wire more.'));
  if (R.openHoles.length) {
    st.append(h('p', {}, R.openHoles.length + ' open socket(s):'));
    const hl = h('div', { class: 'holes' });
    for (const hh of R.openHoles.slice(0, 40)) {
      const NR = R.nodes.get(hh.scope + '/' + hh.node), Sk = NR.sockets[hh.slot];
      hl.append(h('button', { onclick: () => jump(hh.scope, hh.node, hh.slot) }, (hh.scope !== S.scope ? shorten(scopeLabel(w, hh.scope), 18) + ' › ' : '') + nodeTitle(NR.node) + ' · ' + shorten(pp(Sk.domF), 70)));
    }
    st.append(hl);
  }
  if (!R.complete && !R.openHoles.length && !R.reachErrors.length && !R.nodeErrors.length && !R.unsolved && !(R.kernel && !R.kernel.ok)) st.append(h('p', {}, 'Connect the goal.'));
  box.append(st);
}
function jump(scope, node, slot) {
  S.scope = scope; S.sel = slot === undefined ? { type: 'node', id: node } : { type: 'socket', id: node, slot };
  const fresh = !S.views[viewKey()]; renderAll(); if (fresh) fitView();
  const g = S.geom.get(node); if (!g) return;
  const r = $('svg').getBoundingClientRect(), v = view();
  v.x = r.width / 2 - v.k * (g.x + g.w / 2); v.y = r.height / 2 - v.k * (g.y + g.h / 2); applyView();
}
// Suggestions are pre-filtered cheaply, then each one is confirmed with the same
// trial a drop runs, so everything listed really can be inserted.
let SUGG_CACHE = { key: null, list: null };
function verifiedSuggestions(destId, slot) {
  const key = JSON.stringify(curWork()) + '|' + S.scope + '|' + destId + '|' + slot;
  if (SUGG_CACHE.key === key) return SUGG_CACHE.list;
  const work = curWork(), base = baseErrs(), out = [];
  const t0 = performance.now();
  for (const s of suggestFor(S.R, S.scope, destId, slot, 60)) {
    if (s.ref && s.ref.c && hiddenByWorld(ENV.get(s.ref.c))) continue;
    if (s.builder && s.kind !== 'sort' && s.kind !== 'lam' && !unlocked('types')) continue;
    if (s.builder && s.kind !== 'sort') { out.push(s); continue }
    if (performance.now() - t0 > 900) break;
    const n = { id: 'trial', kind: 'head', head: s.ref, arity: s.arity || 0, inputs: Array(s.arity || 0).fill(null), x: 0, y: 0 };
    if (trialPlace(work, S.scope, destId, slot, n, base).ok) out.push(s);
    if (out.length >= 36) break;
  }
  SUGG_CACHE = { key, list: out };
  return out;
}
function socketCard(NR, slot) {
  const Sk = NR.sockets[slot];
  const c = h('div', { class: 'card' }, h('h2', {}, 'Socket', h('span', { class: 'sub' }, nodeTitle(NR.node) + ' · ' + (Sk?.name || 'input ' + (slot + 1)))));
  if (!Sk) return c;
  if (Sk.domF) c.append(h('div', { class: 'typebox' }, bigGlyph(dtree(Sk.domF), 290, 90)), h('div', { class: 'goalline' }, h('b', {}, 'expects '), pp(Sk.domF)));
  if (Sk.status === 'auto') c.append(h('p', {}, 'Filled in automatically: the blocks already wired below force this value, so there is nothing to choose.'), h('div', { class: 'goalline' }, h('b', {}, ':= '), pp(Sk.pinned)));
  if (Sk.status === 'error') c.append(h('div', { class: 'err' }, Sk.msg || 'mismatch'));
  if (NR.node.inputs[slot]) {
    const src = findNode(NR.node.inputs[slot]);
    if (src) c.append(h('p', {}, 'Connected from: ', h('b', {}, nodeTitle(src))));
    if (editable()) c.append(h('div', { class: 'row' }, h('button', { onclick: () => disconnect(NR.node.id, slot) }, 'Disconnect')));
    return c;
  }
  if (!editable()) return c;
  c.append(h('p', {}, 'Things that fit (click to insert):'));
  const list = h('div', { class: 'sugg' });
  const sug = verifiedSuggestions(NR.node.id, slot);
  for (const s of sug) {
    const label = s.builder ? s.label : s.label + (s.arity ? ' ' + Array(s.arity).fill('_').join(' ') : '');
    list.append(h('button', { class: (s.exact ? '' : 'maybe ') + (s.builder ? 'builder' : ''), title: s.result ? 'gives ' + s.result : '', onclick: () => applyInto({ kind: s.kind === 'local' ? 'local' : s.kind === 'sort' ? 'sort' : s.builder ? s.kind : 'const', ref: s.ref, names: s.names, arity: s.arity, label: s.label }, NR.node.id, slot) },
      shorten(label, 34), h('span', { class: 'a' }, s.builder ? 'builder' : s.local ? 'local' : s.exact ? (s.generic ? 'eliminator' : '') : 'maybe')));
  }
  if (!sug.length) list.append(h('p', {}, 'Nothing in scope fits directly.'));
  c.append(list);
  return c;
}
// What a constant IS, for someone who has never seen Lean: examples for
// calculations, the unfolding for statements, plain words for generated blocks.
function telescope(d) {
  const xs = []; let ty = d.type;
  while (true) { let w; try { w = ty.t === 'pi' ? ty : null } catch (e) { w = null } if (!w) break; const x = newFVar(w.name && w.name !== '_' ? w.name : 'x' + xs.length, w.dom, null, w.bi); xs.push(x); ty = instantiate(w.body, x) }
  return { xs, res: ty };
}
function definitionExamples(d, max = 5) {
  const { xs, res } = telescope(d);
  if (xs.some(x => local(x.id).bi === 'implicit')) return null;
  if (enumValues(res, 1) === null) return null;
  const pools = xs.map(x => enumValues(local(x.id).type, 3));
  if (pools.some(p => !p || !p.length)) return null;
  let combos = [[]];
  for (const p of pools) combos = combos.flatMap(cb => p.map(v => [...cb, v]));
  combos.sort((a, b) => a.reduce((s, v) => s + termKey(v).length, 0) - b.reduce((s, v) => s + termKey(v).length, 0));
  const out = [];
  for (const args of combos) {
    if (out.length >= max) break;
    try { const v = evalData(mkApps(Const(d.name), args)); out.push({ args, v }) } catch (e) { }
  }
  return out;
}
function unfoldingOf(d) {
  const { xs } = telescope(d);
  try { return { lhs: mkApps(Const(d.name), xs), rhs: betaAll(headBeta(mkApps(d.value, xs))) } } catch (e) { return null }
}
function statementExamples(d, max = 4) {
  const { xs } = telescope(d);
  if (!xs.length || xs.some(x => local(x.id).bi === 'implicit')) return [];
  const pools = xs.map(x => enumValues(local(x.id).type, 3));
  if (pools.some(p => !p || !p.length)) return [];
  let combos = [[]];
  for (const p of pools) combos = combos.flatMap(cb => p.map(v => [...cb, v]));
  const T = [], F = [];
  for (const args of combos.slice(0, 40)) { const t = truthOf(mkApps(Const(d.name), args)); if (t === 'T' && T.length < max) T.push({ args, t }); if (t === 'F' && F.length < max) F.push({ args, t }); if (T.length >= 2 && F.length >= 2) break }
  return [...T.slice(0, 2), ...F.slice(0, 2)];
}
function argText(a) { const v = ppValue(a); return v.includes(' ') ? '(' + v + ')' : v }
function definitionSection(d) {
  const box = h('div', { class: 'defsec' });
  const say = t => box.append(h('p', {}, t));
  const line = (b, rest) => box.append(h('div', { class: 'goalline' }, h('b', {}, b), rest));
  const ind = d.kind === 'ind' ? d : (d.kind === 'ctor' || d.kind === 'rec') ? ENV.get(d.ind) : null;
  if (d.kind === 'ind' || d.kind === 'ctor') {
    say(`Ways to build a ${dispName(ind.name)}:`);
    for (const c of ind.ctors) line(dispName(c) + ' : ', pp(ENV.get(c).type));
  } else if (d.kind === 'rec') {
    say('Rules:');
    for (let k = 0; k < ind.ctors.length; k++) {
      try {
        const c = ENV.get(ind.ctors[k]);
        const ps = []; let t = d.type;
        const take = () => { const w = t; const x = newFVar(w.name && w.name !== '_' ? w.name : 'x', w.dom, null, w.bi); t = instantiate(w.body, x); return x };
        for (let i = 0; i < d.nparams + 1 + d.nminors; i++) ps.push(take());
        let ct = c.type; const params = ps.slice(0, d.nparams);
        for (const p of params) ct = instantiate(ct.body, p);
        const fs = []; while (ct.t === 'pi') { const x = newFVar(ct.name && ct.name !== '_' ? ct.name : 'n', ct.dom); fs.push(x); ct = instantiate(ct.body, x) }
        const lhs = mkApps(Const(d.name), [...ps, mkApps(Const(c.name), [...params, ...fs])]);
        const rhs = betaAll(headBeta(mkApps(d.rules[k], [...ps, ...fs])));
        line('', pp(lhs) + '  ⇝  ' + pp(rhs));
      } catch (e) { }
    }
  } else if (d.part) say(`Part ${d.part.k + 1} of a ${dispName(d.part.ind)}.`);
  else if (d.openOf) say(`Open a ${dispName(d.openOf)}: one case per way it's built.`);
  else if (d.generated && /\.casesOn$/.test(d.name)) say('One case per way it\'s built.');
  else if (d.kind === 'thm' || d.kind === 'axiom') {
    say(d.kind === 'axiom' && !d.unproved ? 'Assumed:' : 'Fact:');
    line('', pp(d.type));
  } else if (d.kind === 'def' && d.value) {
    const { res } = telescope(d);
    const isStatement = sortOf(res) !== null;
    if (!isStatement) {
      const ex = definitionExamples(d);
      if (ex && ex.length) { say('Examples:'); for (const e of ex) line('', `${dispName(d.name)}${e.args.length ? ' ' + e.args.map(argText).join(' ') : ''} = ${ppValue(e.v)}`) }
      else { const u = unfoldingOf(d); if (u) { say('Defined as:'); line('', pp(u.lhs) + ' = ' + pp(u.rhs)) } }
    } else {
      const u = unfoldingOf(d);
      const ex = statementExamples(d);
      if (ex.length) { say('Examples:'); for (const e of ex) box.append(h('div', { class: 'goalline ' + (e.t === 'T' ? 'tex-t' : 'tex-f') }, `${dispName(d.name)} ${e.args.map(argText).join(' ')}`, h('b', { style: 'float:right' }, e.t === 'T' ? 'true' : 'false'))) }
      if (u) {
        say('Means:');
        box.append(h('div', { class: 'typebox' }, bigGlyph(dtree(u.rhs), 290, 70)));
        line('', pp(u.lhs) + '  means  ' + pp(u.rhs));
      }
    }
  }
  if (d.src && d.src.text) {
    const hide = d.kind === 'thm' && d.value && !S.store.solved[d.name] && !S.revealed[d.name];
    const det = h('details', {}, h('summary', {}, 'Show source'), h('pre', { class: 'srcpre' }, hide ? d.src.text.split(':=')[0].trim() + ' := …' : (ind && d.kind !== 'ind' ? ind.src.text : d.src.text)));
    box.append(det);
  }
  if (d.value && d.kind === 'def' && !d.generated || (d.kind === 'thm' && d.value && S.store.solved[d.name])) box.append(h('div', { class: 'row' }, h('button', { onclick: () => { S.back.push({ decl: S.decl, mode: modeOf(), scope: S.scope }); openDecl(d.name, 'reference') } }, 'Open as blocks ↗')));
  return box;
}
function nodeCard(NR) {
  const n = NR.node;
  const c = h('div', { class: 'card' }, h('h2', {}, nodeTitle(n), h('span', { class: 'sub' }, nodeSub(n, NR))));
  if (NR.typeF) c.append(h('div', { class: 'typebox' }, bigGlyph(dtree(NR.typeF), 290, 90)), h('div', { class: 'goalline' }, h('b', {}, 'output : '), pp(NR.typeF)));
  if (n.kind === 'head' && n.head.c) { const d = ENV.get(n.head.c); if (d) { c.append(h('p', { class: 'mono', style: 'font-size:11px' }, dispName(d.name) + ' : ' + pp(d.type))); try { c.append(definitionSection(d)) } catch (e) { } } }
  if (NR.term && n.kind === 'head' && n.arity) c.append(h('p', { class: 'mono', style: 'font-size:11px' }, 'term: ' + shorten(pp(NR.term), 300)));
  if (NR.error) c.append(h('div', { class: 'err' }, NR.error));
  const row = h('div', { class: 'row' });
  if ((n.kind === 'lam' || n.kind === 'pi')) {
    row.append(h('button', { onclick: () => enterScope(n.scope) }, 'Open scope ↘'));
    if (editable()) {
      const inp = h('input', { value: n.names.join(' '), title: 'binder names (space separated)' });
      inp.onchange = () => { const ns = inp.value.trim().split(/\s+/).filter(Boolean).map(s => s.replace(/[^\p{L}\p{N}_'₀-₉]/gu, '') || 'x'); if (ns.length) { setBinderCount(curWork(), n, ns.length); n.names = ns; refresh() } };
      c.append(h('p', {}, 'Binder names:'), h('div', { class: 'row' }, inp));
    }
  }
  if (editable() && n.kind !== 'goal') row.append(h('button', { onclick: () => deleteNode(n.id) }, 'Delete block'));
  if (row.children.length) c.append(row);
  return c;
}

// ------------------------------ bottom panel --------------------------------
function renderBottom() {
  const pre = $('termOut'); const d = curDecl();
  $('tabTerm').classList.toggle('on', S.bottom === 'term'); $('tabSource').classList.toggle('on', S.bottom === 'source');
  if (!d) { pre.textContent = ''; return }
  if (S.bottom === 'term') {
    if (!S.R) { pre.textContent = dispName(d.name) + ' : ' + pp(d.type); return }
    const t = S.R.term;
    let txt = '';
    try { txt = (S.R.decl.kind === 'def' ? 'def ' : 'theorem ') + dispName(d.name) + ' : ' + pp(d.type) + ' :=\n  ' + (t ? ppLong(t, [], 2) : '?').replace(/\n/g, '\n  ') } catch (e) { txt = String(e) }
    pre.textContent = txt;
  } else {
    const hidden = d.kind === 'thm' && d.value && !S.store.solved[d.name] && !S.revealed[d.name] && S.R;
    if (hidden) { pre.replaceChildren(h('div', { class: 'reveal' }, 'The library proof is hidden until you build one. ', h('button', { onclick: () => { S.revealed[d.name] = true; renderBottom() } }, 'Reveal anyway'))); return }
    pre.textContent = d.src ? d.src.text : '(generated)';
  }
}

// ------------------------------ inductive info -----------------------------
function renderInfoCard(d) {
  const box = $('indcard'); box.replaceChildren(); if (!d) return;
  const ind = d.kind === 'ind' ? d : d.ind ? ENV.get(d.ind) : null;
  const b = h('div', { class: 'box' });
  const row = (x) => h('div', { class: 'ctor' }, miniGlyph(dtree(resultType(x.type)), 34), h('code', {}, dispName(x.name) + ' : ' + pp(x.type)));
  if (ind) {
    b.append(h('h2', {}, dispName(ind.name)), h('p', {}, 'An inductive type. Its constructors are the only ways to build values; its recursor is the only way to use them. Both are generated from the declaration below — nothing about it is built in.'));
    b.append(row(ind));
    b.append(h('h3', {}, 'Constructors')); ind.ctors.forEach(c => b.append(row(ENV.get(c))));
    b.append(h('h3', {}, 'Eliminators (generated)')); [ind.name + '.rec', ind.name + '.casesOn'].forEach(n => ENV.get(n) && b.append(row(ENV.get(n))));
    if (ind.src) b.append(h('h3', {}, 'Declaration'), h('pre', { class: 'mono', style: 'background:#f4f6fa;padding:10px;border-radius:8px;white-space:pre-wrap' }, ind.src.text));
  } else {
    b.append(h('h2', {}, dispName(d.name)), row(d), h('p', {}, d.kind === 'axiom' ? 'An axiom: assumed, not built.' : ''));
  }
  box.append(b);
}

// ------------------------------ toast ---------------------------------------
let toastT = 0;
function toast(msg, kind) { const t = $('toast'); t.textContent = msg; t.className = 'toast show ' + (kind || ''); clearTimeout(toastT); toastT = setTimeout(() => t.className = 'toast', kind === 'bad' ? 4200 : 2200) }

// ------------------------------ library modal -------------------------------
let LIBDRAFT = null, LIBFILE = 0;
function openLibModal() { LIBDRAFT = S.lib.slice(); LIBFILE = 1; syncLibModal(); $('libModal').hidden = false }
function syncLibModal() {
  for (const b of $('libTabs').children) b.classList.toggle('on', +b.dataset.f === LIBFILE);
  $('libText').value = LIBDRAFT[LIBFILE];
  $('libErrs').replaceChildren(...S.loadErrors.map(e => h('div', {}, `${e.file}:${e.line}  ${e.decl ? e.decl + ': ' : ''}${e.msg.split('\n')[0]}`)));
  if (!S.loadErrors.length) $('libErrs').textContent = 'Library loaded without errors · ' + ENV.list.length + ' declarations, all kernel-checked.';
}

// ------------------------------ boot ----------------------------------------
function boot() {
  const saved = loadStore();
  S.lib = saved.lib || DEFAULT_LIB.slice(); S.libEdited = !!saved.lib;
  S.store = { works: saved.works || {}, solved: saved.solved || {} };
  applyLibrary();
  const svg = $('svg');
  svg.addEventListener('pointerdown', onPointerDown);
  svg.addEventListener('pointermove', onPointerMove);
  svg.addEventListener('pointerup', onPointerUp);
  svg.addEventListener('pointercancel', () => { DRAG?.path?.remove(); DRAG = null; S.compat = null; applyCompat() });
  svg.addEventListener('dblclick', onDblClick);
  svg.addEventListener('pointerover', e => { if (DRAG) return; const g = e.target.closest && e.target.closest('#nodes [data-node]'); const id = g ? g.dataset.node : null; if (id !== S.hover) { S.hover = id; renderWires() } });
  svg.addEventListener('pointerleave', () => { if (S.hover) { S.hover = null; renderWires() } });
  svg.addEventListener('click', onCtl);
  svg.addEventListener('wheel', onWheel, { passive: false });
  $('search').oninput = () => { S.search = $('search').value; renderPalette() };
  $('tabBlocks').onclick = () => { $('tabBlocks').classList.add('on'); $('tabLevels').classList.remove('on'); $('paneBlocks').hidden = false; $('paneLevels').hidden = true };
  $('tabLevels').onclick = () => { $('tabLevels').classList.add('on'); $('tabBlocks').classList.remove('on'); $('paneLevels').hidden = false; $('paneBlocks').hidden = true };
  $('tabTerm').onclick = () => { S.bottom = 'term'; renderBottom() };
  $('tabSource').onclick = () => { S.bottom = 'source'; renderBottom() };
  for (const b of $('modes').children) b.onclick = () => { if (b.disabled) return; S.store.works[S.decl].mode = b.dataset.mode; S.scope = 's0'; S.sel = null; cancelPick(); refresh() };
  $('fit').onclick = fitView;
  $('hintsBtn').onclick = () => { S.showHints = !S.showHints; $('hintsBtn').setAttribute('aria-pressed', String(S.showHints)); $('hintsBtn').classList.toggle('on', S.showHints); applyHints() };
  $('hintsBtn').classList.add('on');
  $('tidy').onclick = () => { layoutScope(curScope()); renderCanvas(); fitView(); saveStore() };
  $('clearWork').onclick = () => { const e = S.store.works[S.decl]; const m = e.mode; e[m] = null; S.scope = 's0'; S.sel = null; delete S.views[viewKey()]; refresh(true); toast('Restarted.', '') };
  let resetArm = 0;
  $('resetAll').onclick = () => { if (Date.now() - resetArm > 2500) { resetArm = Date.now(); toast('Click again to forget all progress.', 'bad'); return } localStorage.removeItem(STORE_KEY); S.store = { works: {}, solved: {} }; S.views = {}; renderLevels(); openDecl(defaultDecl()); toast('Progress cleared.', '') };
  $('editLib').onclick = openLibModal;
  $('libCancel').onclick = () => { $('libModal').hidden = true };
  for (const b of $('libTabs').children) b.onclick = () => { LIBDRAFT[LIBFILE] = $('libText').value; LIBFILE = +b.dataset.f; syncLibModal() };
  $('libDefault').onclick = () => { LIBDRAFT = DEFAULT_LIB.slice(); syncLibModal() };
  $('libApply').onclick = () => {
    LIBDRAFT[LIBFILE] = $('libText').value;
    S.lib = LIBDRAFT.slice(); S.libEdited = S.lib[0] !== DEFAULT_LIB[0] || S.lib[1] !== DEFAULT_LIB[1];
    const errs = applyLibrary();
    syncLibModal();
    if (!ENV.get(S.decl)) S.decl = defaultDecl();
    openDecl(S.decl);
    if (!errs.length) { $('libModal').hidden = true; toast('Library loaded · ' + ENV.list.length + ' declarations kernel-checked.', 'good') }
  };
  window.addEventListener('keydown', e => {
    if (e.target.closest && e.target.closest('input,textarea')) return;
    if ((e.key === 'Delete' || e.key === 'Backspace') && S.sel?.type === 'node') { deleteNode(S.sel.id); e.preventDefault() }
    else if (e.key === 'Delete' || e.key === 'Backspace') { if (S.sel?.type === 'socket') { disconnect(S.sel.id, S.sel.slot); e.preventDefault() } }
    else if ((e.metaKey || e.ctrlKey) && (e.key === 'z' || e.key === 'Z')) { undo(); e.preventDefault() }
    else if (e.key === 'Escape') { cancelPick(); select(null) }
    else if (e.key === 'f' || e.key === 'F') fitView();
  });
  window.addEventListener('resize', () => applyView());
  (function anim(ms) { for (const [e, t, x, y, w, hh] of ANIM) if (e.isConnected) e.setAttribute('d', glyph(t, x, y, w, hh, ms * .004)); requestAnimationFrame(anim) })(0);
  openDecl(saved.decl && ENV.get(saved.decl) ? saved.decl : defaultDecl());
}
window.ShapeBlocks = { S, ENV: () => ENV, openDecl, connect, applyInto, elabWork, undo };
boot();
