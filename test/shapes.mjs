// Find (output, socket) pairs whose glyphs are identical but whose wire is rejected.
import { loadCore, libs } from './load.mjs';
import fs from 'node:fs'; import vm from 'node:vm';
const C = loadCore();
// pull dtree + helpers out of ui.js without running boot()
const ui = fs.readFileSync(new URL('../src/ui.js', import.meta.url), 'utf8');
const pick = name => { const i = ui.indexOf('function ' + name + '('); let d = 0, j = ui.indexOf('{', i); for (; j < ui.length; j++) { if (ui[j] === '{') d++; else if (ui[j] === '}' && !--d) break } return ui.slice(i, j + 1) };
vm.runInContext(['dtree'].map(pick).join('\n'), C);
C.libs = libs();
const out = vm.runInContext(`
loadLibrary(libs);
const res = [];
for (const d of ENV.list.filter(d => d.value && !d.generated && d.kind !== 'rec')) {
  const ref = workFromDecl(d, true);
  for (const sid0 of Object.keys(ref.scopes)) for (const dst0 of ref.scopes[sid0].nodes) dst0.inputs.forEach((wired, slot) => {
    if (!wired) return;
    const w = JSON.parse(JSON.stringify(ref));
    w.scopes[sid0].nodes.find(m => m.id === dst0.id).inputs[slot] = null;
    const R = elabWork(w);
    const sc = w.scopes[sid0];
    const S = R.nodes.get(sid0 + '/' + dst0.id).sockets[slot];
    if (!S || !S.domF) return;
    const sk = JSON.stringify(dtree(S.domF)), sockTxt = pp(S.domF);
    const cands = sc.nodes.filter(n => n.kind !== 'goal').map(n => ({ n, NR: R.nodes.get(sid0 + '/' + n.id) })).filter(o => o.NR.typeF && JSON.stringify(dtree(o.NR.typeF)) === sk).map(o => ({ id: o.n.id, txt: pp(o.NR.typeF) }));
    for (const o of cands) {
      let reason = null;
      if (o.id === dst0.id || dependsOn(sc, o.id, dst0.id)) reason = 'cycle';
      else {
        const before = R.errors.length;
        const w2 = JSON.parse(JSON.stringify(w));
        w2.scopes[sid0].nodes.find(m => m.id === dst0.id).inputs[slot] = o.id;
        const R2 = elabWork(w2);
        const s2 = R2.nodes.get(sid0 + '/' + dst0.id).sockets[slot];
        if (s2.status === 'error') reason = 'mismatch: ' + (s2.msg || '').replace(/\s+/g, ' ');
      }
      if (reason && reason !== 'cycle') res.push({ decl: d.name, shape: sk.slice(0, 60), reason: reason.slice(0, 200), out: o.txt, sock: sockTxt, same: o.txt === sockTxt });
    }
  });
}
res`, C);
const cat = r => r.same ? 'SAME TEXT' : r.out.includes('?') || r.sock.includes('?') ? 'unknown (?) shapes' : r.out.replace(/\s/g,'').length !== r.sock.replace(/\s/g,'').length ? 'differs below glyph depth / text' : 'other';
const _old = r => r.reason.startsWith('cycle') ? 'cycle' : r.reason.startsWith('breaks') ? 'breaks other' : 'mismatch';
const by = {};
for (const r of out) (by[cat(r)] ??= []).push(r);
for (const [k, v] of Object.entries(by)) {
  console.log(`\n== ${k}: ${v.length}`);
  for (const r of v.slice(0, 14)) console.log(`  [${r.decl}] out: ${r.out}\n      sock: ${r.sock}\n      ${r.reason}`);
}
console.log("refused identical-shape wires (excluding loops):", out.length);
