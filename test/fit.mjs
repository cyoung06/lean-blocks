// Invariant: a socket lights up (deepFits === 'yes')  <=>  the full elaboration accepts the wire.
import { loadCore, libs } from './load.mjs';
import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
const r = vm.runInContext(`
loadLibrary(libs);
let agree = 0, falseYes = [], falseNo = [];
function check(d, w) {
  const R = elabWork(w);
  const jobs = [];
  for (const sid of Object.keys(w.scopes)) {
    const sc = w.scopes[sid];
    for (const dst of sc.nodes) { const DR = R.nodes.get(sid + '/' + dst.id); DR.sockets.forEach((S, slot) => {
      if (!S || !S.dom || dst.inputs[slot] || S.status !== 'empty') return;
      for (const src of sc.nodes) {
        if (src.kind === 'goal' || src.id === dst.id || dependsOn(sc, src.id, dst.id)) continue;
        const SN = R.nodes.get(sid + '/' + src.id); if (!SN.term || SN.error) continue;
        jobs.push({ sid, dst: dst.id, slot, src: src.id, v: deepFits(R, sid, S, SN.term, SN.type) });
      }
    }) }
  }
  const base = R.errors.length;
  for (const j of jobs) {
    const w2 = JSON.parse(JSON.stringify(w));
    w2.scopes[j.sid].nodes.find(m => m.id === j.dst).inputs[j.slot] = j.src;
    const R2 = elabWork(w2);
    const ok = R2.nodes.get(j.sid + '/' + j.dst).sockets[j.slot].status === 'ok' && R2.errors.length === base;
    const yes = j.v === 'yes';
    if (ok === yes) agree++; else (yes ? falseYes : falseNo).push(d.name + ' ' + j.sid + '/' + j.dst + ':' + j.slot + ' <- ' + j.src + ' (' + j.v + ') ' + (R2.errors.at(-1)?.msg || '').replace(/\\s+/g, ' ').slice(0, 120));
  }
}
for (const d of ENV.list.filter(d => d.value && !d.generated && d.kind !== 'rec')) {
  const ref = workFromDecl(d, true);
  check(d, workFromDecl(d, false));                        // empty puzzle
  // half-wired states: keep every other wire
  const half = JSON.parse(JSON.stringify(ref)); let i = 0;
  for (const sc of Object.values(half.scopes)) for (const n of sc.nodes) n.inputs = n.inputs.map(x => (i++ % 2) ? null : x);
  check(d, half);
}
({ agree, falseYes: falseYes.length, falseNo: falseNo.length, fy: falseYes.slice(0, 8), fn: falseNo.slice(0, 8) })
`, C);
console.log(JSON.stringify(r, null, 1));
