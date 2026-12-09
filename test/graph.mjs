import { loadCore, libs } from './load.mjs';
import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
vm.runInContext(`
var LIB = loadLibrary(libs);
function roundTrip(d) {
  const w = workFromDecl(d, true);
  const t0 = performance.now();
  const R = elabWork(w);
  const ms = performance.now() - t0;
  const nodes = Object.values(w.scopes).reduce((a, s) => a + s.nodes.length, 0);
  return { name: d.name, ok: R.complete, ms, nodes, holes: R.openHoles.length, errors: R.reachErrors.map(e => e.msg), nodeErrors: R.nodeErrors.map(n => n.error), kernel: R.kernel, unsolved: R.unsolved, stuck: R.stuck };
}
function puzzle(d) {
  const ref = workFromDecl(d, true);
  const w = JSON.parse(JSON.stringify(ref));
  for (const sc of Object.values(w.scopes)) for (const n of sc.nodes) n.inputs = n.inputs.map(() => null);
  let rejected = [];
  // add wires scope by scope in reference order
  for (const sid of Object.keys(ref.scopes)) for (const n of ref.scopes[sid].nodes) n.inputs.forEach((s, i) => {
    if (!s) return;
    const before = elabWork(w).errors.length;
    w.scopes[sid].nodes.find(m => m.id === n.id).inputs[i] = s;
    const R = elabWork(w);
    if (R.errors.length > before) rejected.push(sid + '/' + n.id + ':' + i + ' ' + R.errors.at(-1).msg.split('\\n').join(' '));
  });
  const R = elabWork(w);
  return { name: d.name, ok: R.complete, rejected };
}
`, C);
const names = vm.runInContext('ENV.list.filter(d => d.value && !d.generated && d.kind !== "rec").map(d => d.name)', C);
let bad = 0, total = 0;
for (const n of names) {
  C.N = n;
  const r = vm.runInContext('roundTrip(ENV.get(N))', C);
  total += r.ms;
  if (!r.ok) { bad++; console.log('FAIL', r.name, JSON.stringify({ holes: r.holes, errors: r.errors, nodeErrors: r.nodeErrors, kernel: r.kernel, unsolved: r.unsolved, stuck: r.stuck }).slice(0, 600)) }
  else if (r.ms > 50) console.log('slow', r.name, r.ms.toFixed(0) + 'ms', r.nodes + ' nodes');
}
console.log(`round trip: ${names.length - bad}/${names.length} ok, total ${total.toFixed(0)}ms`);
if (process.argv[2] === 'puzzle') {
  let pb = 0;
  for (const n of names) { C.N = n; const r = vm.runInContext('puzzle(ENV.get(N))', C); if (!r.ok || r.rejected.length) { pb++; console.log('PUZZLE', r.name, r.ok, r.rejected.slice(0, 3)) } }
  console.log('puzzle failures', pb);
}
