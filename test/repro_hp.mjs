import { loadCore, libs } from './load.mjs';
import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
console.log(vm.runInContext(`
loadLibrary(libs);
const d = ENV.get('Shape.infinitelyManyPrimes');
const w = workFromDecl(d, true);
// inside fun p hp: find Exists.intro and wire hp straight into its proof socket
let found = null;
for (const sc of Object.values(w.scopes)) for (const n of sc.nodes) if (n.head && n.head.c === 'Exists.intro') found = { sc, n };
const { sc, n } = found;
const owner = Object.values(w.scopes).find(s => s.nodes.some(m => m.scope === sc.id))?.nodes.find(m => m.scope === sc.id);
let hp = sc.nodes.find(m => m.head && m.head.l === sc.id + '.1');
if (!hp) { hp = { id: 'hpx', kind: 'head', head: { l: sc.id + '.1' }, arity: 0, inputs: [], x: 0, y: 0 }; sc.nodes.push(hp) }
const base = elabWork(w);
const verdict = trialPlace(Object.assign(w, {}), sc.id, n.id, 1, hp.id, base.errors);
// apply anyway (as the UI did) by replacing the existing wire
const prev = n.inputs[1]; n.inputs[1] = null;
const before = elabWork(w);
const v2 = trialPlace(w, sc.id, n.id, 1, hp.id, before.errors);
n.inputs[1] = hp.id;
const R = elabWork(w);
JSON.stringify({ scope: sc.id, owner: owner && owner.names, trialOnEmpty: v2, complete: R.complete, kernel: R.kernel, errors: R.errors.map(e => e.msg && e.msg.replace(/\\s+/g,' ').slice(0,120)) }, null, 1)
`, C));
