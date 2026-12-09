import { loadCore, libs } from './load.mjs';
import fs from 'node:fs'; import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
C.W = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
console.log(vm.runInContext(`
loadLibrary(libs);
// patch isDefEq to capture the first overflow stack
const orig = isDefEq; let caught = null, depth = 0, frames = [];
isDefEq = function(a, b, leq) { depth++; if (depth > 900 && frames.length < 14) frames.push(pp(a).slice(0,90) + '  =?=  ' + pp(b).slice(0,90)); try { return orig(a, b, leq) } finally { depth-- } };
const R = elabWork(W);
const n62 = W.scopes.s0.nodes.find(n => n.id === 'n62');
JSON.stringify({ errs: R.errors.length, n62: n62 && n62.head, frames: frames.slice(0, 14) }, null, 1)
`, C));
