import { loadCore, libs } from './load.mjs';
import fs from 'node:fs'; import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
C.W = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
console.log(vm.runInContext(`
loadLibrary(libs);
Error.stackTraceLimit = 60;
let st = null;
const origM = markError;
markError = function(R, o, msg) { return origM(R, o, msg) };
// capture a stack from the first RangeError thrown anywhere in isDefEq
const origD = isDefEq;
isDefEq = function(a, b, leq) { try { return origD(a, b, leq) } catch (e) { if (!st && e instanceof RangeError) st = e.stack.split('\\n').slice(0, 60).map(l => l.trim().split(' (')[0]).join('\\n'); throw e } };
elabWork(W);
// summarise the repeating cycle
st`, C));
