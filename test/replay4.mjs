import { loadCore, libs } from './load.mjs';
import fs from 'node:fs'; import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
C.W = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
console.log(vm.runInContext(`
loadLibrary(libs);
Error.stackTraceLimit = 14;
const log = [];
const origA = assignMeta;
assignMeta = function(id, val) {
  if (['m8','m28','m53'].includes(id)) log.push(id + ' := ' + [...collectMetas(val)].join(',') + '\\n   ' + new Error().stack.split('\\n').slice(2, 9).map(l => l.trim().replace(/\\(.*\\)/, '')).join(' < '));
  return origA(id, val);
};
elabWork(W);
log.join('\\n')`, C));
