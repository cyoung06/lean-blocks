import { loadCore, libs } from './load.mjs';
import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
console.log(vm.runInContext(`
loadLibrary(libs);
const out=[];
for (const name of ['Shape.addCancelLeft','Shape.leTotal','Shape.strongInd','Shape.dvdFactorial']) {
  const w = workFromDecl(ENV.get(name), false);
  const R = elabWork(w);
  for (const NR of R.nodes.values()) if (NR.error || NR.overflow) {
    const n = NR.node;
    out.push(name + ' ' + NR.scope + '/' + n.id + ' ' + (n.head ? (n.head.c || n.head.l) : n.kind) + ' arity=' + n.arity + ' overflow=' + NR.overflow + ' type=' + pp(NR.type) + ' err=' + NR.error);
  }
}
out.join('\\n')`, C));
