import { loadCore, libs } from './load.mjs';
import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
console.log(vm.runInContext(`
loadLibrary(libs);
const out = [];
for (const name of ['Shape.leRefl', 'Shape.mulOne', 'Shape.noSuccLeZero', 'Shape.infinitelyManyPrimes']) {
  const w = blankWork(ENV.get(name));
  let t0 = performance.now(); const R = elabWork(w); const t1 = performance.now();
  const sug = suggestFor(R, 's0', 'goal', 0, 8); const t2 = performance.now();
  out.push(name + '  goal: ' + pp(R.nodes.get('s0/goal').sockets[0].dom) + '  [elab ' + (t1-t0).toFixed(1) + 'ms, suggest ' + (t2-t1).toFixed(0) + 'ms]\\n    ' + sug.map(s => s.label + (s.arity ? '/' + s.arity : '') + (s.exact ? '' : '?')).join(', '));
}
out.join('\\n')
`, C));
