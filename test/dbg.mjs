import { loadCore, libs } from './load.mjs';
import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
console.log(vm.runInContext(`
loadLibrary(libs);
const w = workFromDecl(ENV.get('Shape.primeDivisorStep'), true);
const R = elabWork(w);
const e = R.errors[0];
const NR = R.nodes.get(e.scope + '/' + e.node);
const S = NR.sockets[e.slot];
const src = R.nodes.get(e.scope + '/' + S.src);
// replay
const s = snapshot();
let r = isDefEq(src.type, S.dom, true);
JSON.stringify({node: NR.node.head, slot: e.slot, src: src.node.kind, srcT: pp(src.type), dom: pp(S.dom), replay: r, srcErr: src.error})
`, C));
