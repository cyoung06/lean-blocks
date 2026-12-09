import { loadCore, libs } from './load.mjs';
import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
const t0 = performance.now();
const res = vm.runInContext('(() => { const r = loadLibrary(libs); return { errors: r.errors, n: ENV.list.length } })()', C);
console.log('decls', res.n, 'time', (performance.now() - t0).toFixed(0) + 'ms');
for (const e of res.errors) console.log('ERR', e.file, e.line, e.decl || '', e.msg);
