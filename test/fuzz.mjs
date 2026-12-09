// Random walks of *allowed* edits; any red socket afterwards is a bug.
import { loadCore, libs } from './load.mjs';
import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
const seed = +(process.argv[2] || 1), steps = +(process.argv[3] || 40), only = process.argv[4] === 'ref' ? '' : process.argv[4], fromRef = process.argv.includes('ref');
const r = vm.runInContext(`
loadLibrary(libs);
let rng = ${seed};
const rand = n => { rng = (rng * 1103515245 + 12345) % 2147483648; return rng % n };
const out = [];
const decls = ENV.list.filter(d => d.value && d.kind === 'thm' && !d.generated && (!${JSON.stringify(only || '')} || d.name.includes(${JSON.stringify(only || '')})));
for (const d of decls) {
  let w = workFromDecl(d, ${fromRef});
  let R = elabWork(w);
  const log = [];
  for (let step = 0; step < ${steps}; step++) {
    const sids = Object.keys(w.scopes); const sid = sids[rand(sids.length)]; const sc = w.scopes[sid];
    const filled = []; const empty = [];
    sc.nodes.forEach(n => n.inputs.forEach((x, i) => (x ? filled : empty).push([n.id, i])));
    if (filled.length && rand(${fromRef} ? 2 : 5) === 0) { // disconnect
      const [id, i] = filled[rand(filled.length)];
      sc.nodes.find(n => n.id === id).inputs[i] = null; log.push('cut ' + sid + '/' + id + ':' + i);
    } else {
      if (!empty.length) continue;
      const [id, i] = empty[rand(empty.length)];
      const srcs = sc.nodes.filter(n => n.kind !== 'goal');
      const cand = srcs.map(n => n.id).filter(s => trialPlace(w, sid, id, i, s, Object.assign(R.errors.slice(), {nodeErr: new Set([...R.nodes.values()].filter(x => x.error || x.overflow).map(x => x.scope + '/' + x.node.id))})).ok);
      if (!cand.length) continue;
      const s = cand[rand(cand.length)];
      sc.nodes.find(n => n.id === id).inputs[i] = s; log.push('wire ' + sid + '/' + s + ' -> ' + id + ':' + i);
    }
    R = elabWork(w);
    const red = R.errors.length + [...R.nodes.values()].filter(x => x.error || x.overflow).length + (R.kernel && !R.kernel.ok ? 1 : 0);
    if (red) { out.push({ work: JSON.stringify(w), decl: d.name, step, log: log.slice(-6), errs: R.errors.map(e => e.scope + '/' + e.node + ':' + e.slot + ' ' + (e.msg || '').replace(/\\s+/g, ' ').slice(0, 160)), nodeErr: [...R.nodes.values()].filter(x => x.error).map(x => x.error), kernel: R.kernel }); break }
  }
}
out`, C);
console.log(r.length + ' decls turned red');
import fs from 'node:fs';
for (const x of r.slice(0, 6)) { fs.writeFileSync(new URL('../test/red-' + x.decl + '.json', import.meta.url), x.work); delete x.work; console.log(JSON.stringify(x, null, 1)) }
