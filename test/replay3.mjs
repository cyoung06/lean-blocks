import { loadCore, libs } from './load.mjs';
import fs from 'node:fs'; import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
C.W = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
console.log(vm.runInContext(`
loadLibrary(libs);
const R = elabWork(W);
const out = R.errors.map(e => e.scope+'/'+e.node+':'+e.slot+' '+(e.msg||'').slice(0,60));
// find metas whose solutions form a cycle
const cyc = [];
for (const [id, m] of MCTX.metas) {
  if (m.val === undefined) continue;
  const seen = new Set([id]); let frontier = [...collectMetas(m.val)]; let hit = false, n = 0;
  while (frontier.length && n++ < 5000) { const x = frontier.pop(); if (x === id) { hit = true; break } if (seen.has(x)) continue; seen.add(x); const v = MCTX.metas.get(x).val; if (v !== undefined) frontier.push(...collectMetas(v)) }
  if (hit) cyc.push(id + ' (' + m.name + (m.opaque ? ', opaque' : '') + ')');
}
JSON.stringify({ out, cyc: cyc.slice(0, 10) }, null, 1)`, C));
