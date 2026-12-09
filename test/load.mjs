import fs from 'node:fs'; import vm from 'node:vm';
const root = new URL('..', import.meta.url).pathname;
export function loadCore(files = ['tt.js', 'parser.js', 'elab.js', 'graph.js']) {
  const ctx = vm.createContext({ console, performance });
  for (const f of files) { const p = root + 'src/' + f; if (fs.existsSync(p)) vm.runInContext(fs.readFileSync(p, 'utf8'), ctx, { filename: f }) }
  return ctx;
}
export const libs = () => [
  { name: 'prelude.lean', text: fs.readFileSync(root + 'src/lib/prelude.lean', 'utf8') },
  { name: 'primes.lean', text: fs.readFileSync(root + 'src/lib/primes.lean', 'utf8') }];
