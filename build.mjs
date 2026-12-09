// Bundles src/ into a single self-contained shapeblocks.html
import fs from 'node:fs';
const r = f => fs.readFileSync(new URL('src/' + f, import.meta.url), 'utf8');
const libs = [r('lib/prelude.lean'), r('lib/primes.lean')];
const js = [
  `const DEFAULT_LIB = ${JSON.stringify(libs).replace(/<\//g, '<\\/')};`,
  r('tt.js'), r('parser.js'), r('elab.js'), r('graph.js'), r('ui.js'),
].join('\n;\n');
const html = r('index.template.html').replace('/*STYLE*/', () => r('style.css')).replace('/*SCRIPT*/', () => js.replace(/<\/script/gi, '<\\/script'));
fs.writeFileSync(new URL('shapeblocks.html', import.meta.url), html);
fs.mkdirSync(new URL('dist/', import.meta.url), { recursive: true });
fs.writeFileSync(new URL('dist/index.html', import.meta.url), html); // Cloudflare Pages output
console.log('wrote shapeblocks.html', (html.length / 1024).toFixed(0) + ' KB');
