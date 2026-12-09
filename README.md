# lean-blocks

A Scratch-like visual type theory: **types are shapes, proofs are wiring.**

Drag blocks, plug outputs into sockets, prove theorems — every finished graph is re-checked
by a small dependent-type-theory kernel running in the browser. Nothing is built in: numbers,
equality and logic are all defined in the library text (`src/lib/*.lean`), and proofs are pure
terms (no tactics).

## Layout

- `src/tt.js` — kernel: terms, inductive types (recursors generated), reduction, unification, type checking
- `src/parser.js`, `src/elab.js` — Lean-flavoured library language and its elaborator
- `src/graph.js` — the visual language: blocks/wires ⇄ terms, exact placement checks, suggestions
- `src/ui.js`, `src/style.css`, `src/index.template.html` — the editor
- `src/lib/prelude.lean` — logic from scratch; `src/lib/primes.lean` — example puzzle (infinitely many primes)

## Build & test

```sh
node build.mjs                 # → shapeblocks.html and dist/index.html (single self-contained file)
node test/lib.mjs              # library loads and every declaration passes the kernel
node test/neg.mjs              # kernel rejects bad proofs
node test/graph.mjs puzzle     # every declaration round-trips term → graph → kernel
node test/fuzz.mjs 42 30 ref   # random allowed edits never leave anything red
```

Deployed with Cloudflare Pages from `dist/`.
