import { loadCore, libs } from './load.mjs';
import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
C.extra = `
namespace Shape
-- a user-added open problem: no proof given
theorem addZeroZero (a : Nat) : add zero (add zero a) = a := ?
end Shape
inductive Bool : Type where
  | true : Bool
  | false : Bool
def not (b : Bool) : Bool := Bool.casesOn (motive := fun _ => Bool) b Bool.false Bool.true
theorem notNot (b : Bool) : not (not b) = b := ?
`;
console.log(vm.runInContext(`
const r = loadLibrary([...libs, {name:'puzzle.lean', text: extra}]);
const d = ENV.get('Shape.addZeroZero'), d2 = ENV.get('notNot');
const R = elabWork(blankWork(d2));
JSON.stringify({errors: r.errors, open1: d && d.unproved, open2: d2 && d2.unproved, goal: pp(R.nodes.get('s0/goal').sockets[0].dom), sugg: suggestFor(R,'s0','goal',0,5).map(s=>s.label)})
`, C));
