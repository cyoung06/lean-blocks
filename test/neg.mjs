import { loadCore, libs } from './load.mjs';
import vm from 'node:vm';
const C = loadCore(); C.libs = libs();
const cases = {
  wrongRfl: 'theorem bad (n : Shape.Nat) : Eq n Shape.Nat.zero := rfl',
  negative: 'inductive Bad : Type where\n  | mk : (Bad → Bad) → Bad',
  existsLarge: 'def w {p : Prop → Prop} (h : Exists p) : Prop := Exists.rec (fun _ => Prop) (fun x _ => x) h',
  orLarge: 'def pick (h : Or True True) : Prop := Or.rec (fun _ => Prop) (fun _ => True) (fun _ => False) h',
  typeInType: 'def tt : Sort* := Sort*',
  numeral: 'def n : Shape.Nat := 0',
  falseIntro: 'theorem f : False := True.intro',
  ok_addZero: 'theorem ok (a : Shape.Nat) : Eq (Shape.add a Shape.Nat.zero) a := rfl',
  ok_two: 'theorem ok2 : Eq (Shape.add Shape.one Shape.one) Shape.two := rfl',
};
for (const [k, v] of Object.entries(cases)) {
  C.extra = v;
  const r = vm.runInContext('(() => { const r = loadLibrary([...libs, {name:"t", text: extra}]); return r.errors })()', C);
  console.log(k.padEnd(12), r.length ? 'REJECTED: ' + r[0].msg.split('\n')[0] : 'accepted');
}
