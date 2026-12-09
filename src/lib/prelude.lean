-- Prelude: logic, built from nothing but inductive types and functions.
-- Nothing here is known to the system in advance; edit it freely.

inductive True : Prop where
  | intro : True

inductive False : Prop where

inductive Eq {α : Sort*} (a : α) : α → Prop where
  | refl : Eq a a

infix:50 " = " => Eq

theorem rfl {α : Sort*} {a : α} : a = a := Eq.refl

inductive And (a b : Prop) : Prop where
  | intro : a → b → And a b

inductive Or (a b : Prop) : Prop where
  | inl : a → Or a b
  | inr : b → Or a b

inductive Exists {α : Sort*} (p : α → Prop) : Prop where
  | intro : (w : α) → p w → Exists p

def Not (a : Prop) : Prop := a → False

axiom Classical.em (p : Prop) : Or p (Not p)

theorem False.elim {C : Sort*} (h : False) : C :=
  False.rec (fun _ => C) h

theorem Eq.symm {α : Sort*} {a b : α} (h : a = b) : b = a :=
  Eq.rec (motive := fun x _ => x = a) rfl h

theorem Eq.trans {α : Sort*} {a b c : α} (h₁ : a = b) (h₂ : b = c) : a = c :=
  Eq.rec (motive := fun x _ => a = x) h₁ h₂

theorem congrArg {α β : Sort*} {a b : α} (f : α → β) (h : a = b) : f a = f b :=
  Eq.rec (motive := fun x _ => f a = f x) rfl h

theorem Eq.mp {α β : Type 1} (h : α = β) (a : α) : β :=
  Eq.rec (motive := fun x _ => x) a h

theorem And.left {a b : Prop} (h : And a b) : a :=
  And.rec (fun _ => a) (fun x _ => x) h

theorem And.right {a b : Prop} (h : And a b) : b :=
  And.rec (fun _ => b) (fun _ y => y) h

theorem Or.elim {a b c : Prop} (h : Or a b) (left : a → c) (right : b → c) : c :=
  Or.rec (fun _ => c) left right h

theorem Exists.elim {α : Sort*} {p : α → Prop} {b : Prop}
    (h : Exists p) (f : (w : α) → p w → b) : b :=
  Exists.rec (fun _ => b) f h
