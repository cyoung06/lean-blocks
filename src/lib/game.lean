-- The game: types are shapes, proofs are wiring.
-- Each logic world mirrors a programming world with the same blocks.

/-- Blocks have holes on top and a shape below. Plug shapes into matching holes. -/
world "Functions"

inductive Bool : Type where
  | true : Bool
  | false : Bool

def flip (b : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) b Bool.false Bool.true

/-- Pick a value of shape `Bool`: drag `Bool.true` into the result.
hint: Click the empty result socket to see what fits. -/
def pickOne : Bool := Bool.true

/-- `flip` has a `Bool` hole on top and gives a `Bool`. Plug `b` into it. -/
def flipIt (b : Bool) : Bool := flip b

/-- Outputs plug into inputs. Flip twice.
hint: Two flip blocks, one feeding the other. -/
def flipTwice (b : Bool) : Bool := flip (flip b)

/-- Functions are values too. `f` has a hole: plug `b` into it. -/
def apply (f : Bool → Bool) (b : Bool) : Bool := f b

/-- Plug `b` into `g`, then the result into `f`. -/
def compose (f g : Bool → Bool) (b : Bool) : Bool := f (g b)

/-- Now the twist: a statement is a shape, and a proof is a value of that shape. -/
world "Implication"

/-- `h` is a proof of `A`. Use it. -/
theorem useIt (A : Prop) (h : A) : A := h

/-- `f` turns proofs of `A` into proofs of `B`. Same as `apply`. -/
theorem modusPonens (A B : Prop) (f : A → B) (a : A) : B := f a

/-- A proof of `A → A` is a function. Use the `fun` block.
hint: Drop `fun` into the result, open it, wire its input to its output. -/
theorem selfImp (A : Prop) : A → A := fun h => h

/-- Same as `compose`, with proofs. -/
theorem impTrans (A B C : Prop) (f : B → C) (g : A → B) : A → C := fun a => f (g a)

/-- A function that ignores its second input.
hint: A `fun` block with two inputs. -/
theorem keep (A B : Prop) : A → B → A := fun a _ => a

/-- A pair holds two things. Drag a part handle to take one out. -/
world "Pairs" unlock parts

inductive Pair (A B : Type) : Type where
  | mk : A → B → Pair A B

/-- Swap the halves: take both parts out, build a new pair.
hint: The small shapes next to `p`'s output are its parts. -/
def Pair.swap (p : Pair Bool Bool) : Pair Bool Bool := Pair.mk (Pair.part2 p) (Pair.part1 p)

inductive And (a b : Prop) : Prop where
  | intro : a → b → And a b

/-- `And a b` is a pair of proofs. Take the left part. -/
theorem And.left {a b : Prop} (h : And a b) : a := And.part1 h

/-- Take the right part. -/
theorem And.right {a b : Prop} (h : And a b) : b := And.part2 h

/-- Same as `Pair.swap`, with proofs. -/
theorem And.swap (a b : Prop) (h : And a b) : And b a := And.intro (And.part2 h) (And.part1 h)

/-- One thing or another. Drag its box into the result to handle both cases. -/
world "Choices" unlock open

inductive Either (A B : Type) : Type where
  | left : A → Either A B
  | right : B → Either A B

/-- Swap the sides of an `Either`.
hint: Drag the box next to `e` into the result: you get one fun block per case. -/
def Either.swap (e : Either Bool Bool) : Either Bool Bool :=
  Either.open e (fun x => Either.right x) (fun y => Either.left y)

inductive Or (a b : Prop) : Prop where
  | inl : a → Or a b
  | inr : b → Or a b

/-- Same as `Either.swap`, with proofs. -/
theorem Or.swap (a b : Prop) (h : Or a b) : Or b a := Or.open h (fun x => Or.inr x) (fun y => Or.inl y)

/-- Handle both cases with the functions you are given. -/
theorem Or.elim {a b c : Prop} (h : Or a b) (left : a → c) (right : b → c) : c := Or.open h left right

/-- Types with nothing in them, and with exactly one thing. -/
world "Nothing"

inductive Empty : Type where

/-- `Empty` has no values, so opening it needs no cases. -/
def Empty.elim (C : Type) (e : Empty) : C := Empty.open e

inductive False : Prop where

inductive True : Prop where
  | intro : True

/-- Same for statements: from `False`, anything follows. -/
theorem False.elim {C : Sort*} (h : False) : C := False.open h

def Not (a : Prop) : Prop := a → False

/-- `Not a` means `a → False`. Build that function.
hint: A fun block whose input `n` takes a proof of `a`. -/
theorem notNotIntro (a : Prop) (h : a) : Not (Not a) := fun n => n h

axiom Classical.em (p : Prop) : Or p (Not p)

/-- `a = b` is a statement too. Its only proof is `rfl`. -/
world "Equality"

inductive Eq {α : Sort*} (a : α) : α → Prop where
  | refl : Eq a a

infix:50 " = " => Eq

/-- Everything equals itself. -/
theorem rfl {α : Sort*} {a : α} : a = a := Eq.refl

theorem Eq.symm {α : Sort*} {a b : α} (h : a = b) : b = a :=
  Eq.rec (motive := fun x _ => x = a) rfl h

theorem Eq.trans {α : Sort*} {a b c : α} (h₁ : a = b) (h₂ : b = c) : a = c :=
  Eq.rec (motive := fun x _ => a = x) h₁ h₂

theorem congrArg {α β : Sort*} {a b : α} (f : α → β) (h : a = b) : f a = f b :=
  Eq.rec (motive := fun x _ => f a = f x) rfl h

theorem Eq.mp {α β : Type 1} (h : α = β) (a : α) : β :=
  Eq.rec (motive := fun x _ => x) a h

/-- Flip an equality around with `Eq.symm`. -/
theorem flipEq (x y : Bool) (h : x = y) : y = x := Eq.symm h

/-- Chain two equalities with `Eq.trans`. -/
theorem chain (x y z : Bool) (h : x = y) (g : y = z) : x = z := Eq.trans h g

/-- Apply `flip` to both sides with `congrArg`. -/
theorem flipBoth (x y : Bool) (h : x = y) : flip x = flip y := congrArg flip h

/-- Computation counts: `flip Bool.false` is `Bool.true`, so `rfl` proves it. -/
theorem flipFalse : flip Bool.false = Bool.true := rfl

/-- A function whose output shape depends on its input; and a pair whose second part depends on its first. -/
world "For all & exists"

/-- `h` works for every `b`. Plug in `Bool.true`. -/
theorem forTrue (P : Bool → Prop) (h : (b : Bool) → P b) : P Bool.true := h Bool.true

inductive Exists {α : Sort*} (p : α → Prop) : Prop where
  | intro : (w : α) → p w → Exists p

/-- Give a witness and a proof for it.
hint: `Exists.intro` with `Bool.false`; then `rfl`. -/
theorem someFlip : Exists (fun b : Bool => flip b = Bool.true) := Exists.intro Bool.false rfl

/-- Open the box to use what is inside. -/
theorem Exists.elim {α : Sort*} {p : α → Prop} {b : Prop}
    (h : Exists p) (f : (w : α) → p w → b) : b :=
  Exists.open h f
