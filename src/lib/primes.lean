-- Euclid: infinitely many primes, over a custom Nat.

namespace Shape

/-- Numbers built from `zero` and `succ`. `Nat.rec` builds functions out of a number, and proofs about it: the same block. -/
world "Recursion = induction" unlock rec types

inductive Nat : Type where
  | zero : Nat
  | succ : Nat → Nat

open Nat (zero succ)

def one : Nat := succ zero
def two : Nat := succ one

/-- Build addition with `Nat.rec`: start from `a`, add one `succ` per step of `b`.
hint: motive `fun _ => Nat`, zero case `a`, succ case `fun _ r => succ r`, then `b`. -/
def add (a b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun _ r => succ r) b

def mul (a b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) zero (fun _ r => add r a) b

def factorial (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) one (fun k r => mul (succ k) r) n

def Le (a b : Nat) : Prop := Exists (fun k : Nat => add a k = b)
def Lt (a b : Nat) : Prop := Le (succ a) b
def Dvd (a b : Nat) : Prop := Exists (fun k : Nat => b = mul a k)
-- Standard no-proper-divisor definition of primality.
def Prime (p : Nat) : Prop :=
  And (Le two p) ((d : Nat) → Le two d → Lt d p → Dvd d p → False)

-- Equality and constructors.
def pred (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) zero (fun k _ => k) n

def IsZero (n : Nat) : Prop :=
  Nat.rec (motive := fun _ => Prop) True (fun _ _ => False) n

theorem zeroNeSucc (n : Nat) (e : zero = succ n) : False :=
  Eq.mp (congrArg IsZero e) True.intro

theorem succInj {a b : Nat} (e : succ a = succ b) : a = b :=
  congrArg pred e

theorem transport {a b : Nat} (P : Nat → Prop) (e : a = b) (h : P a) : P b :=
  Eq.mp (congrArg P e) h

-- Addition.
/-- The same `Nat.rec`, now building a proof: this is induction.
hint: motive `fun n => add zero n = n`; zero case `rfl`; succ case `congrArg succ ih`. -/
theorem zeroAdd (a : Nat) : add zero a = a :=
  Nat.rec (motive := fun n => add zero n = n) rfl
    (fun _ ih => congrArg succ ih) a

theorem succAdd (a b : Nat) : add (succ a) b = succ (add a b) :=
  Nat.rec (motive := fun n => add (succ a) n = succ (add a n)) rfl
    (fun _ ih => congrArg succ ih) b

theorem addAssoc (a b c : Nat) : add (add a b) c = add a (add b c) :=
  Nat.rec (motive := fun n => add (add a b) n = add a (add b n)) rfl
    (fun _ ih => congrArg succ ih) c

theorem addComm (a b : Nat) : add a b = add b a :=
  Nat.rec (motive := fun n => add a n = add n a)
    (Eq.symm (zeroAdd a))
    (fun k ih => Eq.trans (congrArg succ ih) (Eq.symm (succAdd k a))) b

theorem addCancelLeft (a b c : Nat) : add a b = add a c → b = c :=
  Nat.rec (motive := fun n => add n b = add n c → b = c)
    (fun e => Eq.trans (Eq.symm (zeroAdd b)) (Eq.trans e (zeroAdd c)))
    (fun k ih e => ih (succInj (Eq.trans (Eq.symm (succAdd k b))
      (Eq.trans e (succAdd k c))))) a

-- Multiplication.
theorem zeroMul (a : Nat) : mul zero a = zero :=
  Nat.rec (motive := fun n => mul zero n = zero) rfl (fun _ ih => ih) a

/-- `mul a one` computes to `add zero a`. Use an earlier level. -/
theorem mulOne (a : Nat) : mul a one = a := zeroAdd a

theorem mulAdd (a b c : Nat) : mul a (add b c) = add (mul a b) (mul a c) :=
  Nat.rec (motive := fun n => mul a (add b n) = add (mul a b) (mul a n)) rfl
    (fun k ih => Eq.trans (congrArg (fun x => add x a) ih)
      (addAssoc (mul a b) (mul a k) a)) c

theorem mulAssoc (a b c : Nat) : mul (mul a b) c = mul a (mul b c) :=
  Nat.rec (motive := fun n => mul (mul a b) n = mul a (mul b n)) rfl
    (fun k ih => Eq.trans (congrArg (fun x => add x (mul a b)) ih)
      (Eq.symm (mulAdd a (mul b k) b))) c

theorem succMul (a b : Nat) : mul (succ a) b = add (mul a b) b :=
  Nat.rec (motive := fun n => mul (succ a) n = add (mul a n) n) rfl
    (fun k ih =>
      Eq.trans (congrArg (fun x => add x (succ a)) ih)
        (congrArg succ
          (Eq.trans (addAssoc (mul a k) k a)
            (Eq.trans (congrArg (add (mul a k)) (addComm k a))
              (Eq.symm (addAssoc (mul a k) a k)))))) b

theorem mulComm (a b : Nat) : mul a b = mul b a :=
  Nat.rec (motive := fun n => mul a n = mul n a)
    (Eq.symm (zeroMul a))
    (fun k ih => Eq.trans (congrArg (fun x => add x a) ih)
      (Eq.symm (succMul k a))) b

/-- Everything at once: Euclid's proof that there are infinitely many primes. -/
world "Infinitely many primes" puzzle all

-- Order is defined using addition witnesses, not Lean's order.
theorem leRefl (a : Nat) : Le a a := Exists.intro zero rfl

theorem zeroLe (a : Nat) : Le zero a := Exists.intro a (zeroAdd a)

theorem leTrans (a b c : Nat) (h : Le a b) (g : Le b c) : Le a c :=
  Exists.elim h (fun k hk => Exists.elim g (fun l hl =>
    Exists.intro (add k l) (Eq.trans (Eq.symm (addAssoc a k l))
      (Eq.trans (congrArg (fun x => add x l) hk) hl))))

theorem leSucc (a b : Nat) (h : Le a b) : Le (succ a) (succ b) :=
  Exists.elim h (fun k e => Exists.intro k
    (Eq.trans (succAdd a k) (congrArg succ e)))

theorem leSuccCancel (a b : Nat) (h : Le (succ a) (succ b)) : Le a b :=
  Exists.elim h (fun k e => Exists.intro k
    (succInj (Eq.trans (Eq.symm (succAdd a k)) e)))

theorem leZero (a : Nat) (h : Le a zero) : a = zero :=
  Exists.elim h (fun k e => Nat.casesOn
    (motive := fun j => add a j = zero → a = zero) k
    (fun eq0 => eq0)
    (fun j eq0 => False.elim (zeroNeSucc (add a j) (Eq.symm eq0))) e)

theorem noSuccLeSelf (a : Nat) (h : Le (succ a) a) : False :=
  Exists.elim h (fun k e =>
    zeroNeSucc k (Eq.symm (addCancelLeft a (succ k) zero
      (Eq.trans (Eq.symm (succAdd a k)) e))))

theorem noSuccLeZero (a : Nat) (h : Le (succ a) zero) : False :=
  zeroNeSucc a (Eq.symm (leZero (succ a) h))

theorem leSuccSplit (a b : Nat) (h : Le a (succ b)) : Or (a = succ b) (Le a b) :=
  Exists.elim h (fun k e => Nat.casesOn
    (motive := fun j => add a j = succ b → Or (a = succ b) (Le a b)) k
    (fun eq0 => Or.inl eq0)
    (fun j eq0 => Or.inr (Exists.intro j (succInj eq0))) e)

theorem leTotal (a b : Nat) : Or (Le a b) (Le b a) :=
  Nat.rec (motive := fun x => (y : Nat) → Or (Le x y) (Le y x))
    (fun y => Or.inl (zeroLe y))
    (fun k ih y => Nat.casesOn
      (motive := fun z => Or (Le (succ k) z) (Le z (succ k))) y
      (Or.inr (zeroLe (succ k)))
      (fun j => Or.elim (ih j)
        (fun h => Or.inl (leSucc k j h))
        (fun h => Or.inr (leSucc j k h)))) a b

theorem ltOfNotGe (a b : Nat) (h : Le b a → False) : Lt a b :=
  Or.elim (leTotal a b)
    (fun hab => Exists.elim hab (fun k e => Nat.casesOn
      (motive := fun j => add a j = b → Lt a b) k
      (fun eq0 => False.elim (h (transport (fun x => Le x a) eq0 (leRefl a))))
      (fun j eq0 => Exists.intro j (Eq.trans (succAdd a j) eq0)) e))
    (fun hba => False.elim (h hba))

theorem oneLeTwo : Le one two := Exists.intro one rfl

theorem twoNonzero (a : Nat) (h : Le two a) (e : a = zero) : False :=
  noSuccLeZero one (transport (Le two) e h)

-- Strong induction, constructed from the custom Nat recursor.
theorem strongInd (P : Nat → Prop)
    (step : (n : Nat) → ((m : Nat) → Lt m n → P m) → P n) (n : Nat) : P n :=
  let bounded := Nat.rec (motive := fun k => (m : Nat) → Le m k → P m)
    (fun m hm => transport P (Eq.symm (leZero m hm))
      (step zero (fun j hj => False.elim (noSuccLeZero j hj))))
    (fun k ih m hm => Or.elim (leSuccSplit m k hm)
      (fun e => transport P (Eq.symm e)
        (step (succ k) (fun j hj => ih j (leSuccCancel j k hj))))
      (fun h => ih m h)) n
  bounded n (leRefl n)

-- Divisibility algebra.
theorem dvdRefl (a : Nat) : Dvd a a := Exists.intro one (Eq.symm (mulOne a))

theorem dvdMulLeft (a b : Nat) : Dvd a (mul a b) := Exists.intro b rfl

theorem dvdMulRight (a b : Nat) : Dvd b (mul a b) := Exists.intro a (mulComm a b)

theorem dvdTrans (a b c : Nat) (h : Dvd a b) (g : Dvd b c) : Dvd a c :=
  Exists.elim h (fun k hk => Exists.elim g (fun l hl =>
    Exists.intro (mul k l) (Eq.trans hl
      (Eq.trans (congrArg (fun x => mul x l) hk) (mulAssoc a k l)))))

theorem leMulSucc (a k : Nat) : Le a (mul a (succ k)) :=
  Exists.intro (mul a k) (addComm a (mul a k))

theorem dvdLe (a b : Nat) (h : Dvd a b) (hb : b = zero → False) : Le a b :=
  Exists.elim h (fun k e => Nat.casesOn
    (motive := fun j => b = mul a j → Le a b) k
    (fun eq0 => False.elim (hb eq0))
    (fun j eq0 => transport (Le a) (Eq.symm eq0) (leMulSucc a j)) e)

theorem dvdSuccDiff (p a : Nat) (ha : Dvd p a) (hs : Dvd p (succ a)) : Dvd p one :=
  Exists.elim ha (fun k hk => Exists.elim hs (fun l hl =>
    Or.elim (leTotal k l)
      (fun hkl => Exists.elim hkl (fun j hj =>
        Exists.intro j (addCancelLeft (mul p k) one (mul p j)
          (Eq.trans (congrArg succ (Eq.symm hk))
            (Eq.trans hl (Eq.trans (congrArg (mul p) (Eq.symm hj))
              (mulAdd p k j)))))))
      (fun hlk => Exists.elim hlk (fun j hj =>
        False.elim (noSuccLeSelf a (Exists.intro (mul p j)
          (Eq.trans (congrArg (fun x => add x (mul p j)) hl)
            (Eq.trans (Eq.symm (mulAdd p l j))
              (Eq.trans (congrArg (mul p) hj) (Eq.symm hk))))))))))

theorem notDvdOne (p : Nat) (hp : Le two p) (h : Dvd p one) : False :=
  noSuccLeSelf one (leTrans two p one hp
    (dvdLe p one h (fun e => zeroNeSucc zero (Eq.symm e))))

-- Factorials.
theorem factorialPos (n : Nat) : Le one (factorial n) :=
  Nat.rec (motive := fun k => Le one (factorial k)) (leRefl one)
    (fun k ih => leTrans one (factorial k) (factorial (succ k)) ih
      (transport (Le (factorial k)) (mulComm (factorial k) (succ k))
        (leMulSucc (factorial k) k))) n

theorem dvdFactorial (p n : Nat) (hp : Le two p) : Le p n → Dvd p (factorial n) :=
  Nat.rec (motive := fun k => Le p k → Dvd p (factorial k))
    (fun h => False.elim (twoNonzero p hp (leZero p h)))
    (fun k ih h => Or.elim (leSuccSplit p k h)
      (fun e => transport (fun x => Dvd x (factorial (succ k))) (Eq.symm e)
        (dvdMulLeft (succ k) (factorial k)))
      (fun hpk => dvdTrans p (factorial k) (factorial (succ k))
        (ih hpk) (dvdMulRight (succ k) (factorial k)))) n

-- Every n >= 2 has a prime divisor. Classical excluded middle is the only
-- nonconstructive ingredient; no arithmetic library is involved.
def HasPrimeDivisor (n : Nat) : Prop :=
  Le two n → Exists (fun p : Nat => And (Prime p) (Dvd p n))

def HasProperFactor (n : Nat) : Prop :=
  Exists (fun d : Nat => And (Le two d) (And (Lt d n) (Dvd d n)))

theorem primeDivisorStep (n : Nat) (ih : (d : Nat) → Lt d n → HasPrimeDivisor d)
    : HasPrimeDivisor n :=
  fun hn => Or.elim (Classical.em (HasProperFactor n))
    (fun h => Exists.elim h (fun d hd =>
      Exists.elim (ih d (And.left (And.right hd)) (And.left hd))
        (fun p hp => Exists.intro p (And.intro (And.left hp)
          (dvdTrans p d n (And.right hp) (And.right (And.right hd)))))))
    (fun h => Exists.intro n (And.intro
      (And.intro hn (fun d hd hlt hdvd => h (Exists.intro d (And.intro hd (And.intro hlt hdvd)))))
      (dvdRefl n)))

theorem primeDivisor (n : Nat) : HasPrimeDivisor n :=
  strongInd HasPrimeDivisor primeDivisorStep n

-- Euclid's argument, with all arithmetic lemmas proved above.
theorem infinitelyManyPrimes (n : Nat) : Exists (fun p : Nat => And (Prime p) (Lt n p)) :=
  let f := factorial n
  let m := succ f
  let hm := leSucc one f (factorialPos n)
  Exists.elim (primeDivisor m hm) (fun p hp =>
    let hprime := And.left hp
    let hdiv := And.right hp
    let htwo := And.left hprime
    let contra := fun h : Le p n =>
      let hd := dvdFactorial p n htwo h
      let h1 := dvdSuccDiff p f hd hdiv
      notDvdOne p htwo h1
    let hgt := ltOfNotGe n p contra
    Exists.intro p (And.intro hprime hgt))

end Shape
