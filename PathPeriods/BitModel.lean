module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Log
public import PathPeriods.One

@[expose] public section
noncomputable section

namespace PathPeriods.BitModel
open scoped ArithmeticFunction.Moebius
open scoped Classical

/-- Nonnegative polynomial majorants in the input length. -/
inductive Rate : (ℕ → ℕ) → Prop
  | lit (a : ℕ) : Rate (fun _ => a)
  | size : Rate (fun n => n)
  | add {p q} : Rate p → Rate q → Rate (fun n => p n + q n)
  | mul {p q} : Rate p → Rate q → Rate (fun n => p n * q n)

structure Frame where
  X : Type
  length : X → ℕ
  scalars : Set (X → ℕ)
  arrays : Set (X → ℕ → ℕ → ℤ)

variable {F G : Frame}

/-- A change of input domain only passes already available registers and arrays. -/
structure Pull (F G : Frame) (u : G.X → F.X) : Prop where
  size : ∀ x, F.length (u x) = G.length x
  var : ∀ f ∈ F.scalars, (fun x => f (u x)) ∈ G.scalars
  arr : ∀ f ∈ F.arrays, (fun x => f (u x)) ∈ G.arrays

def Small (F : Frame) (f : F.X → ℕ) :=
  ∃ p, Rate p ∧ ∀ x, f x ≤ p (F.length x)

def Width (F : Frame) (f : F.X → ℕ) :=
  ∃ p, Rate p ∧ ∀ x, f x ≤ 2^(p (F.length x))

def restrict (F : Frame) (c : F.X → Prop) : Frame where
  X := {x // c x}
  length x := F.length x.val
  scalars := (fun f x => f x.val) '' F.scalars
  arrays := (fun f x => f x.val) '' F.arrays

def span (F : Frame) (r : F.X → ℕ) : Frame where
  X := Σ x, Fin (r x)
  length x := F.length x.1
  scalars := insert (fun x => x.2.val) ((fun f x => f x.1) '' F.scalars)
  arrays := (fun f x => f x.1) '' F.arrays

abbrev Table (F : Frame) := F.X → ℕ → ℕ → ℕ → ℤ

structure Cell (F : Frame) (r w : F.X → ℕ) where
  x : F.X
  t : ℕ
  i : ℕ
  j : ℕ
  ht : t < r x
  hi : i < w x
  hj : j < w x

/-- Only the preceding layer is readable. All other addresses return zero. -/
def prev {r w : F.X → ℕ} (T : Table F) (z : Cell F r w) (i j : ℕ) : ℤ :=
  if 0 < z.t ∧ i < w z.x ∧ j < w z.x then T z.x (z.t-1) i j else 0

def layer (F : Frame) (r w : F.X → ℕ) (T : Table F) : Frame where
  X := Cell F r w
  length z := F.length z.x
  scalars := insert Cell.t (insert Cell.i (insert Cell.j ((fun f z => f z.x) '' F.scalars)))
  arrays := insert (prev T) ((fun f z => f z.x) '' F.arrays)

/-- Constant arity, binary operands. The second argument to a power and
the argument of trial factorization are separately bounded in value. -/
inductive Gate : {A B C : Type} → (A → B → C) → Prop
  | plus : Gate (fun a b : ℕ => a+b)
  | minus : Gate (fun a b : ℕ => a-b)
  | times : Gate (fun a b : ℕ => a*b)
  | quot : Gate (fun a b : ℕ => a/b)
  | rem : Gate (fun a b : ℕ => a%b)
  | plusZ : Gate (fun a b : ℤ => a+b)
  | minusZ : Gate (fun a b : ℤ => a-b)
  | timesZ : Gate (fun a b : ℤ => a*b)
  | cast : Gate (fun (a : ℕ) (_ : ℕ) => (a : ℤ))
  | nat : Gate (fun (a : ℤ) (_ : ℕ) => a.toNat)
  | lt : Gate (fun a b : ℕ => a < b)
  | eq : Gate (fun a b : ℕ => a = b)
  | ltZ : Gate (fun a b : ℤ => a < b)
  | conj : Gate (fun a b : Prop => a ∧ b)
  | disj : Gate (fun a b : Prop => a ∨ b)
  | neg : Gate (fun (a : Prop) (_ : ℕ) => ¬a)
  | log : Gate (fun (a : ℕ) (_ : ℕ) => Nat.log 2 a)

/-- Reductions of a polynomial-length vector. LCM uses the Euclidean algorithm. -/
inductive Reduce : {A B : Type} → (ℕ → (ℕ → A) → B) → Prop
  | sum : Reduce (fun r f => ∑ i ∈ Finset.range r, (f i : ℤ))
  | any : Reduce (fun r f => ∃ i < r, (f i : Prop))
  | lcm : Reduce (fun r f => One.foldLcm (fun d => decide (f (d-1) : Prop)) r)
  | last : Reduce (fun r (f : ℕ → Prop) => if r = 0 then 0 else Nat.findGreatest f (r-1))

/-- Overcharge for serial bit arithmetic, including scans, division and gcd. -/
def charge (p : ℕ → ℕ) (n : ℕ) := (p n + n + 4)^6

/-- Bit-cost calculation for uniform nested bounded loops. The last
index bounds cost and word width. No arbitrary function is an operation.
Table dimensions, indices and access to earlier stages are explicit. -/
inductive Run : (F : Frame) → {A : Type} → (F.X → A) → (ℕ → ℕ) → Prop
  | literal (F : Frame) (c : ℕ) : Run F (fun _ => c) (fun _ => c+1)
  | reg {F : Frame} {f : F.X → ℕ} {b} (h : f ∈ F.scalars) (hb : Rate b)
      (hh : ∀ x, f x ≤ 2^(b (F.length x))) : Run F f (charge b)
  | read {F : Frame} {f : F.X → ℕ → ℕ → ℤ} {i j : F.X → ℕ} {p q b} (h : f ∈ F.arrays) (hb : Rate b)
      (hh : ∀ x, (f x (i x) (j x)).natAbs ≤ 2^(b (F.length x)))
      (u : Run F i p) (v : Run F j q) : Run F (fun x => f x (i x) (j x))
        (charge (fun n => p n + q n + b n))
  | rename {F G : Frame} {u : G.X → F.X} {A : Type} {f : F.X → A} {p}
      (h : Pull F G u) (a : Run F f p) : Run G (fun x => f (u x)) p
  | op {F : Frame} {A B C : Type} {f : F.X → A} {g : F.X → B} {p q} {o : A → B → C}
      (go : Gate o) (u : Run F f p) (v : Run F g q) :
      Run F (fun x => o (f x) (g x)) (charge (fun n => p n + q n))
  | pow {F : Frame} {f : F.X → ℤ} {g : F.X → ℕ} {p q b}
      (u : Run F f p) (v : Run F g q) (hb : Rate b) (h : ∀ x, g x ≤ b (F.length x)) :
      Run F (fun x => (f x)^(g x)) (charge (fun n => (p n + q n + 1)*(b n+1)))
  | mob {F : Frame} {f : F.X → ℕ} {p b}
      (u : Run F f p) (hb : Rate b) (h : ∀ x, f x ≤ b (F.length x)) :
      Run F (fun x => μ (f x)) (charge (fun n => (p n + 1)*(b n+1)))
  | branch {F : Frame} {c : F.X → Prop} {A : Type} {f : F.X → A} {p q s}
      (test : Run F c p) (u : Run (restrict F c) (fun x => f x.val) q)
      (v : Run (restrict F (fun x => ¬c x)) (fun x => f x.val) s) :
      Run F f (fun n => p n + q n + s n + 1)
  | fold {F : Frame} {A B : Type} {o : ℕ → (ℕ → A) → B} {r : F.X → ℕ}
      {f : F.X → ℕ → A} {p q b} (g : Reduce o) (u : Run F r p)
      (hb : Rate b) (h : ∀ x, r x ≤ b (F.length x))
      (v : Run (span F r) (fun x => f x.1 x.2.val) q) :
      Run F (fun x => o (r x) (f x)) (charge (fun n => p n + (b n+1)*(q n+1)))
  | grid {F : Frame} {r w i j : F.X → ℕ} {T : Table F} {p q a b c e g h}
      (ur : Run F r p) (uw : Run F w q) (ui : Run F i a) (uj : Run F j b)
      (hc : Rate c) (rc : ∀ x, r x ≤ c (F.length x))
      (he : Rate e) (we : ∀ x, w x ≤ e (F.length x))
      (hg : Rate g) (bits : ∀ z : Cell F r w, (T z.x z.t z.i z.j).natAbs ≤ 2^(g (F.length z.x)))
      (hi : ∀ x, i x < w x) (hj : ∀ x, j x < w x) (hr : ∀ x, 0 < r x)
      (body : Run (layer F r w T) (fun z => T z.x z.t z.i z.j) h) :
      Run F (fun x => T x (r x-1) (i x) (j x))
        (charge (fun n => p n + q n + a n + b n + (c n+1)*(e n+1)^2*(g n+1)*(h n+1)))

def Fast (F : Frame) {A : Type} (f : F.X → A) := ∃ p, Run F f p

theorem Rate.pow {p} (hp : Rate p) (k : ℕ) : Rate (fun n => (p n)^k) := by
  induction k with
  | zero => simpa using Rate.lit 1
  | succ k h => simpa only [pow_succ] using h.mul hp

theorem Rate.pay {p} (hp : Rate p) : Rate (charge p) :=
  ((hp.add Rate.size).add (Rate.lit 4)).pow 6

theorem polynomial {A : Type} {f : F.X → A} {p} (h : Run F f p) : Rate p := by
  induction h with
  | literal => exact Rate.lit _
  | reg _ hb _ => exact hb.pay
  | read _ hb _ _ _ a b => exact ((a.add b).add hb).pay
  | rename _ _ a => exact a
  | op _ _ _ a b => exact (a.add b).pay
  | pow _ _ hb _ a b => exact (((a.add b).add (.lit 1)).mul (hb.add (.lit 1))).pay
  | mob _ hb _ a => exact ((a.add (.lit 1)).mul (hb.add (.lit 1))).pay
  | branch _ _ _ a b c => exact ((a.add b).add c).add (.lit 1)
  | fold _ _ hb _ _ a b => exact (a.add ((hb.add (.lit 1)).mul (b.add (.lit 1)))).pay
  | grid _ _ _ _ hc _ he _ hg _ _ _ _ _ a b c d e =>
    exact ((((a.add b).add c).add d).add ((((hc.add (.lit 1)).mul
      ((he.add (.lit 1)).pow 2)).mul (hg.add (.lit 1))).mul (e.add (.lit 1)))).pay

end PathPeriods.BitModel
