module

public import Mathlib.Data.Nat.Log

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace PathPeriods.One


-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Lcm of the selected positive orders up to the inclusive bound. -/
def foldLcm (f : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => if f (n + 1) then Nat.lcm (foldLcm f n) (n + 1) else foldLcm f n

end PathPeriods.One


namespace PathPeriods.Poles

open Polynomial
variable {K : Type*} [Field K] {d : ℕ} {ζ : K}

/-- One factor of the product Q. -/
def factor (K : Type*) [Field K] (j : ℕ) : K[X] := 1 - X ^ j

/-- The first r factors, indexed from 1. -/
def Q (K : Type*) [Field K] (r : ℕ) : K[X] :=
  ∏ j ∈ Finset.range r, factor K (j + 1)

end PathPeriods.Poles

namespace PathPeriods.SingleGaussian

open Polynomial hiding factor
open Poles
open scoped ComplexConjugate

/-- The Gaussian binomial with rectangle sides given by the two arguments. -/
def G : ℕ → ℕ → ℂ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, m+1 => G a (m+1) + X^(a+1) * G (a+1) m

end PathPeriods.SingleGaussian

namespace PathPeriods.Ramanujan

open scoped ArithmeticFunction.Moebius
open Finset Polynomial

/-- The Ramanujan sum at the difference of two exponents.
The congruence expresses divisibility of the signed difference without truncating it. -/
def value (d r t : ℕ) : ℤ :=
  ∑ f ∈ d.divisors with r ≡ t [MOD f], (f : ℤ) * μ (d / f)

end PathPeriods.Ramanujan

namespace PathPeriods.IntegerTest

open Polynomial Poles
variable {ι : Type*} (s : Finset ι) (w : ι → ℤ) (e : ι → ℕ)

/-- Fold an Euler moment by the residues of its exponents. -/
def moment (d k r : ℕ) : ℤ :=
  ∑ i ∈ s with e i % d = r, w i * (e i : ℤ)^k

/-- An integer quadratic form. Only the proof uses complex roots. -/
def energy (d k : ℕ) : ℤ :=
  ∑ r ∈ Finset.range d, ∑ t ∈ Finset.range d,
    moment s w e d k r * moment s w e d k t * Ramanujan.value d r t

end PathPeriods.IntegerTest

namespace PathPeriods.ThreeNumerator

open Polynomial hiding factor
open Poles SingleGaussian

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Use the same Pascal recursion over the integers. -/
def GZ : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | u+1, v+1 => GZ u (v+1) + X^(u+1) * GZ (u+1) v

end PathPeriods.ThreeNumerator

namespace PathPeriods.Word

open Polynomial SingleGaussian Poles
open scoped Classical

/-- A sign (true for plus) and its strictness bit. -/
abbrev W := List (Bool × Bool)

/-- Attach false to each sign so every inequality is weak. -/
def weak (w : List Bool) : W := w.map (fun s => (s,false))

/-- Prepend a weak plus chain of the indicated length. -/
def prepend (a : ℕ) (w : W) : W := List.replicate a (true,false) ++ w

/-- Complementing a minus edge imposes a plus edge with flipped strictness. -/
def P : ℕ → W → ℂ[X]
  | _, [] => 1
  | a, (true,b)::w => X^((a+1)*b.toNat) * P (a+1) w
  | a, (false,b)::w => G (a+1) (w.length+1) * P 0 w -
      X^((a+1)*(!b).toNat) * P (a+1) w

/-- An interval of d vertices with no incoming edge exists. -/
def size (s : List Bool) (d : ℕ) :=
  ∃ l r : ℕ, l ≤ r ∧ r ≤ s.length ∧
    (l = 0 ∨ s[l-1]? = some false) ∧
    (r = s.length ∨ s[r]? = some true) ∧ r+1-l = d

/-- Least common multiple of the connected ideal sizes. -/
def D (s : List Bool) : ℕ :=
  One.foldLcm (fun d => decide (size s d)) (s.length+1)

/-- Complementary cut sizes. A plus sign contributes the number of vertices to its right. -/
def cuts : W → Finset ℕ
  | [] => {0}
  | (true,_)::w => insert (w.length+1) (cuts w)
  | (false,_)::w => cuts w

end PathPeriods.Word

namespace PathPeriods.WordPoly

open Polynomial Word Poles SingleGaussian

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- The complementary-edge recursion over the integers. -/
def PZ : ℕ → W → ℤ[X]
  | _, [] => 1
  | a, (true,b)::w => X^((a+1)*b.toNat) * PZ (a+1) w
  | a, (false,b)::w => ThreeNumerator.GZ (a+1) (w.length+1) * PZ 0 w -
      X^((a+1)*(!b).toNat) * PZ (a+1) w

end PathPeriods.WordPoly

namespace PathPeriods.WordMoments

open Polynomial hiding factor
open Word Poles

/-- The signed suffix over the integers, including the strictness shifts. -/
def BZ : W → ℕ → ℤ[X]
  | [], _ => 1
  | (true,b)::w, j =>
      if j = w.length+1 then WordPoly.PZ 0 w
      else -(X^((w.length+1-j)*(!b).toNat) * BZ w j)
  | (false,b)::w, j => X^((w.length+1-j)*b.toNat) * BZ w j

/-- Clear all complementary cuts except the chosen cut in each summand. -/
def HZ (w : W) (n : ℕ) : ℤ[X] :=
  ∑ j ∈ cuts w, ThreeNumerator.GZ (w.length-j) j * BZ w j *
    ∏ i ∈ (cuts w).erase j, (1 - X^(n-i))

/-- Each complementary cut contributes a simple zero just when its exponent
is divisible by the order of the primitive root. -/
def order (a : ℕ) (w : W) (d : ℕ) :=
  a/d + w.length/d + ((cuts w).filter (fun j => d ∣ a+w.length+1-j)).card

end PathPeriods.WordMoments

namespace PathPeriods.WordFull

open Polynomial Poles Word
open scoped Classical

/-- Erase the strictness bits after extending the path. -/
def signs (a : ℕ) (w : W) := (prepend a w).map Prod.fst

/-- A folded Euler moment has positive energy before the denominator order is exhausted. -/
def hit (a : ℕ) (w : W) (d : ℕ) : Prop :=
  ∃ k < min (WordMoments.order a w d) (WordMoments.HZ w (a+w.length+1)).support.card,
    0 < IntegerTest.energy (WordMoments.HZ w (a+w.length+1)).support
      (WordMoments.HZ w (a+w.length+1)).coeff id d k

/-- Least common multiple of the positive orders detected by the energy test. -/
def T (a : ℕ) (w : W) := One.foldLcm (fun d => decide (hit a w d)) (a+w.length+1)

end PathPeriods.WordFull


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




open Word

structure Input where
  a : ℕ
  v : List Bool

def suffix (x : Input) := false :: x.v
def m (x : Input) := (suffix x).length
def length (x : Input) := m x + Nat.log 2 (x.a+2)
def signBit (x : Input) (j _ : ℕ) : ℤ := if (suffix x)[j]? = some true then 1 else 0

def data : Frame where
  X := Input
  length := length
  scalars := {Input.a,m}
  arrays := {signBit}

def ratio (x : Input) :=
  D (WordFull.signs x.a (weak (suffix x))) / WordFull.T x.a (weak (suffix x))

/-- A uniform reduction with one Boolean answer and a polynomial bit budget
for both the queried integer and the alternative output. -/
theorem verifyR_reduction :
    ∃ (q b : Input → ℕ) (p : ℕ → ℕ), Rate p ∧
      (∃ u v, Run data q u ∧ Run data b v ∧ ∀ n, u n + v n ≤ p n) ∧
      Width data q ∧ Width data b ∧
      ∀ test : ℕ → Bool, (∀ d, test d = true ↔ d.Prime) → ∀ x : Input,
        ratio x = if test (q x) then q x else b x := by sorry

end PathPeriods.BitModel
