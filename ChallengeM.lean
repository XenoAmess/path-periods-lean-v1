module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace PathPeriods.One

/-- Lcm of the selected positive orders up to the inclusive bound. -/
def foldLcm (f : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => if f (n + 1) then Nat.lcm (foldLcm f n) (n + 1) else foldLcm f n

end PathPeriods.One

namespace PathPeriods.Ramanujan

open scoped ArithmeticFunction.Moebius
open Finset Polynomial

/-- The Ramanujan sum at the difference of two exponents.
The congruence expresses divisibility of the signed difference without truncating it. -/
def value (d r t : ℕ) : ℤ :=
  ∑ f ∈ d.divisors with r ≡ t [MOD f], (f : ℤ) * μ (d / f)

end PathPeriods.Ramanujan

namespace PathPeriods.IntegerTest

open Polynomial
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

/-- Use the same Pascal recursion over the integers. -/
def GZ : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | u+1, v+1 => GZ u (v+1) + X^(u+1) * GZ (u+1) v

end PathPeriods.ThreeNumerator

namespace PathPeriods.Word

open Polynomial
open scoped Classical

/-- A sign (true for plus) and its strictness bit. -/
abbrev W := List (Bool × Bool)

/-- Prepend a weak plus chain of the indicated length. -/
def prepend (a : ℕ) (w : W) : W := List.replicate a (true,false) ++ w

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

open Polynomial Word

/-- The complementary-edge recursion over the integers. -/
def PZ : ℕ → W → ℤ[X]
  | _, [] => 1
  | a, (true,b)::w => X^((a+1)*b.toNat) * PZ (a+1) w
  | a, (false,b)::w => ThreeNumerator.GZ (a+1) (w.length+1) * PZ 0 w -
      X^((a+1)*(!b).toNat) * PZ (a+1) w

end PathPeriods.WordPoly

namespace PathPeriods.WordMoments

open Polynomial hiding factor
open Word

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

open Polynomial Word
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

namespace PathPeriods.ScanProof
open Polynomial Word WordFull

variable {a d k p e : ℕ} {w : W}

theorem prefix_size (w : W) (hd : 0 < d) (ha : d ≤ a) : Word.size (signs a w) d := by sorry

theorem long_size (ha : w.length ≤ a) (hd : a < d) (h : Word.size (signs a w) d) :
    ∃ j ∈ cuts w, d+j = a+w.length+1 := by sorry

/-- A power larger than the prefix that divides D is itself an initial
interval size, since the total number of vertices is strictly below 2a. -/
theorem large_power (ha : w.length+1 < a) (hp : p.Prime) (he : 0 < e)
    (h : p^e ∣ Word.D (signs a w)) (hgt : a < p^e) :
    ∃ j ∈ cuts w, p^e+j = a+w.length+1 := by sorry

/-- A nonzero evaluation in a field gives nonvanishing over the complex
numbers at every primitive root of the same order. -/
theorem transfer {F : Type*} [Field F] {x : F} {z : ℂ} (hd : 0 < d)
    (hx : IsPrimitiveRoot x d) (hz : IsPrimitiveRoot z d) (f : ℤ[X])
    (h : (f.map (Int.castRingHom F)).eval x ≠ 0) :
    (f.map (Int.castRingHom ℂ)).eval z ≠ 0 := by sorry

/-- A modular certificate for an order, with no claim in the zero case. -/
def Cert (a : ℕ) (w : W) (d : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (x : F), IsPrimitiveRoot x d ∧
    ((WordMoments.HZ w (a+w.length+1)).map (Int.castRingHom F)).eval x ≠ 0

theorem certify (hd : 0 < d) (h : Cert a w d) (ho : 0 < WordMoments.order a w d) :
    hit a w d := by sorry

theorem small_order (hd : 0 < d) (hu : d ≤ a) (w : W) :
    0 < WordMoments.order a w d := by sorry

theorem cut_order {j : ℕ} (hj : j ∈ cuts w) (he : d+j = a+w.length+1) :
    0 < WordMoments.order a w d := by sorry

/-- One small-power test per prime, and a direct test at each larger
prime power among the cuts. This suffices even if some other orders are lost. -/
theorem screen (ha : w.length+1 < a)
    (small : ∀ p e : ℕ, p.Prime → 0 < e → p^e ≤ a → a < p^(e+1) →
      Cert a w (a / p^e * p^e))
    (large : ∀ p e : ℕ, p.Prime → 0 < e → a < p^e →
      (∃ j ∈ cuts w, p^e+j = a+w.length+1) → Cert a w (p^e)) :
    T a w = Word.D (signs a w) := by sorry

end PathPeriods.ScanProof