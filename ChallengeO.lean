module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace PathPeriods.SingleGaussian

open Polynomial hiding factor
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
open SingleGaussian

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Use the same Pascal recursion over the integers. -/
def GZ : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | u+1, v+1 => GZ u (v+1) + X^(u+1) * GZ (u+1) v

end PathPeriods.ThreeNumerator

namespace PathPeriods.Word

open Polynomial SingleGaussian
open scoped Classical

/-- A sign (true for plus) and its strictness bit. -/
abbrev W := List (Bool × Bool)

/-- Complementing a minus edge imposes a plus edge with flipped strictness. -/
def P : ℕ → W → ℂ[X]
  | _, [] => 1
  | a, (true,b)::w => X^((a+1)*b.toNat) * P (a+1) w
  | a, (false,b)::w => G (a+1) (w.length+1) * P 0 w -
      X^((a+1)*(!b).toNat) * P (a+1) w

/-- Complementary cut sizes. A plus sign contributes the number of vertices to its right. -/
def cuts : W → Finset ℕ
  | [] => {0}
  | (true,_)::w => insert (w.length+1) (cuts w)
  | (false,_)::w => cuts w

end PathPeriods.Word

namespace PathPeriods.WordPoly

open Polynomial Word SingleGaussian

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

namespace PathPeriods.CyclotomicDivision

open Polynomial
variable {d : ℕ} {z : ℂ}

/-- Exactly n successful divisions with zero remainder and then a nonzero remainder. -/
def stops (d : ℕ) (p : ℚ[X]) : ℕ → Prop
  | 0 => p %ₘ cyclotomic d ℚ ≠ 0
  | n+1 => p %ₘ cyclotomic d ℚ = 0 ∧ stops d (p /ₘ cyclotomic d ℚ) n

end PathPeriods.CyclotomicDivision

namespace PathPeriods.PathDivision
open Word WordMoments Polynomial

/-- Rational image of the signed cut recurrence, before denominator cancellation. -/
def numerator (a : ℕ) (w : W) := (WordPoly.PZ a w).map (Int.castRingHom ℚ)

theorem image (a : ℕ) (w : W) :
    (numerator a w).map (algebraMap ℚ ℂ) = P a w := by sorry

theorem stops (a : ℕ) (w : W) {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : IsPrimitiveRoot z d) (k : ℕ) :
    CyclotomicDivision.stops d (numerator a w) k ↔ rootMultiplicity z (P a w) = k := by sorry

/-- For each positive order the division process stops exactly once. -/
theorem unique (a : ℕ) (w : W) {d : ℕ} (hd : 0 < d) :
    ∃! k, CyclotomicDivision.stops d (numerator a w) k := by sorry

/-- Compare the independent numerator with the first surviving moment, with
truncated subtraction accounting also for orders that disappear completely. -/
theorem multiplicity (a : ℕ) (w : W) {d u r : ℕ} (hd : 0 < d) (hu : 0 < u)
    (hr : CyclotomicDivision.stops d (numerator a w) r) :
    (a+w.length+1)/d - r = u ↔
      ∃ k < min (order a w d) (HZ w (a+w.length+1)).support.card, order a w d = k + u ∧
        (∀ i < k, ¬ 0 < IntegerTest.energy (HZ w (a+w.length+1)).support
          (HZ w (a+w.length+1)).coeff id d i) ∧
        0 < IntegerTest.energy (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k := by sorry

theorem paths : (∑ i ∈ Finset.range 10, Fintype.card (Fin i → Bool)) = 1023 := by sorry

end PathPeriods.PathDivision
