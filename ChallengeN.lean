module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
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

namespace PathPeriods.One

/-- Lcm of the selected positive orders up to the inclusive bound. -/
def foldLcm (f : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => if f (n + 1) then Nat.lcm (foldLcm f n) (n + 1) else foldLcm f n

end PathPeriods.One

namespace PathPeriods.Single

variable {a m r d p j : ℕ}

/-- Move 2(r+1) to the right so that the congruence is valid also at r = 0, 1. -/
def Congruence (r d : ℕ) : Prop :=
  (r + 1) * r ≡ r * d + (r + 1) * 2 [MOD 2 * d]

/-- Arithmetic test for a missing supported order. -/
def Candidate (a m d : ℕ) : Prop :=
  1 < d ∧ a + m + 2 = 2 * d ∧ d ≠ m + 1 ∧ Congruence (m % d) d

/-- This test is decidable by integer arithmetic. -/
instance (a m d : ℕ) : Decidable (Candidate a m d) := by
  unfold Candidate Congruence
  infer_instance

/-- LCM of the supported orders. -/
def D (a m : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (d ≤ a ∨ d ≤ m ∨ a + 2 ≤ d)) (a + m + 1)

/-- LCM after removal of the candidate order. -/
def T (a m : ℕ) : ℕ :=
  One.foldLcm (fun d => decide ((d ≤ a ∨ d ≤ m ∨ a + 2 ≤ d) ∧ ¬Candidate a m d))
    (a + m + 1)

end PathPeriods.Single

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

namespace PathPeriods.SingleProfile

open Polynomial
open Poles SingleGaussian
open scoped Classical
variable {a A d m : ℕ} {z : ℂ}

/-- The two residue endpoints. A is the size of the left chain. -/
def Drop (A m d : ℕ) : Prop :=
  (m/d = 0 ∨ m/d = (A+m)/d) ∧ 0 < m%d ∧
  ((A+m)%d = m%d ∨ ((A+m)%d = d-1 ∧ Single.Congruence (m%d) d))

end PathPeriods.SingleProfile

namespace PathPeriods.CyclotomicDivision

open Polynomial
variable {d : ℕ} {z : ℂ}

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Exactly n successful divisions with zero remainder and then a nonzero remainder. -/
def stops (d : ℕ) (p : ℚ[X]) : ℕ → Prop
  | 0 => p %ₘ cyclotomic d ℚ ≠ 0
  | n+1 => p %ₘ cyclotomic d ℚ = 0 ∧ stops d (p /ₘ cyclotomic d ℚ) n

end PathPeriods.CyclotomicDivision

namespace PathPeriods.ScanCounts
open Polynomial SingleGaussian Poles

/-- The residue predicate in the one-reversal check, with n total vertices. -/
def dropAt (n m d : ℕ) : Bool :=
  let r := m % d
  let u := m / d
  ((u == 0 || u == n/d) && r != 0) &&
    (n%d == r || (n%d == d-1 && ((r+1)*r)%(2*d) == (r*d+(r+1)*2)%(2*d)))

theorem drop_iff (a m d : ℕ) : dropAt (a+m+1) m d = true ↔ SingleProfile.Drop (a+1) m d := by sorry

theorem check (n m d : ℕ) (hm : 3 ≤ m) (hn : m < n) (hd : 0 < d)
    (z : ℂ) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (Q ℂ n) - rootMultiplicity z (G (n-m) m - X^(n-m)) =
      n/d - (dropAt n m d).toNat := by sorry

/-- The integer residue calculation agrees with division of the actual
rational numerator by each monic cyclotomic polynomial. -/
theorem division (a m : ℕ) (hm : 3 ≤ m) :
    ∃ p : ℚ[X], p.map (algebraMap ℚ ℂ) = G (a+1) m - X^(a+1) ∧
      ∀ d : ℕ, 0 < d → ∀ k : ℕ, CyclotomicDivision.stops d p k ↔
        k = (dropAt (a+m+1) m d).toNat := by sorry

/-- Computational presentation of sums over the first n natural numbers. -/
def addUp (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + f i) n

theorem sum_range (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ i ∈ Finset.range n, f i := by sorry

/-- Indices are n=i+4, m=j+3, d=k+2. Order one never drops. -/
def drops (N : ℕ) :=
  addUp (fun i => addUp (fun j => addUp (fun k =>
    (dropAt (i+4) (j+3) (k+2)).toNat) (i+3)) (i+1)) N

theorem coordinates :
    drops 62 = ∑ i ∈ Finset.range 62, ∑ j ∈ Finset.range (i+1),
      ∑ k ∈ Finset.range (i+3), (dropAt (i+4) (j+3) (k+2)).toNat := by sorry

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem paths :
    (∑ i ∈ Finset.range 62, (i+1)) = 1953 ∧
    (∑ i ∈ Finset.range 62, (i+1)*(i+3)) = 85281 ∧
    (∑ i ∈ Finset.range 62, (i+1)*(i+4)) = 87234 := by sorry

theorem small :
    (∑ i ∈ Finset.range 10, 2^i) = 1023 ∧
    (∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range (i+1), (i+1-j)) = 1330 := by sorry

/-- Total over the specified suffix and prefix counts, with one exception removed
at each length. No conclusion about poles is built into this arithmetic check. -/
theorem scan_total :
    (∑ i ∈ Finset.range 14, (2^(i+2)-1)*(12*(i+3)-1)) +
    (∑ i ∈ Finset.range 20, ((i+16)+(i+16)*(i+15)/2)*(12*(i+17)-1)) =
      14184328 := by sorry

theorem fallback :
    20/7*7 = 14 ∧
    dropAt 27 6 14 = true ∧ 27/14 - (dropAt 27 6 14).toNat = 0 ∧
    dropAt 27 6 7 = true ∧ 27/7 - (dropAt 27 6 7).toNat = 2 ∧
    Single.D 20 6 = Single.T 20 6 := by sorry

theorem two_examples :
    Single.D 44 8 = 3 * Single.T 44 8 ∧ Single.T 44 8 < Single.D 44 8 ∧
    Single.D 134 26 = 3 * Single.T 134 26 ∧ Single.T 134 26 < Single.D 134 26 := by sorry

theorem reductions : drops 62 = 1610 := by sorry

end PathPeriods.ScanCounts