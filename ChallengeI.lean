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
public import Mathlib.RingTheory.Localization.FractionRing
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

namespace PathPeriods.CentreOrder

open Polynomial SingleGaussian
variable {M r K d A m h : ℕ} {z : ℂ}

theorem verifyI_at_root (hm : 0 < M) (hr : 0 < r) (hd : 2 ≤ d) (hl : r < d)
    (hk : 2*K = M*r) (hz : IsPrimitiveRoot z d)
    (he : (G M r).eval z = z^K) (hen : d ∣ M ∨ d ∣ M+r+1) :
    rootMultiplicity z (G M r - X^K) = if r+1 = d then 2 else 1 := by sorry

/-- All roots of unity, without a degree or denominator restriction on d
or any marking assumption on the monomial exponent K. -/
theorem verifyI_gaussian (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (K : ℕ) :
    rootMultiplicity z (G M r - X^K) ≤ 2 ∧
    (rootMultiplicity z (G M r - X^K) = 2 ↔
      2*K = M*r ∧ d = r+1 ∧ d ∣ M ∧ d ∣ K) := by sorry

end PathPeriods.CentreOrder

namespace PathPeriods.CyclotomicDivision

open Polynomial
variable {d : ℕ} {z : ℂ}

/-- Exactly n successful divisions with zero remainder and then a nonzero remainder. -/
def stops (d : ℕ) (p : ℚ[X]) : ℕ → Prop
  | 0 => p %ₘ cyclotomic d ℚ ≠ 0
  | n+1 => p %ₘ cyclotomic d ℚ = 0 ∧ stops d (p /ₘ cyclotomic d ℚ) n

theorem verifyI_iff_mult (hd : 0 < d) (hz : IsPrimitiveRoot z d) (p : ℚ[X])
    (hp : p.map (algebraMap ℚ ℂ) ≠ 0) (n : ℕ) :
    stops d p n ↔ rootMultiplicity z (p.map (algebraMap ℚ ℂ)) = n := by sorry

end PathPeriods.CyclotomicDivision

namespace PathPeriods.GaussianCensus

open SingleGaussian Polynomial
variable {M r d K : ℕ} {z : ℂ}

/-- Multiplicity given by the residue and centrality conditions. -/
def order (M r K d : ℕ) : ℕ :=
  if 2*K = M*r ∧ d = r+1 ∧ M%d = 0 ∧ K%d = 0 then 2
  else if r < d ∧ ((M+r)%d = r ∧ K%d = 0 ∨
      (M+r)%d = d-1 ∧ (r*(r+1)+2*K)%(2*d) = (r*d)%(2*d)) then 1
  else 0

theorem verifyI_zero_test (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) (hz : IsPrimitiveRoot z d) (K : ℕ) :
    IsRoot (G M r - X^K) z ↔ r < d ∧ ((M+r)%d = r ∧ K%d = 0 ∨
      (M+r)%d = d-1 ∧ (r*(r+1)+2*K)%(2*d) = (r*d)%(2*d)) := by sorry

theorem verifyI_exact_order (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) (hz : IsPrimitiveRoot z d) (K : ℕ) :
    rootMultiplicity z (G M r - X^K) = order M r K d := by sorry

theorem verifyI_division (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) (K : ℕ)
    (p : ℚ[X]) (hp : p.map (algebraMap ℚ ℂ) = G M r - X^K) (n : ℕ) :
    CyclotomicDivision.stops d p n ↔ order M r K d = n := by sorry

end PathPeriods.GaussianCensus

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

namespace PathPeriods.WordCut

open Polynomial hiding factor
open Word SingleGaussian

/-- Remove the Gaussian factor, keeping the signed shifted suffix. -/
def B : W → ℕ → ℂ[X]
  | [], _ => 1
  | (true,b)::w, j =>
      if j = w.length+1 then P 0 w
      else -(X^((w.length+1-j)*(!b).toNat) * B w j)
  | (false,b)::w, j => X^((w.length+1-j)*b.toNat) * B w j

/-- Suffix polynomial after restoring the Gaussian binomial. -/
def A (w : W) (j : ℕ) := G (w.length-j) j * B w j

end PathPeriods.WordCut

namespace PathPeriods.WordField

open Polynomial Word WordCut

/-- The rational function field in the indeterminate q. -/
abbrev K := FractionRing ℂ[X]

/-- Inclusion of univariate complex polynomials in their fraction field. -/
abbrev φ : ℂ[X] →+* K := algebraMap _ _

/-- The first variable regarded as a rational function. -/
def q : K := φ X

/-- Bivariate path numerator as a polynomial in its second variable. -/
def H (w : W) : Polynomial K :=
  ∑ j ∈ cuts w, C (φ (A w j)) *
    ∏ i ∈ (cuts w).erase j, (1 - X * C ((q^i)⁻¹))

end PathPeriods.WordField

namespace PathPeriods.Census

open Polynomial SingleGaussian GaussianCensus WordField Word

/-- Multiplicity at the standard primitive root. -/
def atRoot (M r K d : ℕ) :=
  rootMultiplicity (Complex.exp (2*Real.pi*Complex.I/d)) (G M r - X^K)

/-- Count successful tests in the specified four nested ranges. -/
def count (f : ℕ → ℕ → ℕ → ℕ → ℕ) (test : ℕ → Bool) :=
  ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range (i+1),
    ∑ k ∈ Finset.range ((i+1)*(j+1)+4), ∑ a ∈ Finset.range (i+1+(j+1)+3),
      (test (f (i+1) (j+1) k (a+1))).toNat

theorem verifyI_roots :
    count atRoot (fun _ => true) = 71877 ∧ count atRoot (fun t => t == 1) = 784 ∧
      count atRoot (fun t => t == 2) = 14 := by sorry

theorem verifyI_division_counts (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ M r K d, 1 ≤ M → M ≤ 12 → 1 ≤ r → r ≤ M → K ≤ M*r+3 →
      1 ≤ d → d ≤ M+r+3 → ∃ p : ℚ[X], p.map (algebraMap ℚ ℂ) = G M r - X^K ∧
        CyclotomicDivision.stops d p (f M r K d)) :
    count f (fun _ => true) = 71877 ∧ count f (fun t => t == 1) = 784 ∧
      count f (fun t => t == 2) = 14 := by sorry

theorem verifyI_termination (M r K d : ℕ) (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) :
    ∃ p : ℚ[X], p.map (algebraMap ℚ ℂ) = G M r - X^K ∧
      CyclotomicDivision.stops d p (order M r K d) := by sorry

theorem verifyI_marked :
    ∃ s l : List W, s.Nodup ∧ l.Nodup ∧ s.length = 10922 ∧ l.length = 152 ∧
      (∀ w : W, w ∈ s ↔ ∃ b v, v.length < 7 ∧ w = (false,b)::v) ∧
      (∀ w : W, w ∈ l ↔ w ∈ s ∧ ∃ t : ℤ, (H w).eval (q^t) = 0) ∧
      ∀ w ∈ s, ∀ t : ℤ, (H w).eval (q^t) = 0 →
        t = -1 ∧ rootMultiplicity (q^t) (H w) = 1 := by sorry

end PathPeriods.Census
