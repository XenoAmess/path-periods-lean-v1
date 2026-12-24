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

namespace PathPeriods.Count

open Polynomial
open scoped Classical

/-- Lists are read right to left, so each block is weakly increasing here. -/
def box (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (Finset.range (B+1)).biUnion (fun x => (box B k).image (List.cons x))

end PathPeriods.Count

namespace PathPeriods.Geometry

open scoped Classical
variable {V : Type*} [Fintype V]

/-- Weak order-reversing labels for a finite directed graph. -/
def Cone (E : V → V → Prop) (x : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i j, E i j → x j ≤ x i

/-- Intersect the nonnegative order cone with the weight-one hyperplane. -/
def Slice (E : V → V → Prop) (x : V → ℝ) : Prop :=
  Cone E x ∧ ∑ i, x i = 1

/-- No open segment with distinct endpoints contains x. -/
def Vertex (E : V → V → Prop) (x : V → ℝ) : Prop :=
  Slice E x ∧ ∀ (y z : V → ℝ) (a b : ℝ), Slice E y → Slice E z →
    0 < a → 0 < b → a + b = 1 →
    (∀ i, x i = a * y i + b * z i) → y = z

/-- The set of strictly positive coordinates. -/
def supp (x : V → ℝ) := Finset.univ.filter (fun i => 0 < x i)

/-- Coordinates are nonnegative, so clearing means landing in the natural lattice. -/
def Clears (r : ℕ) (x : V → ℝ) : Prop := ∀ i, ∃ k : ℕ, (r : ℝ) * x i = k

end PathPeriods.Geometry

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

namespace PathPeriods.Quasi

open Polynomial Poles

/-- The j-th coefficient of a formal power series. -/
def seq (F : PowerSeries ℂ) (j : ℕ) : ℂ := PowerSeries.coeff j F

/-- Residue r is parametrized as r+j*t, with j starting at zero. -/
def HasPeriod (f : ℕ → ℂ) (t : ℕ) : Prop :=
  0 < t ∧ ∃ p : ℕ → ℂ[X], ∀ r < t, ∀ j : ℕ, f (r + j * t) = eval (j : ℂ) (p r)

end PathPeriods.Quasi

namespace PathPeriods.Reverse

open Geometry Quasi
open scoped Classical

/-- Vertices of a path with one more vertex than signs. -/
abbrev V (ss : List Bool) := Fin (ss.length+1)

/-- Directed cover edges. A plus points from the left endpoint to the right. -/
def edge (ss : List Bool) (i j : V ss) : Prop :=
  (i.val+1 = j.val ∧ ss[i.val]? = some true) ∨
  (j.val+1 = i.val ∧ ss[j.val]? = some false)

/-- Scaling by d makes every vertex of the weight-one slice integral. -/
def ClearsAll (ss : List Bool) (d : ℕ) :=
  ∀ x : V ss → ℝ, Vertex (edge ss) x → Clears d x

end PathPeriods.Reverse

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

open Polynomial Quasi Poles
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

/-- A label list has one entry per vertex and satisfies all marked inequalities. -/
def Fits : W → List ℕ → Prop
  | [], [_] => True
  | (s,b) :: w, x :: y :: ys =>
      (if s then y+b.toNat ≤ x else x+b.toNat ≤ y) ∧ Fits w (y :: ys)
  | _, _ => False

/-- Attach false to each sign so every inequality is weak. -/
def weak (w : List Bool) : W := w.map (fun s => (s,false))

/-- Prepend a weak plus chain of the indicated length. -/
def prepend (a : ℕ) (w : W) : W := List.replicate a (true,false) ++ w

/-- All admissible label lists of total weight N. -/
def labels (w : W) (N : ℕ) :=
  (Count.box N (w.length+1)).filter (fun xs => Fits w xs ∧ xs.sum = N)

/-- Ordinary generating function of the marked counts, including weight zero. -/
def F (a : ℕ) (w : W) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => ((labels (prepend a w) N).card : ℂ))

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

namespace PathPeriods.WordVector

open scoped Classical
open Reverse

/-- Either orientation of an edge uses the strictness bit at its left endpoint. -/
def marks (w : Word.W) (i j : V (w.map Prod.fst)) : Bool :=
  (w[min i.val j.val]?.map Prod.snd).getD false

end PathPeriods.WordVector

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

namespace PathPeriods.WordGeometry

open Geometry Reverse

theorem verify_size_iff_vertex (s : List Bool) (k : ℕ) :
    Word.size s k ↔ ∃ x : V s → ℝ, Vertex (edge s) x ∧ (supp x).card = k := by sorry

theorem verify_clears (s : List Bool) (t : ℕ) : Reverse.ClearsAll s t ↔ Word.D s ∣ t := by sorry

end PathPeriods.WordGeometry

namespace PathPeriods.WordFull

open Polynomial Poles Quasi Word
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

theorem verify_pole_iff {a : ℕ} {w : W} {d : ℕ} {z : ℂ} (hd : 0 < d)
    (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (P a w) < rootMultiplicity z (Q ℂ (a+w.length+1)) ↔ hit a w d := by sorry

theorem verify_period_iff (a : ℕ) (w : W) (t : ℕ) :
    HasPeriod (seq (F a w)) t ↔ 0 < t ∧ T a w ∣ t := by sorry

theorem verify_supported {a : ℕ} {w : W} {d : ℕ} (hd : 0 < d) (h : hit a w d) :
    ∃ j, Word.size (signs a w) j ∧ d ∣ j := by sorry

theorem verify_T_dvd_D (a : ℕ) (w : W) : T a w ∣ D (signs a w) := by sorry

/-- A maximal prime power must disappear at every candidate multiple. -/
def Lost (a : ℕ) (w : W) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
    ∀ d, 0 < d → d ≤ a+w.length+1 → p^(D (signs a w)).factorization p ∣ d →
      ¬ hit a w d

theorem verify_collapse_iff (a : ℕ) (w : W) : T a w < D (signs a w) ↔ Lost a w := by sorry

/-- The same input fixes the closed slice and all marked counts. -/
def Solves (s : List Bool) (f : ℕ → ℂ) (a : ℕ) (w : W) : Prop :=
  (0 < D s ∧ ∀ d, Reverse.ClearsAll s d ↔ D s ∣ d) ∧
  (∀ t, HasPeriod f t ↔ 0 < t ∧ T a w ∣ t) ∧
  HasPeriod f (T a w) ∧ (∀ t, HasPeriod f t → T a w ≤ t) ∧
  T a w ∣ D s ∧ ((∃ t, HasPeriod f t ∧ t < D s) ↔ Lost a w)

end PathPeriods.WordFull

namespace PathPeriods.WordValuation

open Polynomial Poles Word WordFull
open scoped Classical
open WordMoments IntegerTest

/-- Orders that survive numerator cancellation. -/
def orders (a : ℕ) (w : W) : Finset ℕ :=
  (Finset.Icc 1 (a+w.length+1)).filter (hit a w)

/-- The p-adic valuation of the minimum period is the maximum over the hit orders. -/
theorem verify_valuation (a : ℕ) (w : W) {p : ℕ} (hp : Nat.Prime p) :
    (T a w).factorization p = (orders a w).sup (fun d => d.factorization p) := by sorry

/-- After collecting equal exponents, the integer test needs only the supported
multiples of the candidate maximal prime power. -/
theorem verify_collapse_iff_zero (a : ℕ) (w : W) :
    T a w < D (signs a w) ↔ ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
      ∀ d, (∃ j, Word.size (signs a w) j ∧ d ∣ j) →
        p^(D (signs a w)).factorization p ∣ d →
        ∀ k < min (WordMoments.order a w d) (HZ w (a+w.length+1)).support.card,
          energy (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k = 0 := by sorry

end PathPeriods.WordValuation

namespace PathPeriods.WordArray

open Polynomial Word WordMoments

/-- Use Z = q^(-m)Y. This makes the first exponents nonnegative. -/
def shifted (w : W) : Polynomial ℤ[X] :=
  ∑ j ∈ cuts w, C (ThreeNumerator.GZ (w.length-j) j * BZ w j) *
    ∏ i ∈ (cuts w).erase j, (1 - C (X^(w.length-i)) * X)

/-- A pair of nonnegative exponents, first in the shift variable and then in q. -/
abbrev Index := Σ _ : ℕ, ℕ

/-- All occupied exponent pairs of a bivariate integer polynomial. -/
def cells (P : Polynomial ℤ[X]) : Finset Index :=
  P.support.sigma (fun j => (P.coeff j).support)

end PathPeriods.WordArray

namespace PathPeriods.WordSub

open Word Polynomial

/-- Give each mark in the list the same underlying sign. -/
def block (b : Bool) (u : List Bool) : W := u.map (fun e => (b,e))

/-- Number of strict edges in a list of marks. -/
def mass (u : List Bool) : ℕ := (u.map Bool.toNat).sum

/-- One minus and one plus with identical marks, followed by arbitrary marked minuses. -/
def InFirst (w : W) : Prop :=
  ∃ (b : Bool) (u : List Bool), w = (false,b)::(true,b)::block false u

/-- A minus followed by pluses, with half the marks strict after flipping the first bit. -/
def InSecond (w : W) : Prop :=
  ∃ (b : Bool) (u : List Bool), w = (false,b)::block true u ∧
    2 * ((!b).toNat + mass u) = u.length+1

end PathPeriods.WordSub

namespace PathPeriods.Inversions

/-- Positions occupied by plus signs. -/
def plus : List Bool → List Nat
  | [] => []
  | true :: v => 0 :: (plus v).map Nat.succ
  | false :: v => (plus v).map Nat.succ

/-- Shift both positions by one to allow for a new initial sign. -/
def step (p : Nat × Nat) := (p.1 + 1, p.2 + 1)

/-- Pair the initial position with the successor of j. -/
def first (j : Nat) := (0, j+1)

/-- Each pair consists of a minus position and a strictly later plus position. -/
def pairs : List Bool → List (Nat × Nat)
  | [] => []
  | true :: v => (pairs v).map step
  | false :: v => (plus v).map first ++ (pairs v).map step

/-- Number of ordered minus-before-plus pairs. -/
def I (w : List Bool) : Nat := (pairs w).length

/-- Exactly one minus-before-plus pair, allowing empty initial and final runs. -/
theorem verify_I_one_iff (w : List Bool) :
    I w = 1 ↔ ∃ a k, w = List.replicate a true ++ false :: true :: List.replicate k false := by sorry

end PathPeriods.Inversions

namespace PathPeriods.WordAllOrders

open Polynomial Word WordArray WordFull WordSub

/-- The original array counts terms before equal exponents are collected. -/
def h (w : W) := (cells (shifted w)).card

end PathPeriods.WordAllOrders

namespace PathPeriods.WordFar

open Polynomial Word WordFull WordSub SingleGaussian

/-- All marked, nonexceptional suffixes. -/
theorem verify_stable (b : Bool) (v : W) (a : ℕ)
    (ha : 6*(v.length+1)^2 ≤ a)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v))) :
    T a ((false,b)::v) = D (signs a ((false,b)::v)) := by sorry

theorem verify_marked (b : Bool) (v : W) (a : ℕ)
    (ha : 6*(v.length+1)^2 ≤ a)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v))) (t : ℕ) :
    Quasi.HasPeriod (Quasi.seq (F a ((false,b)::v))) t ↔
      0 < t ∧ D (signs a ((false,b)::v)) ∣ t := by sorry

theorem verify_weak_case (v : List Bool) (a : ℕ)
    (ha : 6*(v.length+1)^2 ≤ a) (hw : Inversions.I (false::v) ≠ 1) (t : ℕ) :
    Quasi.HasPeriod (Quasi.seq (F a (Word.weak (false::v)))) t ↔
      0 < t ∧ D (signs a (Word.weak (false::v))) ∣ t := by sorry

/-- The stronger all-orders assertion at its own threshold. -/
theorem verify_retain (b : Bool) (v : W) (a d : ℕ)
    (ha : 8*WordAllOrders.h ((false,b)::v)*(v.length+1)^4 ≤ a)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)))
    (hs : ∃ j, Word.size (signs a ((false,b)::v)) j ∧ d ∣ j) :
    WordFull.hit a ((false,b)::v) d := by sorry

end PathPeriods.WordFar

namespace PathPeriods.WordRatio

open Word WordFull
open scoped Classical

/-- Only supported orders contribute to the comparison. -/
def Missing (a : ℕ) (w : W) (d : ℕ) : Prop :=
  (∃ j, Word.size (signs a w) j ∧ d ∣ j) ∧ ¬ hit a w d

end PathPeriods.WordRatio

namespace PathPeriods.WordClassification

open Word WordFull WordRatio WordSub

/-- Collapse along infinitely many chain lengths, for the fixed marked suffix. -/
def Persistent (w : W) : Prop :=
  ∀ N : ℕ, ∃ a : ℕ, N ≤ a ∧ T a w < D (signs a w)

/-- No finite upper bound on the integer ratios for this suffix. -/
def Unbounded (w : W) : Prop :=
  ∀ B : ℕ, ∃ a : ℕ, B < D (signs a w) / T a w

/-- The arithmetic conclusion in the exceptional case, with its own threshold. -/
def ExceptionalRange (w : W) : Prop :=
  ∀ a : ℕ, 2*(w.length+1) ≤ a →
    (∀ d, Missing a w d ↔ Odd (a+w.length+1) ∧ d = (a+w.length+2)/2) ∧
    (∀ p i : ℕ, Nat.Prime p → 0 < i → a+w.length+1 = 2*p^i-1 →
      D (signs a w) / T a w = p) ∧
    ((¬ ∃ p i : ℕ, Nat.Prime p ∧ 0 < i ∧ a+w.length+1 = 2*p^i-1) →
      D (signs a w) / T a w = 1)

/-- The two assertions about nonexceptional paths use different bounds. -/
def StableRange (w : W) : Prop :=
  (∀ a, 6*w.length^2 ≤ a → T a w = D (signs a w)) ∧
  (∀ a, 8*WordAllOrders.h w*w.length^4 ≤ a → ∀ d, ¬ Missing a w d)

/-- E will be either the two marked families or the single inversion condition. -/
structure Result (w : W) (E : Prop) : Prop where
  counts : ∀ a, Solves (signs a w) (Quasi.seq (F a w)) a w
  exceptional : E → ExceptionalRange w
  stable : ¬ E → StableRange w
  persistent : Persistent w ↔ E
  unbounded : Unbounded w ↔ E

theorem verify_shape (v : List Bool) :
    Inversions.I (false::v) = 1 ↔ ∃ k, v = true :: List.replicate k false := by sorry

/-- Theorem 1.2 with a weak prefix and arbitrary strictness on the suffix. -/
theorem verify_marked (b : Bool) (v : W) :
    Result ((false,b)::v) (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)) := by sorry

/-- Theorem 1.1 with the one-inversion criterion. -/
theorem verify_weak_case (v : List Bool) :
    Result (Word.weak (false::v)) (Inversions.I (false::v) = 1) := by sorry

end PathPeriods.WordClassification

namespace PathPeriods.WordDimension

open Geometry Reverse Module

/-- Directions of the unit slice are differences of equally weighted labels. -/
def slice (s : List Bool) : Set (V s → ℝ) := {x | Slice (edge s) x}

theorem verify_dimension (s : List Bool) :
    finrank ℝ (vectorSpan ℝ (slice s)) = s.length := by sorry

end PathPeriods.WordDimension

namespace PathPeriods.WordVertices

open Geometry Reverse WordGeometry

theorem verify_count (s : List Bool) :
    Nat.card {x : V s → ℝ // Vertex (edge s) x} = s.length + 1 + Inversions.I s := by sorry

end PathPeriods.WordVertices

namespace PathPeriods.WordSlice

open Geometry Reverse WordDimension WordClassification Module

/-- A d-simplex has d+1 vertices. The geometric condition uses one more. -/
def oneExtra (s : List Bool) : Prop :=
  Nat.card {x : V s → ℝ // Vertex (edge s) x} =
    finrank ℝ (vectorSpan ℝ (slice s)) + 2

theorem verify_extra_iff (s : List Bool) : oneExtra s ↔ Inversions.I s = 1 := by sorry

theorem verify_shape (s : List Bool) :
    oneExtra s ↔ ∃ a k, s = List.replicate a true ++ false :: true :: List.replicate k false := by sorry

/-- For any sample prefix length, the geometry detects persistence over all lengths. -/
theorem verify_geometric (v : List Bool) (a : ℕ) :
    Persistent (Word.weak (false::v)) ↔ oneExtra (List.replicate a true ++ false::v) := by sorry

theorem verify_ratios (v : List Bool) (a : ℕ) :
    Unbounded (Word.weak (false::v)) ↔ oneExtra (List.replicate a true ++ false::v) := by sorry

end PathPeriods.WordSlice

namespace PathPeriods.WordLattice

open Geometry Reverse Word WordFull
open scoped Classical

/-- The transitive-closure version of the closed weight-one slice. -/
def poly (s : List Bool) : Set (V s → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∀ i j, Relation.TransGen (edge s) i j → x j ≤ x i}

theorem verify_poly_eq (s : List Bool) : poly s = WordDimension.slice s := by sorry

/-- Multiply every point of the closed slice by N. -/
def dilate (s : List Bool) (N : ℕ) : Set (V s → ℝ) :=
  (fun x => (N : ℝ) • x) '' poly s

/-- This includes dilation by zero, which cannot be checked by dividing by N. -/
theorem verify_mem_dilate (s : List Bool) (N : ℕ) (x : V s → ℝ) :
    x ∈ dilate s N ↔ Cone (edge s) x ∧ ∑ i, x i = (N : ℝ) := by sorry

/-- Strict edges are imposed on integral points after dilation. -/
def points (s : List Bool) (σ : V s → V s → Bool) (N : ℕ) :=
  {z : V s → ℤ // (fun i => (z i : ℝ)) ∈ dilate s N ∧
    ∀ i j, edge s i j → σ i j = true → z j < z i}

/-- Count integral points in the dilated slice after imposing the strict edges. -/
def count (a : ℕ) (w : W) (N : ℕ) :=
  Nat.card (points ((prepend a w).map Prod.fst) (WordVector.marks (prepend a w)) N)

theorem verify_counts (a : ℕ) (w : W) :
    (fun N => (count a w N : ℂ)) = Quasi.seq (Word.F a w) := by sorry

theorem verify_period (a : ℕ) (w : W) (t : ℕ) :
    Quasi.HasPeriod (fun N => (count a w N : ℂ)) t ↔ 0 < t ∧ T a w ∣ t := by sorry

/-- The ordinary Ehrhart count uses the unmarked dilated slice alone. -/
def ehrhart (s : List Bool) (N : ℕ) :=
  Nat.card {z : V s → ℤ // (fun i => (z i : ℝ)) ∈ dilate s N}

theorem verify_weak_count (a : ℕ) (s : List Bool) (N : ℕ) :
    count a (Word.weak s) N = ehrhart (List.replicate a true ++ s) N := by sorry

theorem verify_ehrhart_period (a : ℕ) (s : List Bool) (t : ℕ) :
    Quasi.HasPeriod (fun N => (ehrhart (List.replicate a true ++ s) N : ℂ)) t ↔
      0 < t ∧ T a (Word.weak s) ∣ t := by sorry

end PathPeriods.WordLattice
