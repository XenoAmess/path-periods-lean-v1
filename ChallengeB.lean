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

/-- A lower ideal, closed under taking predecessors along edges. -/
def Ideal (E : V → V → Prop) (I : Finset V) : Prop :=
  ∀ i j, E i j → j ∈ I → i ∈ I

/-- Every cut of the induced graph with no crossing edge is trivial. -/
def Connected (E : V → V → Prop) (I : Finset V) : Prop :=
  ∀ P : V → Prop, (∀ i j, E i j → i ∈ I → j ∈ I → (P i ↔ P j)) →
    ∀ i ∈ I, ∀ j ∈ I, P i → P j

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
variable {t k : ℕ} {A B : ℂ[X]} {F : PowerSeries ℂ}

/-- The j-th coefficient of a formal power series. -/
def seq (F : PowerSeries ℂ) (j : ℕ) : ℂ := PowerSeries.coeff j F

/-- Residue r is parametrized as r+j*t, with j starting at zero. -/
def HasPeriod (f : ℕ → ℂ) (t : ℕ) : Prop :=
  0 < t ∧ ∃ p : ℕ → ℂ[X], ∀ r < t, ∀ j : ℕ, f (r + j * t) = eval (j : ℂ) (p r)

/-- The progression parametrization is equivalent to polynomial constituents
in the original variable, indexed by the least nonnegative residue. -/
theorem verifyB_residue_iff {f : ℕ → ℂ} (ht : 0 < t) :
    HasPeriod f t ↔ ∃ P : ℕ → ℂ[X], ∀ n : ℕ, f n = eval (n : ℂ) (P (n % t)) := by sorry

end PathPeriods.Quasi

namespace PathPeriods.Reverse

open Geometry Quasi
open scoped Classical

/-- Change every direction, keeping the order of the edges fixed. -/
def dual (ss : List Bool) := ss.map Bool.not

/-- Change the order of the vertices, hence also the reading of every sign. -/
def flip (ss : List Bool) := dual ss.reverse

theorem verifyB_flip_involutive (ss : List Bool) : flip (flip ss) = ss := by sorry

theorem verifyB_flip_prepend (a : ℕ) (ss : List Bool) :
    flip (List.replicate a true ++ ss) = flip ss ++ List.replicate a false := by sorry

/-- Vertices of a path with one more vertex than signs. -/
abbrev V (ss : List Bool) := Fin (ss.length+1)

/-- Directed cover edges. A plus points from the left endpoint to the right. -/
def edge (ss : List Bool) (i j : V ss) : Prop :=
  (i.val+1 = j.val ∧ ss[i.val]? = some true) ∨
  (j.val+1 = i.val ∧ ss[j.val]? = some false)

/-- Scaling by d makes every vertex of the weight-one slice integral. -/
def ClearsAll (ss : List Bool) (d : ℕ) :=
  ∀ x : V ss → ℝ, Vertex (edge ss) x → Clears d x

theorem verifyB_clears_iff (ss : List Bool) (d : ℕ) :
    ClearsAll (flip ss) d ↔ ClearsAll ss d := by sorry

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

namespace PathPeriods.WordGeometry

open Geometry Reverse
variable {s : List Bool} {l r k : ℕ}

/-- A closed interval of vertices in the zero-based coordinates of the sign list. -/
def segment (s : List Bool) (l r : ℕ) : Finset (V s) :=
  Finset.univ.filter (fun i => l ≤ i.val ∧ i.val ≤ r)

/-- An interval is an ideal exactly when each existing boundary edge points out. -/
theorem verifyB_segment_ideal (hlr : l ≤ r) (hr : r ≤ s.length) :
    Ideal (edge s) (segment s l r) ↔
      (l = 0 ∨ s[l-1]? = some false) ∧ (r = s.length ∨ s[r]? = some true) := by sorry

theorem verifyB_connected_segment (hlr : l ≤ r) (hr : r ≤ s.length) :
    Connected (edge s) (segment s l r) := by sorry

theorem verifyB_exists_segment {I : Finset (V s)} (hne : I.Nonempty)
    (hc : Connected (edge s) I) :
    ∃ l r, l ≤ r ∧ r ≤ s.length ∧ I = segment s l r := by sorry

theorem verifyB_size_iff (s : List Bool) (k : ℕ) :
    Word.size s k ↔ ∃ I : Finset (V s),
      I.Nonempty ∧ Ideal (edge s) I ∧ Connected (edge s) I ∧ I.card = k := by sorry

theorem verifyB_size_iff_vertex (s : List Bool) (k : ℕ) :
    Word.size s k ↔ ∃ x : V s → ℝ, Vertex (edge s) x ∧ (supp x).card = k := by sorry

theorem verifyB_D_dvd_iff (s : List Bool) (t : ℕ) :
    Word.D s ∣ t ↔ ∀ k, Word.size s k → k ∣ t := by sorry

theorem verifyB_clears (s : List Bool) (t : ℕ) : Reverse.ClearsAll s t ↔ Word.D s ∣ t := by sorry

theorem verifyB_D_flip (s : List Bool) : Word.D (Reverse.flip s) = Word.D s := by sorry

end PathPeriods.WordGeometry

namespace PathPeriods.IdealCount

open scoped Classical
open Geometry Polynomial
variable {V : Type} [Fintype V]

/-- An edge with σ i j = true is strict. Values outside I are set to zero.
Only inequalities between members of I are imposed. -/
def Fits (E : V → V → Prop) (σ : V → V → Bool) (I : Finset V) (x : V → ℕ) : Prop :=
  (∀ i, i ∉ I → x i = 0) ∧
  ∀ i j, E i j → i ∈ I → j ∈ I → x j + (σ i j).toNat ≤ x i

end PathPeriods.IdealCount

namespace PathPeriods.WordPoly

open Polynomial Word Poles SingleGaussian

theorem verifyB_proper (a : ℕ) (w : W) :
    (P a w).natDegree < (Q ℂ (a+w.length+1)).natDegree := by sorry

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- The complementary-edge recursion over the integers. -/
def PZ : ℕ → W → ℤ[X]
  | _, [] => 1
  | a, (true,b)::w => X^((a+1)*b.toNat) * PZ (a+1) w
  | a, (false,b)::w => ThreeNumerator.GZ (a+1) (w.length+1) * PZ 0 w -
      X^((a+1)*(!b).toNat) * PZ (a+1) w

end PathPeriods.WordPoly

namespace PathPeriods.WordCut

open Polynomial hiding factor
open Poles Word SingleGaussian

/-- Remove the Gaussian factor, keeping the signed shifted suffix. -/
def B : W → ℕ → ℂ[X]
  | [], _ => 1
  | (true,b)::w, j =>
      if j = w.length+1 then P 0 w
      else -(X^((w.length+1-j)*(!b).toNat) * B w j)
  | (false,b)::w, j => X^((w.length+1-j)*b.toNat) * B w j

/-- Suffix polynomial after restoring the Gaussian binomial. -/
def A (w : W) (j : ℕ) := G (w.length-j) j * B w j

/-- Product of denominator factors at the indicated complementary cuts. -/
def R (n : ℕ) (s : Finset ℕ) := ∏ i ∈ s, factor ℂ (n-i)

/-- Numerator specialized at the total number of vertices. -/
def H (w : W) (n : ℕ) := ∑ j ∈ cuts w, A w j * R n ((cuts w).erase j)

/-- Denominator separating the prefix, suffix and crossing intervals. -/
def den (a : ℕ) (w : W) := Q ℂ a * Q ℂ w.length * R (a+w.length+1) (cuts w)

end PathPeriods.WordCut

namespace PathPeriods.WordVector

open scoped Classical
open Reverse

/-- Either orientation of an edge uses the strictness bit at its left endpoint. -/
def marks (w : Word.W) (i j : V (w.map Prod.fst)) : Bool :=
  (w[min i.val j.val]?.map Prod.snd).getD false

end PathPeriods.WordVector

namespace PathPeriods.WordSeries

open Polynomial Word Poles SingleGaussian

/-- Clear the generating series for every marked path, including an
arbitrary weak initial chain, starting at coefficient zero. -/
theorem verifyB_series (a : ℕ) (w : W) :
    F a w * (Q ℂ (a+w.length+1) : PowerSeries ℂ) = (P a w : PowerSeries ℂ) := by sorry

end PathPeriods.WordSeries

namespace PathPeriods.WordExpansion

open Polynomial hiding factor
open Poles Word WordCut SingleGaussian

/-- The cut expansion with both denominators cleared in the polynomial ring. -/
theorem verifyB_expand (a : ℕ) (w : Word.W) :
    Word.P a w * WordCut.den a w = WordCut.H w (a+w.length+1) * Poles.Q ℂ (a+w.length+1) := by sorry

end PathPeriods.WordExpansion

namespace PathPeriods.WordMoments

open Polynomial hiding factor
open Word Poles

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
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

theorem verifyB_den_ne_zero (a : ℕ) (w : W) : WordCut.den a w ≠ 0 := by sorry

end PathPeriods.WordMoments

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

theorem verifyB_T_pos (a : ℕ) (w : W) : 0 < T a w := by sorry

theorem verifyB_pole_iff {a : ℕ} {w : W} {d : ℕ} {z : ℂ} (hd : 0 < d)
    (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (P a w) < rootMultiplicity z (Q ℂ (a+w.length+1)) ↔ hit a w d := by sorry

theorem verifyB_period_iff (a : ℕ) (w : W) (t : ℕ) :
    HasPeriod (seq (F a w)) t ↔ 0 < t ∧ T a w ∣ t := by sorry

theorem verifyB_supported {a : ℕ} {w : W} {d : ℕ} (hd : 0 < d) (h : hit a w d) :
    ∃ j, Word.size (signs a w) j ∧ d ∣ j := by sorry

theorem verifyB_T_dvd_D (a : ℕ) (w : W) : T a w ∣ D (signs a w) := by sorry

/-- A maximal prime power must disappear at every candidate multiple. -/
def Lost (a : ℕ) (w : W) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
    ∀ d, 0 < d → d ≤ a+w.length+1 → p^(D (signs a w)).factorization p ∣ d →
      ¬ hit a w d

theorem verifyB_collapse_iff (a : ℕ) (w : W) : T a w < D (signs a w) ↔ Lost a w := by sorry

end PathPeriods.WordFull

namespace PathPeriods.WordValuation

open Polynomial Poles Word WordFull
open scoped Classical
open WordMoments IntegerTest

/-- Orders that survive numerator cancellation. -/
def orders (a : ℕ) (w : W) : Finset ℕ :=
  (Finset.Icc 1 (a+w.length+1)).filter (hit a w)

/-- The p-adic valuation of the minimum period is the maximum over the hit orders. -/
theorem verifyB_valuation (a : ℕ) (w : W) {p : ℕ} (hp : Nat.Prime p) :
    (T a w).factorization p = (orders a w).sup (fun d => d.factorization p) := by sorry

/-- After collecting equal exponents, the integer test needs only the supported
multiples of the candidate maximal prime power. -/
theorem verifyB_collapse_iff_zero (a : ℕ) (w : W) :
    T a w < D (signs a w) ↔ ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
      ∀ d, (∃ j, Word.size (signs a w) j ∧ d ∣ j) →
        p^(D (signs a w)).factorization p ∣ d →
        ∀ k < min (WordMoments.order a w d) (HZ w (a+w.length+1)).support.card,
          energy (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k = 0 := by sorry

end PathPeriods.WordValuation

namespace PathPeriods.WordArray

open Polynomial Word WordMoments
open IntegerTest WordFull WordValuation

/-- Use Z = q^(-m)Y. This makes the first exponents nonnegative. -/
def shifted (w : W) : Polynomial ℤ[X] :=
  ∑ j ∈ cuts w, C (ThreeNumerator.GZ (w.length-j) j * BZ w j) *
    ∏ i ∈ (cuts w).erase j, (1 - C (X^(w.length-i)) * X)

theorem verifyB_specialize (a : ℕ) (w : W) :
    (shifted w).eval (X^(a+1)) = HZ w (a+w.length+1) := by sorry

/-- A pair of nonnegative exponents, first in the shift variable and then in q. -/
abbrev Index := Σ _ : ℕ, ℕ

/-- All occupied exponent pairs of a bivariate integer polynomial. -/
def cells (P : Polynomial ℤ[X]) : Finset Index :=
  P.support.sigma (fun j => (P.coeff j).support)

/-- Integer coefficient at the specified exponent pair. -/
def weight (P : Polynomial ℤ[X]) (b : Index) := (P.coeff b.1).coeff b.2

/-- Exponent after substituting the length of the initial chain. -/
def exponent (a : ℕ) (b : Index) := b.2 + (a+1)*b.1

/-- Signed q-exponent in the unshifted Laurent polynomial. -/
def original (m : ℕ) (b : Index) : ℤ := b.2 - (m : ℤ) * b.1

theorem verifyB_exponent_eq (m a : ℕ) (b : Index) :
    (exponent a b : ℤ) = original m b + ((a+m+1 : ℕ) : ℤ) * b.1 := by sorry

theorem verifyB_expansion (P : Polynomial ℤ[X]) (a : ℕ) :
    P.eval (X^(a+1)) = ∑ b ∈ cells P, C (weight P b) * X ^ exponent a b := by sorry

theorem verifyB_moments (a : ℕ) (w : W) (d k r : ℕ) :
    moment (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k r =
      moment (cells (shifted w)) (weight (shifted w)) (exponent a) d k r := by sorry

theorem verifyB_energies (a : ℕ) (w : W) (d k : ℕ) :
    energy (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k =
      energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k := by sorry

theorem verifyB_pole_iff (a : ℕ) (w : W) {d u : ℕ} {z : ℂ} (hd : 0 < d) (hu : 0 < u)
    (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (WordCut.den a w) - rootMultiplicity z (WordCut.H w (a+w.length+1)) = u ↔
      ∃ k < min (WordMoments.order a w d) (cells (shifted w)).card,
        WordMoments.order a w d = k + u ∧
        (∀ i < k, ¬ 0 < energy (cells (shifted w)) (weight (shifted w)) (exponent a) d i) ∧
        0 < energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k := by sorry

theorem verifyB_hit_iff (a : ℕ) (w : W) {d : ℕ} (hd : 0 < d) :
    WordFull.hit a w d ↔ ∃ k < min (WordMoments.order a w d) (cells (shifted w)).card,
      0 < energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k := by sorry

theorem verifyB_zero_iff (a : ℕ) (w : W) {d : ℕ} (hd : 0 < d) :
    ¬ hit a w d ↔
      ∀ k < min (WordMoments.order a w d) (cells (shifted w)).card,
        energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k = 0 := by sorry

/-- Before collecting equal exponents, the integer test needs only the supported
multiples of the candidate maximal prime power. -/
theorem verifyB_collapse_iff_zero (a : ℕ) (w : W) :
    T a w < D (signs a w) ↔ ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
      ∀ d, (∃ j, Word.size (signs a w) j ∧ d ∣ j) →
        p^(D (signs a w)).factorization p ∣ d →
        ∀ k < min (WordMoments.order a w d) (cells (shifted w)).card,
          energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k = 0 := by sorry

end PathPeriods.WordArray

namespace PathPeriods.WordSub

open Word WordCut Polynomial

/-- Clear the monomials in H(q,q^(-s) Z). -/
def neg (s : ℕ) (w : W) : Polynomial ℂ[X] :=
  ∑ j ∈ cuts w, C (A w j * X^(s+j)) *
    ∏ i ∈ (cuts w).erase j, (C (X^(s+i)) - X)

/-- Clear the monomials in H(q,q^t) for t nonnegative. -/
def pos (t : ℕ) (w : W) : ℂ[X] :=
  ∑ j ∈ cuts w, A w j * X^j *
    ∏ i ∈ (cuts w).erase j, (X^i - X^t)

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

/-- The cleared numerator vanishes after substituting an integral power of q. -/
def Root (w : W) (t : ℤ) : Prop :=
  if t < 0 then (neg t.natAbs w).eval 1 = 0 else pos t.toNat w = 0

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

end PathPeriods.Inversions

namespace PathPeriods.WordField

open Polynomial Word WordCut WordSub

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

/-- Monomial used to clear the negative powers for a fixed substitution. -/
def shift (s : ℕ) (w : W) : K := ∏ i ∈ cuts w, q^(s+i)

theorem verifyB_root_iff (w : W) (t : ℤ) : Root w t ↔ (H w).eval (q^t) = 0 := by sorry

theorem verifyB_slope (w : W) :
    φ ((derivative (neg 1 w)).eval 1) =
      shift 1 w * (q⁻¹ * (derivative (H w)).eval q⁻¹) := by sorry

theorem verifyB_classify (b : Bool) (v : W) (t : ℤ) :
    (H ((false,b)::v)).eval (q^t) = 0 ↔
      t = -1 ∧ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)) := by sorry

theorem verifyB_simple (b : Bool) (v : W) (hr : (H ((false,b)::v)).eval q⁻¹ = 0) :
    rootMultiplicity q⁻¹ (H ((false,b)::v)) = 1 := by sorry

theorem verifyB_weak_iff (v : List Bool) (t : ℤ) :
    (H (weak (false::v))).eval (q^t) = 0 ↔ t = -1 ∧ Inversions.I (false::v) = 1 := by sorry

end PathPeriods.WordField

namespace PathPeriods.WordShort

open Polynomial Word WordSub

/-- Lemma 5.2 for the actual length n. Use the same rational-function
root predicate as the statement of the substitution theorem. -/
theorem verifyB_iff_field (b : Bool) (v : W) (n d : ℕ) (t : ℤ) (z : ℂ)
    (hn : v.length+1 < n) (ht : t.natAbs ≤ v.length+1)
    (hd : 3*(v.length+1)^2 < d) (hz : IsPrimitiveRoot z d) (he : z^n = z^t)
    (hφ : if t < 0 then (v.length+1)*(v.length+2)+2*(v.length+1)*t.natAbs < 2*d.totient
          else (v.length+1)*(v.length+2) < d.totient) :
    (WordCut.H ((false,b)::v) n).eval z = 0 ↔
      (WordField.H ((false,b)::v)).eval (WordField.q^t) = 0 := by sorry

end PathPeriods.WordShort

namespace PathPeriods.WordArc

open Real Polynomial SingleGaussian

/-- The standard primitive d-th root for positive d. -/
def z (d : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / d)

end PathPeriods.WordArc

namespace PathPeriods.WordAllOrders

open Polynomial Word WordArray WordFull WordSub

/-- The original array counts terms before equal exponents are collected. -/
def h (w : W) := (cells (shifted w)).card

end PathPeriods.WordAllOrders

namespace PathPeriods.WordFar

open Polynomial Word WordArc WordFull WordSub SingleGaussian

/-- Nonvanishing on the actual length n, with no variance or extension input. -/
theorem verifyB_nonzero (b : Bool) (v : W) (n d : ℕ) (m : ℕ) (hv : m = v.length+1)
    (hd : 3*m^2 < d) (hl : m < n%d) (hu : n%d + m < d) :
    (WordCut.H ((false,b)::v) n).eval (z d) ≠ 0 := by sorry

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

/-- No finite upper bound on the integer ratios for this suffix. -/
def Unbounded (w : W) : Prop :=
  ∀ B : ℕ, ∃ a : ℕ, B < D (signs a w) / T a w

/-- The two assertions about nonexceptional paths use different bounds. -/
def StableRange (w : W) : Prop :=
  (∀ a, 6*w.length^2 ≤ a → T a w = D (signs a w)) ∧
  (∀ a, 8*WordAllOrders.h w*w.length^4 ≤ a → ∀ d, ¬ Missing a w d)

end PathPeriods.WordClassification

namespace PathPeriods.WordLattice

open Geometry Reverse Word WordFull
open scoped Classical

/-- The transitive-closure version of the closed weight-one slice. -/
def poly (s : List Bool) : Set (V s → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∀ i j, Relation.TransGen (edge s) i j → x j ≤ x i}

/-- Multiply every point of the closed slice by N. -/
def dilate (s : List Bool) (N : ℕ) : Set (V s → ℝ) :=
  (fun x => (N : ℝ) • x) '' poly s

/-- Strict edges are imposed on integral points after dilation. -/
def points (s : List Bool) (σ : V s → V s → Bool) (N : ℕ) :=
  {z : V s → ℤ // (fun i => (z i : ℝ)) ∈ dilate s N ∧
    ∀ i j, edge s i j → σ i j = true → z j < z i}

/-- Count integral points in the dilated slice after imposing the strict edges. -/
def count (a : ℕ) (w : W) (N : ℕ) :=
  Nat.card (points ((prepend a w).map Prod.fst) (WordVector.marks (prepend a w)) N)

theorem verifyB_counts (a : ℕ) (w : W) :
    (fun N => (count a w N : ℂ)) = Quasi.seq (Word.F a w) := by sorry

theorem verifyB_period (a : ℕ) (w : W) (t : ℕ) :
    Quasi.HasPeriod (fun N => (count a w N : ℂ)) t ↔ 0 < t ∧ T a w ∣ t := by sorry

end PathPeriods.WordLattice

namespace PathPeriods.WordPrefix

open Polynomial Word WordFull WordSub
open scoped Classical

/-- Each prefix edge contributes its one-based position if it is strict. -/
def cost : ℕ → List Bool → ℕ
  | _, [] => 0
  | a, b::u => (a+1)*b.toNat + cost (a+1) u

theorem verifyB_series (a : ℕ) (u : List Bool) (w : W) :
    F a (block true u ++ w) = PowerSeries.X ^ cost a u * F (a+u.length) w := by sorry

theorem verifyB_numerator (a : ℕ) (u : List Bool) (w : W) :
    P a (block true u ++ w) = X ^ cost a u * P (a+u.length) w := by sorry

theorem verifyB_least (a : ℕ) (u : List Bool) (w : W) :
    T a (block true u ++ w) = T (a+u.length) w := by sorry

theorem verifyB_lattice (u : List Bool) (w : W) (t : ℕ) :
    Quasi.HasPeriod (fun N => (WordLattice.count 0 (block true u ++ w) N : ℂ)) t ↔
      0 < t ∧ T u.length w ∣ t := by sorry

end PathPeriods.WordPrefix

namespace PathPeriods.WordPotential

open scoped Classical
open IdealCount
variable {V : Type} [Fintype V] [PartialOrder V]
variable {σ τ : V → V → Bool} {φ : V → ℤ}

/-- The difference is target minus source on each cover. -/
structure Change (σ τ : V → V → Bool) (φ : V → ℤ) : Prop where
  diff : ∀ i j, CovBy i j →
    ((τ i j).toNat : ℤ) - (σ i j).toNat = φ i - φ j
  top : ∀ i, IsMax i → φ i = 0

/-- Order-reversing integral labels with the prescribed strict cover relations. -/
abbrev Part (σ : V → V → Bool) :=
  {x : V → ℕ // Fits CovBy σ Finset.univ x}

/-- The bijection, its coordinate action and its signed weight shift. -/
theorem verifyB_translation (h : Change σ τ φ) :
    ∃ e : Part σ ≃ Part τ, ∀ x : Part σ,
      (∀ i, ((e x).val i : ℤ) = x.val i + φ i) ∧
      (∑ i, ((e x).val i : ℤ)) = (∑ i, (x.val i : ℤ)) + ∑ i, φ i := by sorry

end PathPeriods.WordPotential

namespace PathPeriods.WordMarking

open Word WordFull WordSub WordClassification

/-- One sign strict, the other weak. The Boolean gives the minus convention. -/
def rule (b : Bool) (v : List Bool) : W := v.map fun s => (s, if s then !b else b)

theorem verifyB_outside (b : Bool) (v : List Bool) :
    ¬ (InFirst (rule b (false::v)) ∨ InSecond (rule b (false::v))) := by sorry

theorem verifyB_fixed_rule (b : Bool) (v : List Bool) :
    StableRange (rule b (false::v)) := by sorry

/-- The two definitions coincide when the suffix has length two. -/
theorem verifyB_two (b s c : Bool) :
    InFirst [(false,b),(s,c)] ↔ InSecond [(false,b),(s,c)] := by sorry

theorem verifyB_four :
    Unbounded [(false,true),(true,true),(true,true),(true,false)] ∧
    StableRange (Word.weak [false,true,true,true]) := by sorry

/-- Flipping the first edge of the fixed suffix -+ suffices for every ratio bound. -/
theorem verifyB_one_flip (N B : ℕ) :
    ∃ a : ℕ, N ≤ a ∧
      signs a [(false,false),(true,false)] = signs a [(false,true),(true,false)] ∧
      B * T a [(false,false),(true,false)] < T a [(false,true),(true,false)] := by sorry

end PathPeriods.WordMarking

namespace PathPeriods.WordShift

open Polynomial Word WordFull WordSub WordPrefix Quasi
variable {t k : ℕ} {f g : PowerSeries ℂ} {p q : ℕ → ℂ[X]}

/-- Polynomials in the original weight variable for all residues. -/
def Represents (f : PowerSeries ℂ) (t : ℕ) (p : ℕ → ℂ[X]) : Prop :=
  ∀ n : ℕ, seq f n = (p (n % t)).eval (n : ℂ)

/-- Every coefficient from degree j upwards is periodic with step r. -/
def Common (t : ℕ) (p : ℕ → ℂ[X]) (j r : ℕ) : Prop :=
  0 < r ∧ ∀ n i : ℕ, j ≤ i →
    (p ((n+r) % t)).coeff i = (p (n % t)).coeff i

theorem verifyB_common_iff (ht : 0 < t) (he : g = PowerSeries.X ^ k * f)
    (hp : Represents f t p) (hq : Represents g t q) (j r : ℕ) :
    Common t p j r ↔ Common t q j r := by sorry

/-- The residue systems exist, and all their upper coefficient periods agree. -/
theorem verifyB_all_common (u : List Bool) (w : W) :
    let t := T u.length w
    ∃ p q, Represents (F u.length w) t p ∧ Represents (F 0 (block true u ++ w)) t q ∧
      ∀ j r, Common t p j r ↔ Common t q j r := by sorry

end PathPeriods.WordShift
