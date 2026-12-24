module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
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

namespace PathPeriods.Count

open Polynomial
open scoped Classical

/-- Lists are read right to left, so each block is weakly increasing here. -/
def box (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (Finset.range (B+1)).biUnion (fun x => (box B k).image (List.cons x))

end PathPeriods.Count

namespace PathPeriods.Poles

open Polynomial
variable {K : Type*} [Field K] {d : ℕ} {ζ : K}

/-- One factor of the product Q. -/
def factor (K : Type*) [Field K] (j : ℕ) : K[X] := 1 - X ^ j

/-- The first r factors, indexed from 1. -/
def Q (K : Type*) [Field K] (r : ℕ) : K[X] :=
  ∏ j ∈ Finset.range r, factor K (j + 1)

end PathPeriods.Poles

namespace PathPeriods.Reverse

open scoped Classical

/-- Vertices of a path with one more vertex than signs. -/
abbrev V (ss : List Bool) := Fin (ss.length+1)

/-- Directed cover edges. A plus points from the left endpoint to the right. -/
def edge (ss : List Bool) (i j : V ss) : Prop :=
  (i.val+1 = j.val ∧ ss[i.val]? = some true) ∨
  (j.val+1 = i.val ∧ ss[j.val]? = some false)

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

/-- A label list has one entry per vertex and satisfies all marked inequalities. -/
def Fits : W → List ℕ → Prop
  | [], [_] => True
  | (s,b) :: w, x :: y :: ys =>
      (if s then y+b.toNat ≤ x else x+b.toNat ≤ y) ∧ Fits w (y :: ys)
  | _, _ => False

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

/-- Complementary cut sizes. A plus sign contributes the number of vertices to its right. -/
def cuts : W → Finset ℕ
  | [] => {0}
  | (true,_)::w => insert (w.length+1) (cuts w)
  | (false,_)::w => cuts w

end PathPeriods.Word

namespace PathPeriods.IdealCount

open scoped Classical
open Polynomial
variable {V : Type} [Fintype V]

/-- Admission of a polynomial quotient presentation with denominator nonzero at z. -/
def Reg (z : ℂ) (S : PowerSeries ℂ) : Prop :=
  ∃ p q : ℂ[X], q.eval z ≠ 0 ∧ S * (q : PowerSeries ℂ) = (p : PowerSeries ℂ)

end PathPeriods.IdealCount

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

theorem verifyG_nonzero (a : ℕ) (w : W) : F a w ≠ 0 := by sorry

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

end PathPeriods.WordCut

namespace PathPeriods.WordTest

open Polynomial Poles
variable {P B A C : ℂ[X]} {S : PowerSeries ℂ} {n d t : ℕ} {z : ℂ}
variable {ι : Type*} (u : Finset ι) (w : ι → ℤ) (e : ι → ℕ)

theorem verifyG_no_pole (hs : IdealCount.Reg z S)
    (he : S * (B : PowerSeries ℂ) = (P : PowerSeries ℂ)) (hp : P ≠ 0) :
    rootMultiplicity z B ≤ rootMultiplicity z P := by sorry

end PathPeriods.WordTest

namespace PathPeriods.WordSeries

open Polynomial Word Poles SingleGaussian

theorem verifyG_nonzero (a : ℕ) (w : W) : P a w ≠ 0 := by sorry

end PathPeriods.WordSeries

namespace PathPeriods.WordExpansion

open Polynomial hiding factor
open Poles Word WordCut SingleGaussian

/-- Entries before the sign and strictness shift in the cleared transfer. -/
def nextEntry (w : W) (j : ℕ) := G (w.length+1-j) j * B w j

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

theorem verifyG_H_ne (a : ℕ) (w : W) : WordCut.H w (a+w.length+1) ≠ 0 := by sorry

end PathPeriods.WordFull

namespace PathPeriods.WordSub

open Word WordCut Polynomial

/-- Clear the monomials in H(q,q^(-s) Z). -/
def neg (s : ℕ) (w : W) : Polynomial ℂ[X] :=
  ∑ j ∈ cuts w, C (A w j * X^(s+j)) *
    ∏ i ∈ (cuts w).erase j, (C (X^(s+i)) - X)

/-- Give each mark in the list the same underlying sign. -/
def block (b : Bool) (u : List Bool) : W := u.map (fun e => (b,e))

end PathPeriods.WordSub

namespace PathPeriods.WordNonneg

open Polynomial Word WordSub WordCut SingleGaussian

theorem verifyG_A_ne_zero (w : W) (j : ℕ) : A w j ≠ 0 := by sorry

end PathPeriods.WordNonneg

namespace PathPeriods.WordConditional

open Word
open scoped Classical

/-- Only the labels after t contribute to N. -/
def rows (w : W) (t N : ℕ) :=
  (Count.box N w.length).filter (fun l => Fits w (t::l) ∧ l.sum = N)

theorem verifyG_mem_rows {w : W} {t N : ℕ} {l : List ℕ} :
    l ∈ rows w t N ↔ Fits w (t::l) ∧ l.sum = N := by sorry

theorem verifyG_mem_full {w : W} {N : ℕ} {l : List ℕ} :
    l ∈ labels w N ↔ Fits w l ∧ l.sum = N := by sorry

/-- Weight series at a prescribed initial label. -/
def tail (w : W) (t : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => (rows w t N).card)

/-- Labels with lower bound t at the first vertex. -/
def box (w : W) (t N : ℕ) :=
  (labels w N).filter (fun l => t ≤ l.headD 0)

/-- Series with lower bound t on the first entry. -/
def bound (w : W) (t : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => (box w t N).card)

theorem verifyG_start (w : W) : bound w 0 = F 0 w := by sorry

/-- Difference of consecutive lower bounds. No infinite sum exchange is needed. -/
theorem verifyG_step (w : W) (t : ℕ) :
    bound w (t+1) + tail w t * PowerSeries.X^t = bound w t := by sorry

end PathPeriods.WordConditional

namespace PathPeriods.WordTransfer

open Polynomial hiding factor
open Word WordCut WordExpansion Poles SingleGaussian WordConditional

/-- The suffix polynomial after multiplication by Q_m. -/
def cleared (w : W) : Polynomial ℂ[X] :=
  ∑ j ∈ cuts w, C (A w j) * X^(w.length-j)

/-- Clearing the tail above an inclusive lower bound uses Q_(m+1). -/
def raised (w : W) : Polynomial ℂ[X] :=
  ∑ j ∈ cuts w, C (nextEntry w j) * X^(w.length+1-j)

theorem verifyG_at_one (w : W) : (raised w).eval 1 = P 0 w := by sorry

theorem verifyG_minus (b : Bool) (w : W) (u : ℂ[X]) :
    (cleared ((false,b)::w)).eval u = (raised w).eval (X^b.toNat * u) := by sorry

theorem verifyG_plus (b : Bool) (w : W) (u : ℂ[X]) :
    (cleared ((true,b)::w)).eval u + (raised w).eval (X^(!b).toNat * u) = P 0 w := by sorry

theorem verifyG_drop (w : W) (t : ℕ) :
    (raised w).eval (X^(t+1)) + (cleared w).eval (X^t) * X^t * factor ℂ (w.length+1) =
      (raised w).eval (X^t) := by sorry

/-- At every specified initial label t this is the conditional counting series,
cleared by Q_m, including all contributions of weight zero. -/
theorem verifyG_conditional (w : W) (t : ℕ) :
    tail w t * (Q ℂ w.length : PowerSeries ℂ) =
      (((cleared w).eval (X^t) : ℂ[X]) : PowerSeries ℂ) := by sorry

theorem verifyG_at_lower_bound (w : W) (t : ℕ) :
    bound w t * (Q ℂ (w.length+1) : PowerSeries ℂ) =
      (((raised w).eval (X^t) : ℂ[X]) : PowerSeries ℂ) := by sorry

theorem verifyG_constant (b : Bool) (w : W) :
    (cleared ((true,b)::w)).eval 0 = P 0 w ∧
    (cleared ((true,b)::w)).eval 0 ≠ 0 ∧
    (cleared ((true,b)::w)).eval 0 = (raised w).eval 1 := by sorry

end PathPeriods.WordTransfer

namespace PathPeriods.WordCoefficient

open Word WordCut WordTransfer WordNonneg Polynomial ThreeNumerator WordMoments

/-- Two-variable coefficient expansion over the integers. -/
def integral (w : W) : Polynomial ℤ[X] :=
  ∑ j ∈ cuts w, C (GZ (w.length-j) j * BZ w j) * X^(w.length-j)

theorem verifyG_lift_int (w : W) :
    (integral w).map (Polynomial.mapRingHom (Int.castRingHom ℂ)) = cleared w := by sorry

theorem verifyG_coeff (w : W) (e : ℕ) :
    (integral w).coeff e =
      if e ≤ w.length ∧ w.length-e ∈ cuts w then GZ e (w.length-e) * BZ w (w.length-e)
      else 0 := by sorry

/-- Side lengths (e,m-e) give the Gaussian binomial with top index m. -/
theorem verifyG_gaussian (w : W) (e : ℕ) : GZ e (w.length-e) ∣ (integral w).coeff e := by sorry

theorem verifyG_at_cut (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    (cleared w).coeff (w.length-j) = A w j := by sorry

theorem verifyG_locations (w : W) (e : ℕ) :
    (e ≤ w.length ∧ w.length-e ∈ cuts w) ↔
      e = w.length ∨ ∃ b, w[e]? = some (true,b) := by sorry

theorem verifyG_support (w : W) (e : ℕ) :
    (cleared w).coeff e ≠ 0 ↔ e = w.length ∨ ∃ b, w[e]? = some (true,b) := by sorry

theorem verifyG_top (w : W) :
    ∃ r : ℕ, (cleared w).coeff w.length = X^r ∨ (cleared w).coeff w.length = -(X^r) := by sorry

end PathPeriods.WordCoefficient

namespace PathPeriods.WordLimit

open Polynomial hiding factor
open Word
open WordCut WordExpansion Poles

/-- Sum of the specialized coefficients divided by the shifted cut indices. -/
def L (s : ℕ) (w : W) : ℂ :=
  ∑ j ∈ cuts w, (A w j).eval 1 / ((s+j : ℕ) : ℂ)

/-- Normalization for the specialization at one. -/
def scale (s m : ℕ) := (s+m).choose m * s

end PathPeriods.WordLimit

namespace PathPeriods.WordDensity

open Polynomial hiding factor
open Word WordCut WordExpansion WordTransfer Poles

/-- At one use the real coefficients of the integer lift. -/
def value (w : W) (x : ℝ) :=
  ∑ j ∈ cuts w, ((A w j).eval 1).re * x^(w.length-j)

/-- Divide by the factorial of the number of edges. -/
def normalized (w : W) (x : ℝ) := value w x / (w.length.factorial : ℝ)

theorem verifyG_positive (w : W) {x : ℝ} (h : 0 < x) (h' : x < 1) : 0 < normalized w x := by sorry

theorem verifyG_endpoint (b : Bool) (w : W) : 0 < normalized ((false,b)::w) 1 := by sorry

end PathPeriods.WordDensity

namespace PathPeriods.WordAtOne

open Word WordCut Polynomial

/-- The first minus introduces no extra cut, and the marking shift
evaluates to one. -/
theorem verifyG_sum (b : Bool) (v : W) :
    (∑ j ∈ cuts ((false,b)::v), (A ((false,b)::v) j).eval 1) = (P 0 v).eval 1 := by sorry

end PathPeriods.WordAtOne

namespace PathPeriods.WordExtension

open Word Reverse
open scoped Classical

/-- A linear extension assigns distinct ranks in the prescribed order on
the transitive closure of the directed path. Ranks begin at zero. -/
def extensions (s : List Bool) : Finset (Equiv.Perm (V s)) :=
  Finset.univ.filter fun f => ∀ i j, Relation.TransGen (edge s) i j → f i < f j

/-- Cardinality of the set of linear extensions after forgetting marks. -/
def E (w : W) := (extensions (w.map Prod.fst)).card

end PathPeriods.WordExtension

namespace PathPeriods.WordRankCount

open Word WordExtension Polynomial

theorem verifyG_value (w : W) : (P 0 w).eval 1 = (E w : ℂ) := by sorry

theorem verifyG_positive (w : W) : 0 < E w := by sorry

theorem verifyG_entry_sum (w : W) :
    (∑ j ∈ cuts w, (WordExpansion.nextEntry w j).eval 1) = (E w : ℂ) := by sorry

theorem verifyG_total (b : Bool) (w : W) :
    (∑ j ∈ cuts ((false,b)::w), (WordCut.A ((false,b)::w) j).eval 1) = (E w : ℂ) := by sorry

/-- The constant factor in the specialization is the extension count
of exactly the word obtained by removing the first minus. -/
theorem verifyG_specialize (b : Bool) (w : W) :
    (WordSub.neg 0 ((false,b)::w)).map (evalRingHom (1:ℂ)) =
      C (E w : ℂ) * (1-X)^((cuts w).card-1) := by sorry

end PathPeriods.WordRankCount

namespace PathPeriods.WordPrefix

open Polynomial Word WordFull WordSub
open scoped Classical

theorem verifyG_zeros (a : ℕ) (u : List Bool) (w : W) {z : ℂ} (hz : z ≠ 0) :
    rootMultiplicity z (P a (block true u ++ w)) = rootMultiplicity z (P (a+u.length) w) := by sorry

theorem verifyG_sign_word (a : ℕ) (u : List Bool) (w : W) :
    signs a (block true u ++ w) = signs (a+u.length) w := by sorry

theorem verifyG_orders (a : ℕ) (u : List Bool) (w : W) {d : ℕ} (hd : 0 < d) :
    hit a (block true u ++ w) d ↔ hit (a+u.length) w d := by sorry

end PathPeriods.WordPrefix

namespace PathPeriods.WordBinomial

open Polynomial

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Falling factorial polynomial. -/
def fall : ℕ → ℂ[X]
  | 0 => 1
  | k+1 => (X-C (k : ℂ)) * fall k

/-- Polynomial obtained by dividing the falling factorial by k factorial. -/
def basis (k : ℕ) := fall k * C ((k.factorial : ℂ)⁻¹)

end PathPeriods.WordBinomial

namespace PathPeriods.WordDescentPoly

open Word WordExtension WordBinomial Polynomial

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- The binomial recursion of Diaz-Lopez, Harris, Insko, Omar and Sagan,
indexed by path words. Its permutation interpretation is proved below. -/
def d : W → ℂ[X]
  | [] => 1
  | (true,_)::w => d w
  | (false,_)::w => basis (w.length+1) * C (E w : ℂ) - d w

theorem verifyG_comparison {s : ℕ} (hs : 0 < s) (w : W) :
    (WordLimit.scale s w.length : ℂ) * WordLimit.L s w =
      (-1:ℂ)^w.length * (d w).eval (-(s : ℂ)) := by sorry

end PathPeriods.WordDescentPoly
