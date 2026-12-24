module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace PathPeriods.Fibres

/-- A label list has one entry per vertex and satisfies all marked inequalities. -/
def Fits : List Bool → List Nat → Prop
  | [], [_] => True
  | s :: signs, x :: y :: ys =>
      (if s then y ≤ x else x ≤ y) ∧ Fits signs (y :: ys)
  | _, _ => False

end PathPeriods.Fibres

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

/-- Coordinates are nonnegative, so clearing means landing in the natural lattice. -/
def Clears (r : ℕ) (x : V → ℝ) : Prop := ∀ i, ∃ k : ℕ, (r : ℝ) * x i = k

end PathPeriods.Geometry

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

/-- Residue r is parametrized as r+j*t, with j starting at zero. -/
def HasPeriod (f : ℕ → ℂ) (t : ℕ) : Prop :=
  0 < t ∧ ∃ p : ℕ → ℂ[X], ∀ r < t, ∀ j : ℕ, f (r + j * t) = eval (j : ℂ) (p r)

end PathPeriods.Quasi

namespace PathPeriods.Reverse

open Fibres Geometry Quasi
open scoped Classical

/-- Change every direction, keeping the order of the edges fixed. -/
def dual (ss : List Bool) := ss.map Bool.not

/-- Change the order of the vertices, hence also the reading of every sign. -/
def flip (ss : List Bool) := dual ss.reverse

theorem verifyC_flip_involutive (ss : List Bool) : flip (flip ss) = ss := by sorry

theorem verifyC_flip_prepend (a : ℕ) (ss : List Bool) :
    flip (List.replicate a true ++ ss) = flip ss ++ List.replicate a false := by sorry

/-- Every weak labelling of weight N, including the zero weight. -/
def labels (ss : List Bool) (N : ℕ) :=
  (Count.box N (ss.length+1)).filter (fun xs => Fits ss xs ∧ xs.sum = N)

/-- Number of weak label lists at the indicated weight. -/
def counts (ss : List Bool) (N : ℕ) : ℂ := (labels ss N).card

theorem verifyC_counts_eq (ss : List Bool) : counts (flip ss) = counts ss := by sorry

theorem verifyC_period_iff (ss : List Bool) (t : ℕ) :
    HasPeriod (counts (flip ss)) t ↔ HasPeriod (counts ss) t := by sorry

/-- Vertices of a path with one more vertex than signs. -/
abbrev V (ss : List Bool) := Fin (ss.length+1)

/-- Directed cover edges. A plus points from the left endpoint to the right. -/
def edge (ss : List Bool) (i j : V ss) : Prop :=
  (i.val+1 = j.val ∧ ss[i.val]? = some true) ∨
  (j.val+1 = i.val ∧ ss[j.val]? = some false)

/-- Scaling by d makes every vertex of the weight-one slice integral. -/
def ClearsAll (ss : List Bool) (d : ℕ) :=
  ∀ x : V ss → ℝ, Vertex (edge ss) x → Clears d x

theorem verifyC_clears_iff (ss : List Bool) (d : ℕ) :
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

namespace PathPeriods.Word

open Polynomial SingleGaussian Poles
open scoped Classical

/-- A sign (true for plus) and its strictness bit. -/
abbrev W := List (Bool × Bool)

/-- Prepend a weak plus chain of the indicated length. -/
def prepend (a : ℕ) (w : W) : W := List.replicate a (true,false) ++ w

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

namespace PathPeriods.WordExpansion

open Polynomial hiding factor
open Poles Word WordCut SingleGaussian

/-- The cut expansion with both denominators cleared in the polynomial ring. -/
theorem verifyC_expand (a : ℕ) (w : Word.W) :
    Word.P a w * WordCut.den a w = WordCut.H w (a+w.length+1) * Poles.Q ℂ (a+w.length+1) := by sorry

/-- Entries before the sign and strictness shift in the cleared transfer. -/
def nextEntry (w : W) (j : ℕ) := G (w.length+1-j) j * B w j

theorem verifyC_entry_eq (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    nextEntry w j * factor ℂ (w.length+1-j) = A w j * factor ℂ (w.length+1) := by sorry

/-- The two shifted terms of the transfer, with e = length w + 1 - j. -/
theorem verifyC_entry_shift (w : W) (b : Bool) {j : ℕ} (hj : j ∈ cuts w) :
    A ((false,b)::w) j = X^((w.length+1-j)*b.toNat) * nextEntry w j ∧
    A ((true,b)::w) j = -(X^((w.length+1-j)*(!b).toNat) * nextEntry w j) := by sorry

/-- Only a plus edge introduces a constant, the sum of the unshifted entries. -/
theorem verifyC_entry_constant (w : W) (b : Bool) :
    A ((true,b)::w) (w.length+1) = ∑ j ∈ cuts w, nextEntry w j := by sorry

end PathPeriods.WordExpansion

namespace PathPeriods.WordSub

open Word WordCut Polynomial

/-- Clear the monomials in H(q,q^(-s) Z). -/
def neg (s : ℕ) (w : W) : Polynomial ℂ[X] :=
  ∑ j ∈ cuts w, C (A w j * X^(s+j)) *
    ∏ i ∈ (cuts w).erase j, (C (X^(s+i)) - X)

end PathPeriods.WordSub

namespace PathPeriods.WordAtOne

open Word WordCut Polynomial

/-- Specializing the cleared bivariate numerator at q = 1 retains
one factor 1-X for each cut other than the selected one. -/
theorem verifyC_eval (b : Bool) (v : W) :
    (WordSub.neg 0 ((false,b)::v)).map (Polynomial.evalRingHom (1:ℂ)) =
      C ((P 0 v).eval 1) * (1-X)^((cuts v).card-1) := by sorry

end PathPeriods.WordAtOne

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

/-- Pair (i,j) encodes the one-based vertices i+1 through j. The two
extra signs encode the open boundary conditions at the ends of the path. -/
def intervals (w : List Bool) := pairs (false :: (w ++ [true]))

end PathPeriods.Inversions

namespace PathPeriods.WordTorsion

open Polynomial Word WordCut WordSub

/-- Laurent numerator at a pair of nonzero complex coordinates. -/
def value (w : W) (x y : ℂ) : ℂ :=
  ∑ j ∈ cuts w, (A w j).eval x * ∏ i ∈ (cuts w).erase j, (1 - y * (x^i)⁻¹)

/-- On the fibre x = 1, a nonvertical binomial torus component
would force every j-th root of its constant to equal one. -/
theorem verifyC_nonvertical (b : Bool) (v : W) (i j : ℤ) (hj : j ≠ 0)
    {ω : ℂ} (hω : ω ≠ 0)
    (h : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 → x^i*y^j = ω → value ((false,b)::v) x y = 0) :
    j.natAbs = 1 ∧ ω = 1 := by sorry

/-- The zero cut is the only nonvanishing summand at Y = 1. -/
theorem verifyC_vertical_formula (w : W) (x : ℂ) :
    value w x 1 = (A w 0).eval x * ∏ i ∈ (cuts w).erase 0, (1 - (x^i)⁻¹) := by sorry

theorem verifyC_vertical (w : W) {d : ℕ} (hd : 0 < d) {x : ℂ} (hx : IsPrimitiveRoot x d)
    (h : ∀ y : ℂ, y ≠ 0 → value w x y = 0) : d ≤ w.length := by sorry

end PathPeriods.WordTorsion

namespace PathPeriods.WordTorsion

open Polynomial Word

/-- A zero away from vertical components and integral monomial graphs. -/
def residual (w : W) (x y : ℂ) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ value w x y = 0 ∧
  ¬ (∀ u : ℂ, u ≠ 0 → value w x u = 0) ∧
  ¬ ∃ k : ℤ, y = x ^ k ∧ ∀ u : ℂ, u ≠ 0 → value w u (u ^ k) = 0

end PathPeriods.WordTorsion

namespace PathPeriods.WordTorsion

open Polynomial Word

/-- The torsion points in the complement of the vertical and monomial components. -/
def points (w : W) : Set (ℂ × ℂ) :=
  {p | residual w p.1 p.2 ∧ (∃ d : ℕ, 0 < d ∧ p.1^d = 1) ∧
    ∃ e : ℕ, 0 < e ∧ p.2^e = 1}

/-- Qualitative finiteness for the specific path polynomial, proved by a
bounded-order relation among terms and restriction to monomial curves. -/
theorem verifyC_finite (b : Bool) (v : W) : (points ((false,b)::v)).Finite := by sorry

end PathPeriods.WordTorsion

namespace PathPeriods.WordAtoms

open Word Polynomial SingleGaussian

/-- A summand stands for a monomial of exponent b + a s times G(a,k).
Multiplicity is represented by repetition in the list. -/
structure Term where
  b : ℕ
  s : ℕ
  k : ℕ

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Peel off n terms using the Pascal identity with factor X^j. -/
def row (b s k : ℕ) : ℕ → List Term
  | 0 => []
  | n+1 => ⟨b+s+(k+n+1),s,k+n+1⟩ :: row b s k n

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Peel off n terms using the Pascal identity with factor X^(a+1). -/
def rise (b s k : ℕ) : ℕ → List Term
  | 0 => []
  | n+1 => ⟨b+s,s,k+n+1⟩ :: rise b (s+1) k n

/-- Each old atom gives either k+1 or m-k new atoms. -/
def grow (m : ℕ) : Bool × Bool → Term → List Term
  | (true,c), t =>
    let h := t.s + c.toNat
    ⟨t.b+h,h,0⟩ :: row t.b h 0 t.k
  | (false,c), t =>
    let h := t.s + (!c).toNat
    rise t.b 0 (m-h) h ++ row t.b h t.k (m-h-t.k)

/-- A positive Gaussian expansion independent of the prefix length. -/
def terms : W → List Term
  | [] => [⟨0,0,0⟩]
  | e :: w => (terms w).flatMap (grow (w.length+1) e)

theorem verifyC_bounds {w : W} {t : Term} (h : t ∈ terms w) :
    2*t.b ≤ w.length*(w.length+1) ∧ t.s+t.k ≤ w.length := by sorry

theorem verifyC_mono (e : Bool × Bool) (w : W) : (terms w).length ≤ (terms (e::w)).length := by sorry

theorem verifyC_pos (w : W) : 0 < (terms w).length := by sorry

/-- Expanding the signed recursion yields only positive summands. -/
theorem verifyC_expansion (a : ℕ) (w : W) :
    P a w = ((terms w).map (fun t => (X : ℂ[X])^(t.b + a*t.s) * G a t.k)).sum := by sorry

end PathPeriods.WordAtoms

namespace PathPeriods.WordMass

open Word WordAtoms SingleGaussian Polynomial

/-- Total mass of the terms of the positive expansion. -/
def sizeW (w : W) : ℝ := (terms w).length

theorem verifyC_grow_le (e : Bool × Bool) (w : W) : sizeW w ≤ sizeW (e::w) := by sorry

end PathPeriods.WordMass

namespace PathPeriods.WordSpan

open Polynomial hiding factor
open Word WordCut WordSub SingleGaussian Poles WordExpansion

theorem verifyC_coeff_bound (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    2*(WordCut.A w j).natDegree ≤ w.length*(w.length+1) := by sorry

theorem verifyC_bound (b : Bool) (v : W) (j : ℕ) :
    ((WordSub.neg 0 ((false,b)::v)).coeff j).natDegree ≤ (v.length+1)^2 := by sorry

end PathPeriods.WordSpan

namespace PathPeriods.WordExtension

open Word Reverse
open scoped Classical

/-- A linear extension assigns distinct ranks in the prescribed order on
the transitive closure of the directed path. Ranks begin at zero. -/
def extensions (s : List Bool) : Finset (Equiv.Perm (V s)) :=
  Finset.univ.filter fun f => ∀ i j, Relation.TransGen (edge s) i j → f i < f j

/-- The number of linear extensions of the signed path. -/
def E (w : W) := (extensions (w.map Prod.fst)).card

end PathPeriods.WordExtension

namespace PathPeriods.WordInitial

open Word Inversions Polynomial

theorem verifyC_number (w : W) : (cuts w).card = (w.map Prod.fst).count true + 1 := by sorry

theorem verifyC_initial (a : ℕ) (w : W) (r : ℕ) :
    (0,r) ∈ intervals ((prepend a w).map Prod.fst) ↔
    (0 < r ∧ r ≤ a) ∨ ∃ j ∈ cuts w, r+j = a+w.length+1 := by sorry

theorem verifyC_other (a : ℕ) (w : W) {l r : ℕ} (hl : 0 < l)
    (h : (l,r) ∈ intervals ((prepend a w).map Prod.fst)) :
    r-l ≤ w.length := by sorry

theorem verifyC_specialize (b : Bool) (w : W) :
    (WordSub.neg 0 ((false,b)::w)).map (evalRingHom (1:ℂ)) =
      C (WordExtension.E w : ℂ) * (1-X)^((w.map Prod.fst).count true) := by sorry

end PathPeriods.WordInitial
