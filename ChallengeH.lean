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

namespace PathPeriods.Reverse

open Geometry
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

/-- An interval of d vertices with no incoming edge exists. -/
def size (s : List Bool) (d : ℕ) :=
  ∃ l r : ℕ, l ≤ r ∧ r ≤ s.length ∧
    (l = 0 ∨ s[l-1]? = some false) ∧
    (r = s.length ∨ s[r]? = some true) ∧ r+1-l = d

/-- Least common multiple of the connected ideal sizes. -/
def D (s : List Bool) : ℕ :=
  One.foldLcm (fun d => decide (size s d)) (s.length+1)

end PathPeriods.Word

namespace PathPeriods.IdealCount

open scoped Classical
open Geometry Polynomial
variable {V : Type} [Fintype V]

/-- An edge with σ i j = true is strict. Values outside I are set to zero.
Only inequalities between members of I are imposed. -/
def Fits (E : V → V → Prop) (σ : V → V → Bool) (I : Finset V) (x : V → ℕ) : Prop :=
  (∀ i, i ∉ I → x i = 0) ∧
  ∀ i j, E i j → i ∈ I → j ∈ I → x j + (σ i j).toNat ≤ x i

/-- All admissible label lists of total weight N. -/
def labels (E : V → V → Prop) (σ : V → V → Bool) (I : Finset V) (N : ℕ) :
    Finset (V → ℕ) :=
  (Fintype.piFinset (fun _ : V => Finset.range (N+1))).filter
    (fun x => Fits E σ I x ∧ (∑ i, x i) = N)

/-- Ordinary generating function of the marked counts, including weight zero. -/
def F (E : V → V → Prop) (σ : V → V → Bool) (I : Finset V) : PowerSeries ℂ :=
  PowerSeries.mk fun N => ((labels E σ I N).card : ℂ)

end PathPeriods.IdealCount

namespace PathPeriods.WordVector

open scoped Classical
open Reverse

/-- Either orientation of an edge uses the strictness bit at its left endpoint. -/
def marks (w : Word.W) (i j : V (w.map Prod.fst)) : Bool :=
  (w[min i.val j.val]?.map Prod.snd).getD false

end PathPeriods.WordVector

namespace PathPeriods.WordPascal

open Polynomial Word

/-- Shifted binomial coefficient. -/
def binom (k a : ℕ) : ℤ := ((a+k).choose k : ℤ)

/-- At q=1 the recursion is independent of strictness. -/
def f : List Bool → ℕ → ℤ
  | [], _ => 1
  | true::v, a => f v (a+1)
  | false::v, a => binom (v.length+1) (a+1) * f v 0 - f v (a+1)

/-- Value at zero of the recurrence for the sign word. -/
def E (v : List Bool) : ℕ := (f v 0).toNat

theorem verifyH_mixed (u : List Bool) : false ∈ u → true ∈ u → 2 ≤ E u := by sorry

end PathPeriods.WordPascal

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

namespace PathPeriods.MajorOrder

open IdealCount
open scoped Classical
variable {V : Type} {n : ℕ} {ω : V → ℕ}
variable [Fintype V] {R : V → V → Prop}

/-- Strictness bit for a descent in the vertex labels. -/
def mark (ω : V → ℕ) (i j : V) : Bool := decide (ω j < ω i)

/-- The entries of an extension are vertices, its inverse gives the ranks. -/
def extns [Fintype V] (R : V → V → Prop) (n : ℕ) : Finset (Fin n ≃ V) :=
  Finset.univ.filter fun e => ∀ i j, Relation.TransGen R i j → e.symm i < e.symm j

end PathPeriods.MajorOrder

namespace PathPeriods.MajorChain

open MajorOrder Word Polynomial
variable {V : Type} {n : ℕ} {ω : V → ℕ}

/-- A descent after index i in a zero-based list contributes i+1. -/
def maj (ω : V → ℕ) (e : Fin (n+1) ≃ V) : ℕ :=
  ∑ i : Fin n, if ω (e i.succ) < ω (e i.castSucc) then i.val+1 else 0

/-- Indicate a descent at position i in the chosen extension. -/
def desc (ω : V → ℕ) (e : Fin (n+1) ≃ V) (i : Fin n) : Bool :=
  mark ω (e i.castSucc) (e i.succ)

end PathPeriods.MajorChain

namespace PathPeriods.MajorIndex

open MajorOrder MajorChain Poles Polynomial
open scoped Classical
variable {V : Type} [Fintype V] {R : V → V → Prop} {ω : V → ℕ} {n : ℕ}

/-- Generating polynomial of the major index on linear extensions. -/
def enumerator (R : V → V → Prop) (ω : V → ℕ) (n : ℕ) : ℂ[X] :=
  ∑ e ∈ extns R (n+1), X ^ maj ω e

/-- The classical major-index formula for every nonempty labelled poset.
R can be the cover relation. Its transitive closure defines the extensions. -/
theorem verifyH_formula (hn : Fintype.card V = n+1) (hω : Function.Injective ω)
    (hR : ∀ i, ¬ R i i) :
    IdealCount.F R (mark ω) Finset.univ * (Q ℂ (n+1) : PowerSeries ℂ) =
      (enumerator R ω n : PowerSeries ℂ) := by sorry

theorem verifyH_degree (R : V → V → Prop) (ω : V → ℕ) (n : ℕ) :
    (enumerator R ω n).natDegree ≤ (n+1).choose 2 := by sorry

theorem verifyH_proper (R : V → V → Prop) (ω : V → ℕ) (n : ℕ) :
    (enumerator R ω n).natDegree < (Q ℂ (n+1)).natDegree := by sorry

theorem verifyH_value (R : V → V → Prop) (ω : V → ℕ) (n : ℕ) :
    (enumerator R ω n).eval 1 = ((extns R (n+1)).card : ℂ) := by sorry

end PathPeriods.MajorIndex

namespace PathPeriods.WordLabelling

open Word MajorOrder Reverse WordExtension
open scoped Classical

/-- The vertices of the marked path. -/
abbrev Vertex (w : W) := V (w.map Prod.fst)

/-- The labeling induces the specified marks on every edge. -/
def Compatible (w : W) (ω : Vertex w → ℕ) :=
  ∀ i j, edge (w.map Prod.fst) i j → mark ω i j = WordVector.marks w i j

/-- Reverse the direction of exactly the strict edges to order the labels. -/
def flip (e : Bool × Bool) := if e.2 then !e.1 else e.1

/-- Identify the vertex sets before and after the change of signs. -/
def transport (w : W) : Vertex w ≃ V (w.map flip) :=
  finCongr (by simp)

theorem verifyH_compatible (w : W) (f : Equiv.Perm (V (w.map flip)))
    (hf : f ∈ extensions (w.map flip)) :
    Compatible w (fun i => (f (transport w i)).val) := by sorry

theorem verifyH_exists_labels (w : W) :
    ∃ f : Vertex w ≃ Fin (w.length+1), Compatible w (fun i => (f i).val) := by sorry

theorem verifyH_series (w : W) {ω : Vertex w → ℕ} (h : Compatible w ω) :
    F 0 w = IdealCount.F (edge (w.map Prod.fst)) (mark ω) Finset.univ := by sorry

theorem verifyH_numerator (w : W) {ω : Vertex w → ℕ} (hi : Function.Injective ω)
    (h : Compatible w ω) :
    P 0 w = MajorIndex.enumerator (edge (w.map Prod.fst)) ω w.length := by sorry

end PathPeriods.WordLabelling

namespace PathPeriods.TiedWeight

open IdealCount
open scoped Classical
variable {V : Type} [Fintype V]
variable {R : V → V → Prop} {σ : V → V → Bool} {N : ℕ} {x : V → ℕ}

/-- Attach false to each sign so every inequality is weak. -/
def weak (_ _ : V) := false

/-- The edges marked strict. -/
def strict (R : V → V → Prop) (σ : V → V → Bool) :=
  (Finset.univ : Finset (V × V)).filter fun e => R e.1 e.2 ∧ σ e.1 e.2 = true

/-- Adding the reverse comparison imposes equality at each chosen edge. -/
def close (R : V → V → Prop) (T : Finset (V × V)) (i j : V) :=
  R i j ∨ (j,i) ∈ T

/-- Equality of the coordinates on every edge of T. -/
def tie {α : Type} (x : V → α) (T : Finset (V × V)) :=
  ∀ e ∈ T, x e.1 = x e.2

theorem verifyH_indicator (x : V → ℕ) (S : Finset (V × V)) :
    (if ∀ e ∈ S, x e.1 ≠ x e.2 then (1:ℂ) else 0) =
      ∑ T ∈ S.powerset, if tie x T then (-1:ℂ)^T.card else 0 := by sorry

/-- Inclusion-exclusion at each total weight, including zero. -/
theorem verifyH_count (R : V → V → Prop) (σ : V → V → Bool) (N : ℕ) :
    ((labels R σ Finset.univ N).card : ℂ) =
      ∑ T ∈ (strict R σ).powerset, (-1:ℂ)^T.card *
        ((labels (close R T) weak Finset.univ N).card : ℂ) := by sorry

theorem verifyH_series (R : V → V → Prop) (σ : V → V → Bool) :
    F R σ Finset.univ = ∑ T ∈ (strict R σ).powerset, PowerSeries.C ((-1:ℂ)^T.card) *
      F (close R T) weak Finset.univ := by sorry

end PathPeriods.TiedWeight

namespace PathPeriods.TiedSlice

open TiedWeight Geometry
open scoped Classical
variable {V : Type} [Fintype V] {R : V → V → Prop} {σ : V → V → Bool}

theorem verifyH_lattice [Nonempty V] (R : V → V → Prop) (N : ℕ) (p : V → ℕ) :
    p ∈ IdealCount.labels R weak Finset.univ N ↔
    ∃ u, Slice R u ∧ ∀ i, (p i : ℝ) = (N : ℝ)*u i := by sorry

end PathPeriods.TiedSlice

namespace PathPeriods.ChainAttach

open MajorOrder
open scoped Classical
variable {V : Type} {a n : ℕ}
variable [Fintype V]

/-- Extend the given relation by joining a chain of length a at v. -/
def attach (a : ℕ) (v : V) (R : V → V → Prop) :
    Fin a ⊕ V → Fin a ⊕ V → Prop
  | .inl i, .inl j => i < j
  | .inl _, .inr y => y = v
  | .inr _, .inl _ => False
  | .inr x, .inr y => R x y

/-- Label the chain before the old vertices. -/
def label (a : ℕ) (ω : V → ℕ) : Fin a ⊕ V → ℕ
  | .inl i => i.val
  | .inr x => a + ω x

/-- The positions in the old extension. -/
def linear (e : Fin (n+1) ≃ V) (i j : V) := e.symm i < e.symm j

/-- Descent indicators with a final zero. -/
def bit (ω : V → ℕ) (e : Fin (n+1) ≃ V) : Fin (n+1) → ℕ :=
  Fin.lastCases 0 (fun i => (MajorChain.desc ω e i).toNat)

/-- Number of descents at or beyond the given position. -/
def tailCount (ω : V → ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) :=
  ∑ i, if k ≤ i then bit ω e i else 0

end PathPeriods.ChainAttach

namespace PathPeriods.FixedShuffle

open Poles ChainAttach MajorIndex MajorOrder SingleGaussian Polynomial
open scoped Classical
variable {V : Type} [Fintype V] {a n : ℕ} {ω : V → ℕ}

/-- A shuffle of the small increasing chain with the old extension.
Every new vertex must precede the chosen old vertex. -/
def shuffles (a : ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) :=
  extns (attach a (e k) (linear e)) (a+n+1)

/-- The last letter of the shuffled prefix has rank a+k (zero based). -/
theorem verifyH_pinned {e : Fin (n+1) ≃ V} {k : Fin (n+1)}
    {p : Fin (a+n+1) ≃ Fin a ⊕ V} (hp : p ∈ shuffles a e k) :
    (p.symm (.inr (e k))).val = a+k.val := by sorry

theorem verifyH_fixed (hi : Function.Injective ω) (a : ℕ) (e : Fin (n+1) ≃ V)
    (k : Fin (n+1)) :
    (∑ p ∈ shuffles a e k, (X : ℂ[X]) ^ MajorChain.maj (label a ω) p) =
      X ^ (MajorChain.maj ω e + a*tailCount ω e k) * G a k.val := by sorry

end PathPeriods.FixedShuffle

namespace PathPeriods.ShuffleSum

open MajorOrder ChainAttach FixedShuffle MajorIndex Polynomial SingleGaussian
open scoped Classical
variable {V : Type} [Fintype V] {a n : ℕ} {ω : V → ℕ} {R : V → V → Prop}

/-- One Gaussian summand per original extension, with its actual
major index and its number of descents at or after the chosen position. -/
theorem verifyH_expansion (hn : Fintype.card V = n+1) (hi : Function.Injective ω)
    (R : V → V → Prop) (v : V) (a : ℕ) :
    enumerator (attach a v R) (label a ω) (a+n) =
      ∑ e ∈ extns R (n+1), X ^ (MajorChain.maj ω e + a*tailCount ω e (e.symm v)) *
        G a (e.symm v).val := by sorry

theorem verifyH_series (hn : Fintype.card V = n+1) (hi : Function.Injective ω)
    (hR : ∀ i, ¬R i i) (v : V) (a : ℕ) :
    IdealCount.F (attach a v R) (mark (label a ω)) Finset.univ *
      (Poles.Q ℂ (a+n+1) : PowerSeries ℂ) =
      ((∑ e ∈ extns R (n+1), X ^ (MajorChain.maj ω e + a*tailCount ω e (e.symm v)) *
        G a (e.symm v).val : ℂ[X]) : PowerSeries ℂ) := by sorry

end PathPeriods.ShuffleSum

namespace PathPeriods.WordJoin

open Word WordLabelling ChainAttach MajorOrder
open scoped Classical
variable {a : ℕ} {w : W} {ω : Vertex w → ℕ}

theorem verifyH_series (h : Compatible w ω) (a : ℕ) :
    F a w = IdealCount.F (attach a 0 (Reverse.edge (w.map Prod.fst)))
      (mark (label a ω)) Finset.univ := by sorry

end PathPeriods.WordJoin

namespace PathPeriods.WordShuffle

open Word WordLabelling MajorOrder MajorChain ChainAttach Polynomial SingleGaussian
open scoped Classical

theorem verifyH_faces (w : W) :
    F 0 w = ∑ T ∈ (TiedWeight.strict (Reverse.edge (w.map Prod.fst))
        (WordVector.marks w)).powerset, PowerSeries.C ((-1:ℂ)^T.card) *
      IdealCount.F (TiedWeight.close (Reverse.edge (w.map Prod.fst)) T)
        TiedWeight.weak Finset.univ := by sorry

theorem verifyH_clears (w : W) {T : Finset (Vertex w × Vertex w)}
    (hT : T ∈ (TiedWeight.strict (Reverse.edge (w.map Prod.fst))
      (WordVector.marks w)).powerset) {x : Vertex w → ℝ}
    (hx : Geometry.Vertex (TiedWeight.close (Reverse.edge (w.map Prod.fst)) T) x) :
    Geometry.Clears (D (w.map Prod.fst)) x := by sorry

/-- One summand for each extension, including the singleton path. -/
theorem verifyH_expansion (a : ℕ) (w : W) {ω : Vertex w → ℕ} (hi : Function.Injective ω)
    (h : Compatible w ω) :
    P a w = ∑ e ∈ extns (Reverse.edge (w.map Prod.fst)) (w.length+1),
      X ^ (maj ω e + a*tailCount ω e (e.symm 0)) * G a (e.symm 0).val := by sorry

theorem verifyH_terms (w : W) :
    (extns (Reverse.edge (w.map Prod.fst)) (w.length+1)).card = WordExtension.E w := by sorry

theorem verifyH_bounds {V : Type} {n : ℕ} (ω : V → ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) :
    2 * maj ω e ≤ n*(n+1) ∧ tailCount ω e k + k.val ≤ n := by sorry

end PathPeriods.WordShuffle
