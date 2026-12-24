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

namespace PathPeriods.Intervals

/-- Edge i joins vertices i and i+1. Its orientation is negative exactly on
the middle run. Bounds on the edge index are part of the order relation. -/
def minus (a b i : Nat) : Prop := a < i ∧ i ≤ a + b

/-- Reflexive, transitive closure of the oriented edges on the path.
Outside vertices have only reflexive comparisons. -/
inductive Below (a b c : Nat) : Nat → Nat → Prop
  | refl (i : Nat) : Below a b c i i
  | plus {i : Nat} (h₁ : 1 ≤ i) (h₂ : i < a+b+c+1) (h : ¬ minus a b i) :
      Below a b c i (i+1)
  | neg {i : Nat} (h₁ : 1 ≤ i) (h₂ : i < a+b+c+1) (h : minus a b i) :
      Below a b c (i+1) i
  | trans {i j k : Nat} (h : Below a b c i j) (g : Below a b c j k) :
      Below a b c i k

/-- Membership of a vertex in a specified interval. -/
def inside (l r i : Nat) : Prop := l ≤ i ∧ i ≤ r

/-- Interval closed under predecessors. -/
def ideal (a b c l r : Nat) : Prop :=
  ∀ i j, Below a b c i j → inside l r j → inside l r i

/-- Give each mark in the list the same underlying sign. -/
def block (l r : Nat) := List.range' l (r+1-l)

/-- A nonempty connected vertex set in a path is a closed interval. -/
def hasSize (a b c d : Nat) : Prop :=
  ∃ l r, 1 ≤ l ∧ l ≤ r ∧ r ≤ a+b+c+1 ∧ ideal a b c l r ∧ (block l r).length = d

end PathPeriods.Intervals

namespace PathPeriods.Single

variable {a m r d p j : ℕ}

/-- Move 2(r+1) to the right so that the congruence is valid also at r = 0, 1. -/
def Congruence (r d : ℕ) : Prop :=
  (r + 1) * r ≡ r * d + (r + 1) * 2 [MOD 2 * d]

/-- Arithmetic test for a missing supported order. -/
def Candidate (a m d : ℕ) : Prop :=
  1 < d ∧ a + m + 2 = 2 * d ∧ d ≠ m + 1 ∧ Congruence (m % d) d

theorem verifyD_candidate_large (hm : 3 ≤ m) (hd : m + 1 < d) :
    Candidate a m d ↔ a + m + 2 = 2 * d ∧ (m + 1) * (m - 2) ≡ m * d [MOD 2 * d] := by sorry

/-- Conversely, a prime-power candidate at the last possible arm length
forces the parameters of the preceding family. -/
theorem verifyD_sharp_iff (hm : 3 ≤ m) (hp : p.Prime) :
    Candidate (5 * m + 4) m (p ^ j) ↔
      p = 3 ∧ ∃ k, 2 ≤ k ∧ m = 3 ^ k - 1 ∧ j = k + 1 := by sorry

/-- For odd m ≥ 5 the product itself is an admissible order above m+1. -/
theorem verifyD_odd_family (hm : 5 ≤ m) (ho : Odd m) :
    0 < 2 * m ^ 2 - 3 * m - 6 ∧ m + 1 < (m + 1) * (m - 2) ∧
      Candidate (2 * m ^ 2 - 3 * m - 6) m ((m + 1) * (m - 2)) := by sorry

/-- The order from the odd family is unique and cannot be a prime power. -/
theorem verifyD_odd_family_not_power (hm : 5 ≤ m) (ho : Odd m) (hp : p.Prime) :
    ¬ Candidate (2 * m ^ 2 - 3 * m - 6) m (p ^ j) := by sorry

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

/-- An omitted prime power lowers the lcm by exactly its prime base. -/
theorem verifyD_prime_ratio (hm : 3 ≤ m) (hp : p.Prime) (hj : 0 < j)
    (h : Candidate a m (p^j)) : D a m = p * T a m := by sorry

theorem verifyD_linear_lcm (hm : 3 ≤ m) (ha : 5 * m + 5 ≤ a) : D a m = T a m := by sorry

theorem verifyD_sharp_lcm (k : ℕ) (hk : 2 ≤ k) :
    D (5 * (3 ^ k - 1) + 4) (3 ^ k - 1) = 3 * T (5 * (3 ^ k - 1) + 4) (3 ^ k - 1) := by sorry

theorem verifyD_odd_lcm (hm : 5 ≤ m) (ho : Odd m) :
    D (2 * m ^ 2 - 3 * m - 6) m = T (2 * m ^ 2 - 3 * m - 6) m := by sorry

/-- A quadratic bound for every candidate, including composite orders. -/
theorem verifyD_quadratic (hm : 3 ≤ m) (h : Candidate a m d) :
    a ≤ 2 * m ^ 2 - 3 * m - 6 := by sorry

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

namespace PathPeriods.Quasi

open Polynomial Poles
variable {t k : ℕ} {A B : ℂ[X]} {F : PowerSeries ℂ}

/-- Residue r is parametrized as r+j*t, with j starting at zero. -/
def HasPeriod (f : ℕ → ℂ) (t : ℕ) : Prop :=
  0 < t ∧ ∃ p : ℕ → ℂ[X], ∀ r < t, ∀ j : ℕ, f (r + j * t) = eval (j : ℂ) (p r)

end PathPeriods.Quasi

namespace PathPeriods.Count

open Polynomial
open scoped Classical

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Lists are read right to left, so each block is weakly increasing here. -/
def box (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (Finset.range (B+1)).biUnion (fun x => (box B k).image (List.cons x))

/-- Nondecreasing k-tuples of fixed sum. -/
def rows (k N : ℕ) : Finset (List ℕ) :=
  (box N k).filter (fun l => l.sum = N ∧ l.Pairwise (· ≤ ·))

theorem mem_box {B k : ℕ} {l : List ℕ} :
    l ∈ box B k ↔ l.length = k ∧ ∀ x ∈ l, x ≤ B := by
  induction k generalizing l with
  | zero => cases l <;> simp [box]
  | succ k ih =>
    cases l with
    | nil => simp [box]
    | cons a l =>
      simp only [box, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, ih,
        List.cons.injEq, List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
      constructor
      · rintro ⟨x,hx,t,⟨hl,ht⟩,rfl,rfl⟩
        exact ⟨hl, Nat.lt_succ_iff.mp hx, ht⟩
      · rintro ⟨hl,hx,ht⟩
        exact ⟨a,Nat.lt_succ_iff.mpr hx,l,⟨hl,ht⟩,rfl,rfl⟩

theorem mem_rows {k N : ℕ} {l : List ℕ} :
    l ∈ rows k N ↔ l.length = k ∧ l.sum = N ∧ l.Pairwise (· ≤ ·) := by
  rw [rows, Finset.mem_filter, mem_box]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, ?_⟩
  rintro ⟨hl,rfl,hp⟩
  exact ⟨⟨hl,fun _ h => List.le_sum_of_mem h⟩, rfl,hp⟩

/-- A pair of lists, one for each arm. -/
abbrev Blocks := List ℕ × List ℕ

/-- The left minimum exceeds the right maximum, violating the middle edge. -/
def violates (p : Blocks) : Prop := ∀ x ∈ p.1, ∀ y ∈ p.2, y < x

end PathPeriods.Count

namespace PathPeriods.Fibres

/-- A label list has one entry per vertex and satisfies all marked inequalities. -/
def Fits : List Bool → List Nat → Prop
  | [], [_] => True
  | s :: signs, x :: y :: ys =>
      (if s then y ≤ x else x ≤ y) ∧ Fits signs (y :: ys)
  | _, _ => False

/-- Fibres.word -/
def word (a b c : Nat) : List Bool :=
  List.replicate a true ++ (List.replicate b false ++ List.replicate c true)

end PathPeriods.Fibres

namespace PathPeriods.ExceptionalCount

open Polynomial
open scoped Classical

/-- A weighted set equipped with its finite fibres. -/
structure Family (α : Type) where
  valid : α → Prop
  weight : α → ℕ
  fibre : ℕ → Finset α
  mem : ∀ {x N}, x ∈ fibre N ↔ valid x ∧ weight x = N

namespace Family
variable {α β : Type}
/-- Combine two weighted families, adding their weights. -/
def prod (f : Family α) (g : Family β) : Family (α × β) where
  valid x := f.valid x.1 ∧ g.valid x.2
  weight x := f.weight x.1 + g.weight x.2
  fibre N := (Finset.antidiagonal N).biUnion fun p => f.fibre p.1 ×ˢ g.fibre p.2
  mem := by
    intro x N
    simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_product, f.mem,g.mem]
    constructor
    · rintro ⟨i,hi,⟨hf,hfi⟩,hg,hgi⟩
      exact ⟨⟨hf,hg⟩,by rw [hfi,hgi,hi]⟩
    · rintro ⟨⟨hf,hg⟩,h⟩
      exact ⟨(f.weight x.1,g.weight x.2),h,⟨hf,rfl⟩,hg,rfl⟩
end Family

/-- A free weakly increasing list contributes 1/Q_k. -/
def arm (k : ℕ) : Family (List ℕ) where
  valid l := l.length = k ∧ l.Pairwise (· ≤ ·)
  weight l := l.sum
  fibre := Count.rows k
  mem := by
    intro l N
    rw [Count.mem_rows]
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

end PathPeriods.ExceptionalCount

namespace PathPeriods.SingleCount

open Polynomial
open Count (Blocks violates)
open ExceptionalCount (arm Family)
open scoped Classical

/-- Independent weak chains in reverse order within each block. -/
def pairSet (k m N : ℕ) : Finset Blocks := ((arm k).prod (arm m)).fibre N

/-- Pairs satisfying the constraint across the cut. -/
def good (a m N : ℕ) := (pairSet (a+1) m N).filter (fun p => ¬violates p)

/-- Weight series for admissible pairs. -/
def path (a m : ℕ) : PowerSeries ℂ := PowerSeries.mk (fun N => (good a m N).card)

/-- An identity of formal series, requiring no separate construction of a
Gaussian polynomial. All positive block lengths are allowed. -/
theorem verifyD_formula (a m : ℕ) (hm : 0 < m) :
    path a m * ((Poles.Q ℂ (a+1) * Poles.Q ℂ m * Poles.Q ℂ (a+m+1) : ℂ[X]) : PowerSeries ℂ) =
      ((Poles.Q ℂ (a+m+1) - X^(a+1) * Poles.Q ℂ (a+1) * Poles.Q ℂ m : ℂ[X]) :
        PowerSeries ℂ) := by sorry

/-- Concatenate the two blocks in path order. -/
def read (p : Blocks) := p.1.reverse ++ p.2.reverse

/-- All admissible label lists of total weight N. -/
def labels (a m N : ℕ) : Finset (List ℕ) := (good a m N).image read

theorem verifyD_mem_labels {a m N : ℕ} {l : List ℕ} (hm : 0 < m) :
    l ∈ labels a m N ↔ Fibres.Fits (Fibres.word a 1 (m-1)) l ∧ l.sum = N := by sorry

end PathPeriods.SingleCount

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

namespace PathPeriods.PathGeometry

open Geometry Intervals

/-- Vertices of a path with one more vertex than signs. -/
abbrev V (a b c : ℕ) := Fin (a+b+c+1)

/-- Edge positions are one-based. The underlying vertices start at zero. -/
def edge (a b c : ℕ) (i j : V a b c) : Prop :=
  (i.val+1 = j.val ∧ ¬ minus a b (i.val+1)) ∨
  (j.val+1 = i.val ∧ minus a b (j.val+1))

end PathPeriods.PathGeometry

namespace PathPeriods.SingleFull

open Polynomial Poles Quasi SingleGaussian
variable {a m d t : ℕ}

theorem verifyD_large (hm : 3 ≤ m) (d : ℕ) (hi : a+m+1 < 2*d)
    (hl : d ≤ a+m+1) :
    (∃ z : ℂ, IsPrimitiveRoot z d ∧ (G (a+1) m).eval z ≠ z^(a+1)) ↔
      Intervals.hasSize a 1 (m-1) d ∧ ¬ Single.Candidate a m d := by sorry

/-- Number of labels of weight N on the one-minus path. -/
def count (a m N : ℕ) : ℂ := (SingleCount.labels a m N).card

theorem verifyD_series (a : ℕ) (hm : 0 < m) :
    SingleCount.path a m * (Q ℂ (a+m+1) : PowerSeries ℂ) =
      ((G (a+1) m - X^(a+1) : ℂ[X]) : PowerSeries ℂ) := by sorry

theorem verifyD_period_iff (hm : 3 ≤ m) :
    HasPeriod (count a m) t ↔ 0 < t ∧ Single.T a m ∣ t := by sorry

theorem verifyD_least_period (hm : 3 ≤ m) :
    HasPeriod (count a m) (Single.T a m) ∧
    ∀ t, HasPeriod (count a m) t → Single.T a m ≤ t := by sorry

theorem verifyD_clears (hm : 3 ≤ m) :
    (∀ x : PathGeometry.V a 1 (m-1) → ℝ,
      Geometry.Vertex (PathGeometry.edge a 1 (m-1)) x → Geometry.Clears t x) ↔
    Single.D a m ∣ t := by sorry

theorem verifyD_missing_iff (hm : 3 ≤ m) (hd : 0 < d) (hle : d ≤ a+m+1) :
    (Intervals.hasSize a 1 (m-1) d ∧
     ¬ ∃ z : ℂ, IsPrimitiveRoot z d ∧
       rootMultiplicity z (G (a+1) m - X^(a+1)) < rootMultiplicity z (Q ℂ (a+m+1))) ↔
      Single.Candidate a m d := by sorry

end PathPeriods.SingleFull

namespace PathPeriods.SingleProfile

open Polynomial
open Poles SingleGaussian
open scoped Classical
variable {a A d m : ℕ} {z : ℂ}

/-- The two residue endpoints. A is the size of the left chain. -/
def Drop (A m d : ℕ) : Prop :=
  (m/d = 0 ∨ m/d = (A+m)/d) ∧ 0 < m%d ∧
  ((A+m)%d = m%d ∨ ((A+m)%d = d-1 ∧ Single.Congruence (m%d) d))

theorem verifyD_root_iff (hA : 0 < A) (hm : 0 < m) (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d) :
    (G A m).eval z = z^A ↔ Drop A m d := by sorry

/-- The reduced pole multiplicity, including order one and d > A+m. -/
def mult (A m d : ℕ) : ℕ :=
  if Drop A m d then (A+m)/d - 1 else (A+m)/d

theorem verifyD_at_order_one (A m : ℕ) : mult A m 1 = A+m := by sorry

theorem verifyD_poles (hm : 3 ≤ m) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (Q ℂ (a+m+1)) -
      rootMultiplicity z (G (a+1) m - X^(a+1)) = mult (a+1) m d := by sorry

/-- The multiplicity formula for a rational presentation of the actual counting series. -/
theorem verifyD_series_poles (a : ℕ) (hm : 3 ≤ m) :
    SingleCount.path a m * (Q ℂ (a+m+1) : PowerSeries ℂ) =
      ((G (a+1) m - X^(a+1) : ℂ[X]) : PowerSeries ℂ) ∧
    ∀ (d : ℕ), 0 < d → ∀ z : ℂ, IsPrimitiveRoot z d →
      rootMultiplicity z (Q ℂ (a+m+1)) -
        rootMultiplicity z (G (a+1) m - X^(a+1)) = mult (a+1) m d := by sorry

end PathPeriods.SingleProfile
