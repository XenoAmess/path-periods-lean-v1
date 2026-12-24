module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace PathPeriods.Exceptional

variable {a k d : Nat}

/-- The index of the numerator factor. -/
def S (a k : Nat) : Nat := (a+2) + (k+2)

end PathPeriods.Exceptional

namespace PathPeriods.Geometry

open scoped Classical
variable {V : Type*} [Fintype V]

/-- A lower ideal, closed under taking predecessors along edges. -/
def Ideal (E : V → V → Prop) (I : Finset V) : Prop :=
  ∀ i j, E i j → j ∈ I → i ∈ I

/-- Every cut of the induced graph with no crossing edge is trivial. -/
def Connected (E : V → V → Prop) (I : Finset V) : Prop :=
  ∀ P : V → Prop, (∀ i j, E i j → i ∈ I → j ∈ I → (P i ↔ P j)) →
    ∀ i ∈ I, ∀ j ∈ I, P i → P j

end PathPeriods.Geometry

namespace PathPeriods.PathGeometry

open Geometry

/-- Vertices of a path with one more vertex than signs. -/
abbrev V (a b c : ℕ) := Fin (a+b+c+1)

/-- Interval in one-based vertex coordinates. -/
def segment (a b c l r : ℕ) : Finset (V a b c) :=
  Finset.univ.filter (fun i => l ≤ i.val+1 ∧ i.val+1 ≤ r)

end PathPeriods.PathGeometry

namespace PathPeriods.ExceptionalGeometry

open Geometry Exceptional
variable {a k l r d m : ℕ}

/-- Vertices start at zero. There are a+k+3 vertices, or S-1. -/
abbrev V (a k : ℕ) := PathGeometry.V a 2 k

/-- Edge positions start at one. The last k edges, and edge a+1, are negative. -/
def minus (a i : ℕ) : Prop := i = a+1 ∨ a+3 ≤ i

/-- Directed cover edges. A plus points from the left endpoint to the right. -/
def edge (a k : ℕ) (i j : V a k) : Prop :=
  (i.val+1 = j.val ∧ ¬ minus a (i.val+1)) ∨
  (j.val+1 = i.val ∧ minus a (j.val+1))

end PathPeriods.ExceptionalGeometry

namespace PathPeriods.ExceptionalIdeals

open Geometry ExceptionalGeometry
variable {a k : ℕ}

/-- The two lists of short intervals, two overlapping intervals, valley, full path. -/
abbrev Idx (a k : ℕ) := Fin a ⊕ Fin k ⊕ Bool ⊕ Bool

/-- The ideal crossing the left bend. -/
abbrev lhs : Idx a k := .inr (.inr (.inl false))

/-- The ideal crossing the right bend. -/
abbrev rhs : Idx a k := .inr (.inr (.inl true))

/-- Singleton at the intersection. -/
abbrev valley : Idx a k := .inr (.inr (.inr false))

/-- The full path. -/
abbrev whole : Idx a k := .inr (.inr (.inr true))

/-- Inclusive endpoints in the one-based convention of the paper. -/
def ends : Idx a k → ℕ × ℕ
  | .inl j => (1,j.val+1)
  | .inr (.inl j) => (a+2+k+1-j.val,a+2+k+1)
  | .inr (.inr (.inl false)) => (1,a+2)
  | .inr (.inr (.inl true)) => (a+2,a+2+k+1)
  | .inr (.inr (.inr false)) => (a+2,a+2)
  | .inr (.inr (.inr true)) => (1,a+2+k+1)

/-- The connected ideal with the prescribed endpoints. -/
def gen (i : Idx a k) := PathGeometry.segment a 2 k (ends i).1 (ends i).2

theorem verifyJ_mem (i : Idx a k) (v : V a k) :
    v ∈ gen i ↔ (ends i).1 ≤ v.val+1 ∧ v.val+1 ≤ (ends i).2 := by sorry

/-- A nonempty connected ideal. -/
def Good (I : Finset (V a k)) : Prop :=
  I.Nonempty ∧ Ideal (edge a k) I ∧ Connected (edge a k) I

theorem verifyJ_injective : Function.Injective (gen (a:=a) (k:=k)) := by sorry

theorem verifyJ_exhaustive {I : Finset (V a k)} (h : Good I) : ∃ i : Idx a k, gen i = I := by sorry

/-- An interval of d vertices with no incoming edge exists. -/
def size : Idx a k → ℕ
  | .inl j => j.val+1
  | .inr (.inl j) => j.val+1
  | .inr (.inr (.inl false)) => a+2
  | .inr (.inr (.inl true)) => k+2
  | .inr (.inr (.inr false)) => 1
  | .inr (.inr (.inr true)) => a+2+k+1

/-- A size-preserving enumeration, even if several sizes coincide. -/
theorem verifyJ_cardinality (i : Idx a k) : (gen i).card = size i := by sorry

theorem verifyJ_sizes (a k : ℕ) :
    ∃ e : Idx a k ≃ {I : Finset (V a k) // Good I}, ∀ i, (e i).val.card = size i := by sorry

theorem verifyJ_union_inter (a k : ℕ) :
    gen (a:=a) (k:=k) lhs ∪ gen rhs = gen whole ∧
    gen (a:=a) (k:=k) lhs ∩ gen rhs = gen valley := by sorry

/-- The two ideals intersect and neither contains the other. -/
def Cross (i j : Idx a k) : Prop :=
  (gen i ∩ gen j).Nonempty ∧ ¬ gen i ⊆ gen j ∧ ¬ gen j ⊆ gen i

theorem verifyJ_cross_iff (i j : Idx a k) :
    Cross i j ↔ (i = lhs ∧ j = rhs) ∨ (i = rhs ∧ j = lhs) := by sorry

end PathPeriods.ExceptionalIdeals

namespace PathPeriods.Count

open Polynomial
open scoped Classical

/-- Lists are read right to left, so each block is weakly increasing here. -/
def box (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (Finset.range (B+1)).biUnion (fun x => (box B k).image (List.cons x))

/-- Nondecreasing k-tuples of fixed sum. -/
def rows (k N : ℕ) : Finset (List ℕ) :=
  (box N k).filter (fun l => l.sum = N ∧ l.Pairwise (· ≤ ·))

theorem mem_box {B k : ℕ} {l : List ℕ} :
    l ∈ box B k ↔ l.length = k ∧ ∀ x ∈ l, x ≤ B := by sorry

theorem mem_rows {k N : ℕ} {l : List ℕ} :
    l ∈ rows k N ↔ l.length = k ∧ l.sum = N ∧ l.Pairwise (· ≤ ·) := by sorry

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

namespace PathPeriods.ExceptionalCount

open Polynomial Exceptional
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

/-- Multiplicity one at every nonnegative multiple of d. -/
def ray (d : ℕ) (hd : 0 < d) : Family ℕ where
  valid _ := True
  weight x := d*x
  fibre N := (Finset.range (N+1)).filter (fun x => d*x = N)
  mem := by
    intro x N
    rw [Finset.mem_filter,Finset.mem_range]
    refine ⟨fun h => ⟨trivial,h.2⟩,?_⟩
    rintro ⟨_,rfl⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_mul_of_pos_left x hd),rfl⟩

/-- Two geometric factors, prior to removing their shifted overlap. -/
def grid (a k : ℕ) := (ray (a+2) (by omega)).prod (ray (k+2) (by omega))

theorem grid_mem {a k N : ℕ} {x : ℕ × ℕ} :
    x ∈ (grid a k).fibre N ↔ (a+2)*x.1 + (k+2)*x.2 = N := by sorry

/-- Both coordinates are positive. -/
def both (p : ℕ × ℕ) : Prop := 0 < p.1 ∧ 0 < p.2

/-- Weighted lattice points on the union of the two coordinate axes. -/
def axes (a k : ℕ) : Family (ℕ × ℕ) where
  valid p := p.1 = 0 ∨ p.2 = 0
  weight p := (a+2)*p.1 + (k+2)*p.2
  fibre N := ((grid a k).fibre N).filter fun x => ¬both x
  mem := by
    intro p N
    rw [Finset.mem_filter,grid_mem,both]
    omega

/-- Parameters for the arms and the four coordinates of the central part. -/
abbrev Param := (List ℕ × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))

/-- Parameters ((l,r),((u,v),(d,e))) have x=d+u, y=d+v and z=d+u+v+e.
The two chains store differences from the corresponding end labels x and y. -/
def params (a k : ℕ) : Family Param :=
  ((arm a).prod (arm k)).prod
    ((axes a k).prod ((ray (S a k - 1) (by unfold S; omega)).prod (ray 1 (by decide))))

/-- The a labels strictly left of x, the k labels strictly right of y,
and the three successive labels x,z,y. Lists run outwards from x and y. -/
structure Row where
  left : List ℕ
  right : List ℕ
  x : ℕ
  z : ℕ
  y : ℕ
  deriving DecidableEq

def Row.read (p : Row) : List ℕ := p.left.reverse ++ p.x :: p.z :: p.y :: p.right

/-- Add x to each entry. -/
def raise (x : ℕ) (l : List ℕ) := l.map (fun j => x+j)

/-- Construct the vertex labels from the arm and central parameters. -/
def decode : Param → Row
  | ((l,r),((u,v),(d,e))) =>
      ⟨raise (d+u) l,raise (d+v) r,d+u,d+u+v+e,d+v⟩

/-- Exhaustive finite set of the antitone labellings of total weight N. -/
def labellings (a k N : ℕ) : Finset Row := ((params a k).fibre N).image decode

/-- Series enumerating admissible rows by total weight. -/
def path (a k : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => (labellings a k N).card)

/-- All admissible label lists of total weight N. -/
def labels (a k N : ℕ) : Finset (List ℕ) := (labellings a k N).image Row.read

end PathPeriods.ExceptionalCount

namespace PathPeriods.ExceptionalMap

open ExceptionalIdeals ExceptionalGeometry
open scoped Classical
variable {a k : ℕ}
variable {R : Type} [AddCommMonoid R]

/-- Left central vertex. -/
abbrev x (a k : ℕ) : V a k := ⟨a,by omega⟩

/-- Middle vertex. -/
abbrev z (a k : ℕ) : V a k := ⟨a+1,by omega⟩

/-- Right central vertex. -/
abbrev y (a k : ℕ) : V a k := ⟨a+2,by omega⟩

/-- Outer endpoint of a left edge. -/
abbrev lo (j : Fin a) : V a k := ⟨j.val,by omega⟩

/-- Inner endpoint of a left edge. -/
abbrev li (j : Fin a) : V a k := ⟨j.val+1,by omega⟩

/-- Outer endpoint of a right edge. -/
abbrev ro (j : Fin k) : V a k := ⟨a+2+k-j.val,by omega⟩

/-- Inner endpoint of a right edge. -/
abbrev ri (j : Fin k) : V a k := ⟨a+2+k-(j.val+1),by omega⟩

/-- Sum of the actual ideal indicators with the given coefficients. -/
def image {R : Type} [AddCommMonoid R] (c : Idx a k → R) (v : V a k) :=
  ∑ i, if v ∈ gen i then c i else 0

/-- Multiple of the relation from the intersection and union of the two crossing ideals. -/
def relation (r : ℝ) : Idx a k → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => r
  | .inr (.inr (.inr _)) => -r

/-- The full real kernel is spanned by lhs + rhs - valley - whole. -/
theorem verifyJ_kernel (c : Idx a k → ℝ) :
    image c = 0 ↔ ∃ r : ℝ, c = relation r := by sorry

/-- An order-reversing natural-valued labeling. -/
def Label (p : V a k → ℕ) : Prop := ∀ i j, edge a k i j → p j ≤ p i

theorem verifyJ_feasible (c : Idx a k → ℕ) : Label (image c) := by sorry

theorem verifyJ_weight (c : Idx a k → ℕ) :
    ∑ v, image c v = ∑ i, size i * c i := by sorry

end PathPeriods.ExceptionalMap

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

namespace PathPeriods.ExceptionalNormal

open ExceptionalIdeals ExceptionalGeometry ExceptionalMap
open scoped Classical
variable {a k : ℕ}

/-- A normal expression never uses both of the incomparable overlapping ideals. -/
def Normal (c : Idx a k → ℕ) : Prop := c lhs = 0 ∨ c rhs = 0

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Read off multiplicities from the labels by taking differences. -/
def recover (p : V a k → ℕ) : Idx a k → ℕ
  | .inl j => p (lo j) - p (li j)
  | .inr (.inl j) => p (ro j) - p (ri j)
  | .inr (.inr (.inl false)) => p (x a k) - p (y a k)
  | .inr (.inr (.inl true)) => p (y a k) - p (x a k)
  | .inr (.inr (.inr false)) => p (z a k) - max (p (x a k)) (p (y a k))
  | .inr (.inr (.inr true)) => min (p (x a k)) (p (y a k))

theorem verifyJ_normal (p : V a k → ℕ) : Normal (recover p) := by sorry

theorem verifyJ_image_recover {p : V a k → ℕ} (hp : Label p) : image (recover p) = p := by sorry

/-- Subtract the smaller coefficient from both and give it to intersection and union. -/
def reduce (c : Idx a k → ℕ) (i : Idx a k) :=
  let t := min (c lhs) (c rhs)
  if i = lhs ∨ i = rhs then c i - t
  else if i = valley ∨ i = whole then c i + t else c i

theorem verifyJ_recover_image (c : Idx a k → ℕ) : recover (image c) = reduce c := by sorry

theorem verifyJ_same (c : Idx a k → ℕ) : image (reduce c) = image c := by sorry

theorem verifyJ_fixed {c : Idx a k → ℕ} (hc : Normal c) : recover (image c) = c := by sorry

theorem verifyJ_unique (p : V a k → ℕ) :
    Label p ↔ ∃! c : Idx a k → ℕ, Normal c ∧ image c = p := by sorry

/-- The weight used in counting monomials is the sum of the labels. -/
def wt (c : Idx a k → ℕ) := ∑ i, size i * c i

theorem verifyJ_wt_le (c : Idx a k → ℕ) (i : Idx a k) : c i ≤ wt c := by sorry

/-- Nonnegative multiplicity vectors at fixed total weight. -/
def fibre (a k N : ℕ) : Finset (Idx a k → ℕ) :=
  (Fintype.piFinset (fun _ => Finset.range (N+1))).filter (fun c => wt c = N)

theorem verifyJ_mem_fibre {c : Idx a k → ℕ} {N : ℕ} :
    c ∈ fibre a k N ↔ wt c = N := by sorry

/-- Attach false to each sign so every inequality is weak. -/
def weak (a k : ℕ) := IdealCount.F (edge a k) (fun _ _ => false) Finset.univ

theorem verifyJ_count (a k N : ℕ) :
    PowerSeries.coeff N (weak a k) = (((fibre a k N).filter Normal).card : ℂ) := by sorry

end PathPeriods.ExceptionalNormal

namespace PathPeriods.ExceptionalProduct

open ExceptionalIdeals ExceptionalNormal ExceptionalMap Exceptional Poles
open scoped Classical
variable {a k : ℕ}

/-- Count coefficient arrays before identifying arrays with the same image. -/
def series (p : (Idx a k → ℕ) → Prop) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => ((fibre a k N).filter p).card)

theorem verifyJ_wt_add (u v : Idx a k → ℕ) : wt (u+v) = wt u + wt v := by sorry

/-- Translation by u counts the excluded orthant in each weight, even below wt u. -/
theorem verifyJ_shift_count (p : (Idx a k → ℕ) → Prop) (u : Idx a k → ℕ)
    (hp : ∀ c, p (c+u) ↔ p c) (N : ℕ) :
    ((((fibre a k N).filter p).filter (fun c => u ≤ c)).card : ℂ) =
      if wt u ≤ N then (((fibre a k (N-wt u)).filter p).card : ℂ) else 0 := by sorry

theorem verifyJ_remove (p : (Idx a k → ℕ) → Prop) (u : Idx a k → ℕ)
    (hp : ∀ c, p (c+u) ↔ p c) :
    series p * (factor ℂ (wt u) : PowerSeries ℂ) = series (fun c => p c ∧ ¬u ≤ c) := by sorry

/-- Unit multiplicity at the chosen index. -/
def unit (i : Idx a k) : Idx a k → ℕ := fun j => if j = i then 1 else 0

theorem verifyJ_wt_unit (i : Idx a k) : wt (unit i) = size i := by sorry

theorem verifyJ_le_unit (i : Idx a k) (c : Idx a k → ℕ) : unit i ≤ c ↔ 0 < c i := by sorry

/-- The multiplicity vector is supported in the given set. -/
def uses (s : Finset (Idx a k)) (c : Idx a k → ℕ) : Prop :=
  ∀ j, j ∉ s → c j = 0

theorem verifyJ_step (i : Idx a k) (s : Finset (Idx a k)) :
    series (uses (insert i s)) * (factor ℂ (size i) : PowerSeries ℂ) =
      series (uses (s.erase i)) := by sorry

theorem verifyJ_empty (a k : ℕ) : series (a:=a) (k:=k) (uses ∅) = 1 := by sorry

theorem verifyJ_free (s : Finset (Idx a k)) :
    series (uses s) * ((∏ i ∈ s, factor ℂ (size i) : Polynomial ℂ) : PowerSeries ℂ) = 1 := by sorry

/-- Use each of the two crossing ideals once. -/
def pair (a k : ℕ) : Idx a k → ℕ := unit lhs + unit rhs

theorem verifyJ_pair_weight (a k : ℕ) : wt (pair a k) = S a k := by sorry

theorem verifyJ_pair_le (c : Idx a k → ℕ) :
    ¬pair a k ≤ c ↔ ExceptionalNormal.Normal c := by sorry

theorem verifyJ_subtract_once (a k : ℕ) :
    weak a k = series (uses (Finset.univ : Finset (Idx a k))) *
      (factor ℂ (S a k) : PowerSeries ℂ) := by sorry

/-- Denominator before canceling the relation. -/
def denom (a k : ℕ) :=
  Q ℂ a * Q ℂ k * factor ℂ 1 * factor ℂ (a+2) * factor ℂ (k+2) * factor ℂ (S a k-1)

theorem verifyJ_factors (a k : ℕ) :
    ∏ i : Idx a k, factor ℂ (gen i).card = denom a k := by sorry

/-- Derived directly from the ideal indicators, with all multiplicities. -/
theorem verifyJ_product (a k : ℕ) :
    weak a k * (denom a k : PowerSeries ℂ) = (factor ℂ (S a k) : PowerSeries ℂ) := by sorry

/-- Compare the result with the independent two-arm encoding. -/
theorem verifyJ_agree (a k : ℕ) : weak a k = ExceptionalCount.path a k := by sorry

theorem verifyJ_label_count (a k N : ℕ) :
    ((fibre a k N).filter ExceptionalNormal.Normal).card = (ExceptionalCount.labels a k N).card := by sorry

end PathPeriods.ExceptionalProduct
