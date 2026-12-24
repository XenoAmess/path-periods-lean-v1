module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.RootsOfUnity.Complex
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

/-- A positive run, a negative run and a positive run, in that order. -/
def word (a b c : Nat) : List Bool :=
  List.replicate a true ++ (List.replicate b false ++ List.replicate c true)

end PathPeriods.Fibres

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

/-- Two weak chains with k and two vertices and total weight N. -/
def pairs (k N : ℕ) : Finset Blocks :=
  (Finset.antidiagonal N).biUnion fun p => rows k p.1 ×ˢ rows 2 p.2

/-- The left minimum exceeds the right maximum, violating the middle edge. -/
def violates (p : Blocks) : Prop := ∀ x ∈ p.1, ∀ y ∈ p.2, y < x

/-- Labels of the two blocks are stored in reverse order within each block. -/
def labellings (a N : ℕ) := (pairs (a+1) N).filter (fun p => ¬ violates p)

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

/-- Coordinates are nonnegative, so clearing means landing in the natural lattice. -/
def Clears (r : ℕ) (x : V → ℝ) : Prop := ∀ i, ∃ k : ℕ, (r : ℝ) * x i = k

end PathPeriods.Geometry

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

namespace PathPeriods.PathGeometry

open Geometry Intervals

/-- Vertices of a path with one more vertex than signs. -/
abbrev V (a b c : ℕ) := Fin (a+b+c+1)

/-- Edge positions are one-based. The underlying vertices start at zero. -/
def edge (a b c : ℕ) (i j : V a b c) : Prop :=
  (i.val+1 = j.val ∧ ¬ minus a b (i.val+1)) ∨
  (j.val+1 = i.val ∧ minus a b (j.val+1))

end PathPeriods.PathGeometry

namespace PathPeriods.One

/-- Denominator multiplicity in the unreduced product, for positive d. -/
def mult (n d : Nat) : Nat :=
  (n - 3) / d + 2 / d + (if d ∣ n - 1 then 1 else 0) + (if d ∣ n then 1 else 0)

/-- Orders supported by the ideal sizes. -/
def support (n d : Nat) : Prop :=
  d ≤ n - 3 ∨ d ≤ 2 ∨ d ∣ n - 1 ∨ d ∣ n

/-- Orders with a pole after cancellation. -/
def pole (n d : Nat) : Prop :=
  (if d ∣ n + 1 then 1 else 0) < mult n d

/-- Supported orders removed by cancellation. -/
def lost (n d : Nat) : Prop :=
  (4 ≤ d ∧ n + 1 = 2 * d) ∨ (n = 8 ∧ d = 3)

/-- All cancellations, before taking lcms. The exceptional order 3 at n = 8
arises because the first product has exactly one multiple of 3 then. -/
theorem verifyF_cancellation {n d : Nat} (hn : 4 ≤ n) (hd : 0 < d) :
    support n d ∧ ¬ pole n d ↔ lost n d := by sorry

/-- Divisor definition of primality. No external number theory package is used. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ k, k ∣ p → k = 1 ∨ k = p

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Lcm of the selected positive orders up to the inclusive bound. -/
def foldLcm (f : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => if f (n + 1) then Nat.lcm (foldLcm f n) (n + 1) else foldLcm f n

/-- Least common multiple of the connected ideal sizes. -/
def D (n : Nat) := foldLcm (fun d => decide (0 < mult n d)) n

/-- Least common multiple of the positive orders detected by the energy test. -/
def T (n : Nat) :=
  foldLcm (fun d => decide ((if d ∣ n + 1 then 1 else 0) < mult n d)) n

/-- An omitted prime power reduces the lcm by precisely its prime base. -/
theorem verifyF_prime_ratio {n p k : Nat} (hn : 4 ≤ n) (hp : Prime p) (hk : 0 < k)
    (hl : lost n (p ^ k)) : D n = p * T n := by sorry

/-- Any strict reduction forces cancellation of a prime power. -/
theorem verifyF_collapse_iff {n : Nat} (hn : 4 ≤ n) :
    T n < D n ↔ ∃ p k, Prime p ∧ 0 < k ∧ lost n (p ^ k) := by sorry

end PathPeriods.One

namespace PathPeriods.Poles

open Polynomial
variable {K : Type*} [Field K] {d : ℕ} {ζ : K}

/-- One factor of the product Q. -/
def factor (K : Type*) [Field K] (j : ℕ) : K[X] := 1 - X ^ j

/-- The first r factors, indexed from 1. -/
def Q (K : Type*) [Field K] (r : ℕ) : K[X] :=
  ∏ j ∈ Finset.range r, factor K (j + 1)

/-- The descending interval of ℓ factors ending at n. -/
def tail (K : Type*) [Field K] (n ℓ : ℕ) : K[X] :=
  ∏ j ∈ Finset.range ℓ, factor K (n - j)

/-- For three runs one takes m = b + c and n = a + m + 1. -/
def den (K : Type*) [Field K] (a m n c : ℕ) : K[X] :=
  Q K a * Q K m * tail K n (c + 1)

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

/-- Every weak labelling of weight N, including the zero weight. -/
def labels (ss : List Bool) (N : ℕ) :=
  (Count.box N (ss.length+1)).filter (fun xs => Fits ss xs ∧ xs.sum = N)

/-- The number of admissible weak labelings. -/
def counts (ss : List Bool) (N : ℕ) : ℂ := (labels ss N).card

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

namespace PathPeriods.ThreeNumerator

open Polynomial hiding factor
open Poles SingleGaussian

/-- Index the summands by k = c - j, so the omitted exponent increases with k. -/
def rest (a b c k : ℕ) : ℂ[X] :=
  ∏ i ∈ (Finset.range (c+1)).erase k, factor ℂ (a+b+1+i)

/-- Numerator of the three-run series. -/
def H (a b c : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (c+1),
    (-1 : ℂ[X])^k * X^(k*(k+1)/2) * G (c-k) (b+k) * rest a b c k

end PathPeriods.ThreeNumerator

namespace PathPeriods.ThreeSeries

open Polynomial hiding factor
open Poles SingleGaussian Fibres ThreeNumerator

/-- Ordinary generating function of the marked counts, including weight zero. -/
def F (a b c : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (Reverse.counts (word a b c))

end PathPeriods.ThreeSeries

namespace PathPeriods.BlockFull

open Polynomial hiding factor
open Fibres SingleGaussian Poles ThreeNumerator
variable {a b c d : ℕ} {z : ℂ}

/-- Pole order at z for the three-run series. -/
def P (a b c : ℕ) (z : ℂ) :=
  rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c)

end PathPeriods.BlockFull

namespace PathPeriods.Exceptional

variable {a k d : Nat}

/-- The index of the numerator factor. -/
def S (a k : Nat) : Nat := (a+2) + (k+2)

/-- Multiplicity in the unreduced denominator at a primitive d-th root. -/
def W (a k d : Nat) : Nat :=
  a/d + k/d + (if d ∣ a+2 then 1 else 0) + (if d ∣ k+2 then 1 else 0) +
    (if d ∣ S a k - 1 then 1 else 0)

/-- The all-length test for an entire pole to be removed by the numerator. -/
theorem verifyF_cancellation (a k : Nat) (hd : 1 < d) :
    d ∣ S a k ∧ W a k d = 1 ↔
    d ∣ S a k ∧ (a+2)%d ≠ 0 ∧
      S a k / d = 2 + (if (a+2)%d = 1 then 1 else 0) +
        (if (a+2)%d = d-1 then 1 else 0) := by sorry

theorem verifyF_fixed_m {m : Nat} (hm : 2 ≤ m) (hd : 1 < d) (ha : 2*(m+1) ≤ a) :
    d ∣ a+2+m ∧ W a (m-2) d = 1 ↔ a+2+m = 2*d := by sorry

/-- An alternative test without a quotient. The last case comes only from
counting both boundary indicators at d = 2. -/
theorem verifyF_cancellation_cases (a k : Nat) (hd : 1 < d) :
    d ∣ S a k ∧ W a k d = 1 ↔
      (S a k = 2*d ∧ 1 < (a+2)%d ∧ (a+2)%d < d-1) ∨
      (S a k = 3*d ∧ 2 < d ∧ ((a+2)%d = 1 ∨ (a+2)%d = d-1)) ∨
      (S a k = 8 ∧ d = 2 ∧ (a+2)%d = 1) := by sorry

theorem verifyF_no_larger_multiple {e : Nat} (hd : 1 < d) (hc : d ∣ S a k ∧ W a k d = 1)
    (hde : d ∣ e) (hlt : d < e) : W a k e = 0 := by sorry

/-- Every nontrivial proper divisor of a cancelled order survives. -/
theorem verifyF_proper_divisor {e : Nat} (hd : 1 < d) (hc : d ∣ S a k ∧ W a k d = 1)
    (he : 1 < e) (hed : e ∣ d) (hlt : e < d) : 1 < W a k e := by sorry

/-- The threshold in fixed_m is optimal for each m. One step below it,
the order m+1 vanishes through the case S = 3d. -/
theorem verifyF_sharp {m : Nat} (hm : 2 ≤ m) :
    (m+1) ∣ S (2*m+1) (m-2) ∧ W (2*m+1) (m-2) (m+1) = 1 ∧
      S (2*m+1) (m-2) ≠ 2*(m+1) := by sorry

end PathPeriods.Exceptional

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
    x ∈ (grid a k).fibre N ↔ (a+2)*x.1 + (k+2)*x.2 = N := by
  rw [Family.mem]
  exact ⟨fun h => h.2,fun h => ⟨⟨trivial,trivial⟩,h⟩⟩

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

/-- All lengths, including a=0 or k=0. -/
theorem verifyF_formula (a k : ℕ) :
    path a k *
      ((Poles.Q ℂ a * Poles.Q ℂ k * Poles.factor ℂ 1 *
        Poles.factor ℂ (a+2) * Poles.factor ℂ (k+2) *
        Poles.factor ℂ (S a k-1) : ℂ[X]) : PowerSeries ℂ) =
      (Poles.factor ℂ (S a k) : PowerSeries ℂ) := by sorry

/-- The sign word with a single minus-before-plus pair. -/
def word (a k : ℕ) : List Bool :=
  List.replicate a true ++ false :: true :: List.replicate k false

/-- All admissible label lists of total weight N. -/
def labels (a k N : ℕ) : Finset (List ℕ) := (labellings a k N).image Row.read

theorem verifyF_mem_labels {a k N : ℕ} {l : List ℕ} :
    l ∈ labels a k N ↔ Fibres.Fits (word a k) l ∧ l.sum = N := by sorry

theorem verifyF_coeff_labels (a k N : ℕ) :
    PowerSeries.coeff N (path a k) = (labels a k N).card := by sorry

end PathPeriods.ExceptionalCount

namespace PathPeriods.ExceptionalPeriod

open PathPeriods.Exceptional
variable {a k d e p q i j t : ℕ}

/-- Arithmetic criterion for loss of an order. -/
def Lost (a k d : ℕ) : Prop :=
  1 < d ∧ d ∣ S a k ∧ W a k d = 1

/-- Least common multiple of the connected ideal sizes. -/
def D (a k : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (0 < W a k d)) (S a k - 1)

/-- Least common multiple of the positive orders detected by the energy test. -/
def T (a k : ℕ) : ℕ :=
  One.foldLcm (fun d => decide ((if d ∣ S a k then 1 else 0) < W a k d)) (S a k - 1)

/-- At most one ordered pair of prime base and exponent can be lost.
The positivity of the exponents follows from the definition of Lost. -/
theorem verifyF_power_unique (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hi : Lost a k (p^i)) (hj : Lost a k (q^j)) : p = q ∧ i = j := by sorry

theorem verifyF_ratio_long_arm (hp : Nat.Prime p) (ha : 2*(k+2+1) ≤ a) :
    D a k / T a k = p ↔ ∃ i, 0 < i ∧ S a k = 2 * p^i := by sorry

/-- Every fixed exceptional suffix admits arbitrarily large ratios arbitrarily
far out in the range where only the half-index can disappear. -/
theorem verifyF_unbounded (k B N : ℕ) :
    ∃ a, N ≤ a ∧ 2*(k+2+1) ≤ a ∧ B < D a k / T a k := by sorry

/-- One step before the threshold, a prime m+1 already gives ratio m+1. -/
theorem verifyF_sharp_ratio {m : ℕ} (hm : 2 ≤ m) (hp : Nat.Prime (m+1)) :
    D (2*m+1) (m-2) / T (2*m+1) (m-2) = m+1 := by sorry

end PathPeriods.ExceptionalPeriod

namespace PathPeriods.ExceptionalSeries

open Polynomial Poles Quasi Exceptional
variable {a k d t r : ℕ} {ζ : ℂ} {F : PowerSeries ℂ}

/-- Unreduced denominator, retaining the factor 1-X. -/
def denom (a k : ℕ) : ℂ[X] :=
  Q ℂ a * Q ℂ k * factor ℂ 1 * factor ℂ (a+2) * factor ℂ (k+2) *
    factor ℂ (S a k - 1)

/-- A supported primitive root disappears exactly in the residue cases
of the arithmetic classification. The order-two correction is retained. -/
theorem verifyF_missing_iff (a k : ℕ) (hd : 1 < d) (hζ : IsPrimitiveRoot ζ d) :
    0 < rootMultiplicity ζ (denom a k) ∧
      rootMultiplicity ζ (denom a k) ≤ rootMultiplicity ζ (factor ℂ (S a k)) ↔
      (S a k = 2*d ∧ 1 < (a+2)%d ∧ (a+2)%d < d-1) ∨
      (S a k = 3*d ∧ 2 < d ∧ ((a+2)%d = 1 ∨ (a+2)%d = d-1)) ∨
      (S a k = 8 ∧ d = 2 ∧ (a+2)%d = 1) := by sorry

end PathPeriods.ExceptionalSeries

namespace PathPeriods.IntroExamples

open Polynomial hiding factor
open Poles Exceptional ExceptionalPeriod BlockFull

/-- For the suffix -+, the two counts use the same word, including at weight zero. -/
theorem verifyF_series_eq (a : ℕ) :
    ThreeSeries.F a 1 1 = ExceptionalCount.path a 0 := by sorry

/-- The collected three-run numerator for this suffix has just two terms. -/
theorem verifyF_numerator (a : ℕ) : ThreeNumerator.H a 1 1 = factor ℂ (S a 0) := by sorry

/-- A missing order is tested at an arbitrary primitive root, with support
witnessed by an actual ideal size. This includes the order one. -/
theorem verifyF_missing_iff {a d : ℕ} {z : ℂ} (ha : 6 ≤ a) (hd : 0 < d)
    (hz : IsPrimitiveRoot z d) :
    (∃ k, Intervals.hasSize a 1 1 k ∧ d ∣ k) ∧ P a 1 1 z = 0 ↔ a+4 = 2*d := by sorry

theorem verifyF_six :
    D 6 0 = 360 ∧ T 6 0 = 72 ∧
    ∀ (d : ℕ) (z : ℂ), 0 < d → IsPrimitiveRoot z d →
      ((∃ k, Intervals.hasSize 6 1 1 k ∧ d ∣ k) ∧ P 6 1 1 z = 0 ↔ d = 5) := by sorry

/-- The missing order six leaves poles of both prime orders two and three. -/
theorem verifyF_eight :
    D 8 0 = 9240 ∧ T 8 0 = 9240 ∧
    (∀ (d : ℕ) (z : ℂ), 0 < d → IsPrimitiveRoot z d →
      ((∃ k, Intervals.hasSize 8 1 1 k ∧ d ∣ k) ∧ P 8 1 1 z = 0 ↔ d = 6)) ∧
    ∀ (d : ℕ) (z : ℂ), d = 2 ∨ d = 3 → IsPrimitiveRoot z d → 0 < P 8 1 1 z := by sorry

end PathPeriods.IntroExamples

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

/-- The order d occurs in the exceptional product exactly when some
connected ideal has cardinality divisible by d. -/
theorem verifyF_supported (hd : 0 < d) :
    0 < W a k d ↔ ∃ I : Finset (V a k), I.Nonempty ∧ Ideal (edge a k) I ∧
      Connected (edge a k) I ∧ d ∣ I.card := by sorry

/-- Equivalence for all dilation factors m, including zero. -/
theorem verifyF_clears_iff :
    (∀ x : V a k → ℝ, Vertex (edge a k) x → Clears m x) ↔
    ∀ d, 1 < d → 0 < W a k d → d ∣ m := by sorry

end PathPeriods.ExceptionalGeometry

namespace PathPeriods
open _root_.PathPeriods.Count Poles Quasi

/-- Both lists in Count.labellings are read from right to left.
The minimum of the first must be at most the maximum of the second. -/
def fixedSum (a N : ℕ) : ℂ := (labellings a N).card

theorem verifyF_path_period_iff {a t : ℕ} (ha : 1 ≤ a) (ht : 0 < t) :
    HasPeriod (fixedSum a) t ↔ One.T (a+3) ∣ t := by sorry

theorem verifyF_path_minimal {a : ℕ} (ha : 1 ≤ a) :
    HasPeriod (fixedSum a) (One.T (a+3)) ∧
    ∀ t, HasPeriod (fixedSum a) t → One.T (a+3) ≤ t := by sorry

/-- No hypothesis on a generating function. D is the lcm in One.D_dvd_weights. -/
theorem verifyF_fixedSum_collapse {a : ℕ} (ha : 1 ≤ a) :
    (∃ t, HasPeriod (fixedSum a) t ∧ t < One.D (a+3)) ↔
      ∃ p k, One.Prime p ∧ 0 < k ∧ One.lost (a+3) (p^k) := by sorry

theorem verifyF_fixedSum_unbounded (B : ℕ) :
    ∃ a t, 1 ≤ a ∧ HasPeriod (fixedSum a) t ∧
      (∀ u, HasPeriod (fixedSum a) u → t ≤ u) ∧ B * t < One.D (a+3) := by sorry

theorem verifyF_geometric_lcm {a m : ℕ} (ha : 1 ≤ a) :
    One.D (a+3) ∣ m ↔ ∀ x : PathGeometry.V a 1 1 → ℝ,
    Geometry.Vertex (PathGeometry.edge a 1 1) x → Geometry.Clears m x := by sorry

/-- Both the least quasiperiod and the geometric denominator for the prime family. -/
theorem verifyF_prime_paths {p : ℕ} (hp : One.Prime p) (h : 5 ≤ p) :
    ∃ a t, 1 ≤ a ∧ a+3 = 2*p-1 ∧ HasPeriod (fixedSum a) t ∧
      (∀ u, HasPeriod (fixedSum a) u → t ≤ u) ∧
      ∀ m, p*t ∣ m ↔ ∀ x : PathGeometry.V a 1 1 → ℝ,
        Geometry.Vertex (PathGeometry.edge a 1 1) x → Geometry.Clears m x := by sorry

end PathPeriods

namespace PathPeriods.Full
open ExceptionalPeriod ExceptionalCount ExceptionalGeometry Quasi

/-- Number of exceptional path labelings of weight N. -/
def count (a k N : ℕ) : ℂ := (labels a k N).card

theorem verifyF_period_iff (a k t : ℕ) : HasPeriod (count a k) t ↔ 0 < t ∧ T a k ∣ t := by sorry

theorem verifyF_least_period (a k : ℕ) :
    HasPeriod (count a k) (T a k) ∧ ∀ t, HasPeriod (count a k) t → T a k ≤ t := by sorry

theorem verifyF_clears (a k t : ℕ) :
    (∀ x : V a k → ℝ, Geometry.Vertex (edge a k) x → Geometry.Clears t x) ↔ D a k ∣ t := by sorry

/-- All lengths, including both zero arms. The least period is taken from
the exact fixed-weight labellings, and the denominator from all slice vertices. -/
theorem verifyF_exact_ratio (a k : ℕ) :
    ∃ t d : ℕ, HasPeriod (count a k) t ∧
      (∀ u, HasPeriod (count a k) u → t ≤ u) ∧
      (∀ z, (∀ x : V a k → ℝ, Geometry.Vertex (edge a k) x → Geometry.Clears z x) ↔ d ∣ z) ∧
      0 < d ∧ (d/t = 1 ∨ Nat.Prime (d/t)) ∧
      (∀ p, Nat.Prime p → (d/t = p ↔ ∃ i : ℕ, 0 < i ∧ p^i ∣ Exceptional.S a k ∧
       (a+2) % (p^i) ≠ 0 ∧
       Exceptional.S a k / (p^i) = 2 + (if (a+2) % (p^i) = 1 then 1 else 0) +
         (if (a+2) % (p^i) = p^i-1 then 1 else 0))) := by sorry

end PathPeriods.Full
