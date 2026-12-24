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

namespace PathPeriods.Count

open Polynomial
open scoped Classical

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Lists are read right to left, so each block is weakly increasing here. -/
def box (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (Finset.range (B+1)).biUnion (fun x => (box B k).image (List.cons x))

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

end PathPeriods.Count

namespace PathPeriods.One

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

end PathPeriods.ExceptionalCount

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

/-- LCM of the supported orders. -/
def D (a m : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (d ≤ a ∨ d ≤ m ∨ a + 2 ≤ d)) (a + m + 1)

end PathPeriods.Single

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

namespace PathPeriods.MarkedRoot

open Polynomial SingleGaussian
variable {A m h d r ℓ W u k : ℕ} {z : ℂ}
open scoped Classical

/-- The top Gaussian index is A+m. The marking moves the exponent to hA. -/
def H (A m h : ℕ) : ℂ[X] := G A m - X ^ (h*A)

/-- The signed phase condition at the final residue. This includes r=0. -/
def Phase (r d k : ℕ) := r*(r+1) + 2*k ≡ r*d [MOD 2*d]

/-- The two residue endpoints can overlap. -/
def Ends (ℓ r d k : ℕ) : Prop :=
  ((ℓ = r ∨ r = 0) ∧ d ∣ k) ∨ (ℓ = d-1 ∧ Phase r d k)

/-- Arithmetic criterion valid for all orders d ≥ 2, including central marks. -/
def Test (A m h d : ℕ) : Prop :=
  m%d ≤ (A+m)%d ∧ (m/d = 0 ∨ m/d = (A+m)/d) ∧ Ends ((A+m)%d) (m%d) d (h*A)

theorem verifyE_root_iff (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d) :
    IsRoot (H A m h) z ↔ Test A m h d := by sorry

/-- Possible zeros in the range (A+m)/2 < d ≤ A+m. The last alternative
is the geometric omission, whether or not other alternatives hold. -/
def Endpoint (A m h d : ℕ) : Prop :=
  (A < m ∧ d = m ∧ d ∣ h*A) ∨
  (A+m = 2*d-1 ∧ Phase (m%d) d (h*A)) ∨
  (m < A ∧ d = A)

theorem verifyE_large_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hl : d ≤ A+m) (hu : A+m < 2*d)
    (hz : IsPrimitiveRoot z d) :
    IsRoot (H A m h) z ↔ Endpoint A m h d := by sorry

theorem verifyE_supported_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hl : d ≤ A+m) (hu : A+m < 2*d)
    (hz : IsPrimitiveRoot z d) :
    Intervals.hasSize (A-1) 1 (m-1) d ∧ IsRoot (H A m h) z ↔
      (A < m ∧ d = m ∧ d ∣ h*A) ∨
      (d ≠ A ∧ A+m = 2*d-1 ∧ Phase (m%d) d (h*A)) := by sorry

/-- Arithmetic zero multiplicity for the noncentral numerator. -/
def zeros (A m h d : ℕ) : ℕ := if 2 ≤ d ∧ Test A m h d then 1 else 0

theorem verifyE_multiplicity (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (H A m h) = zeros A m h d := by sorry

/-- Pole order of H / Q after cancellation at any primitive root. -/
theorem verifyE_poles (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (Poles.Q ℂ (A+m)) - rootMultiplicity z (H A m h) =
      (A+m)/d - zeros A m h d := by sorry

end PathPeriods.MarkedRoot

namespace PathPeriods.MarkedCount

open Polynomial hiding factor
open ExceptionalCount (Family)
open Poles
open Count (box mem_box)
open scoped Classical

/-- Each strict edge contributes its one-based position. The recursion
sums the number of remaining strict edges over all initial vertices. -/
def B : List Bool → ℕ
  | [] => 0
  | b :: v => (b :: v).count true + B v

/-- Increment contributed by flipping the middle mark and counting the other strict right edges. -/
def h (b : Bool) (v : List Bool) := (!b).toNat + v.count true

theorem verifyE_h_range {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    ∃ b v, v.length+1 = m ∧ h b v = k := by sorry

/-- All positive edges, with each prescribed jump enforced locally. -/
def Chain : List Bool → List ℕ → Prop
  | [], [_] => True
  | b :: u, x :: y :: l => y + b.toNat ≤ x ∧ Chain u (y :: l)
  | _, _ => False

theorem chain_length {u : List Bool} {l : List ℕ} (hc : Chain u l) :
    l.length = u.length+1 := by
  induction u generalizing l with
  | nil =>
    match l with
    | [] => contradiction
    | [_] => rfl
    | _ :: _ :: _ => contradiction
  | cons b u ih =>
    match l with
    | [] => contradiction
    | [_] => contradiction
    | x :: y :: t =>
      rw [Chain] at hc
      exact congrArg Nat.succ (ih hc.2)

/-- Give each mark in the list the same underlying sign. -/
def block (u : List Bool) : Family (List ℕ) where
  valid l := Chain u l
  weight l := l.sum
  fibre N := (box N (u.length+1)).filter fun l => Chain u l ∧ l.sum = N
  mem := by
    intro l N
    rw [Finset.mem_filter,mem_box]
    refine ⟨And.right,?_⟩
    rintro ⟨h,rfl⟩
    exact ⟨⟨chain_length h,fun _ hx => List.le_sum_of_mem hx⟩,h,rfl⟩

/-- Crossing the removed negative edge. -/
def link (b : Bool) (l r : List ℕ) := l.getLastD 0 + b.toNat ≤ r.headD 0

/-- Two lists in path order. -/
abbrev Blocks := List ℕ × List ℕ

/-- Independent pairs of chains before imposing the constraint at the join. -/
def pairs (u v : List Bool) := (block u).prod (block v)

/-- Concatenate the two chains in path order. -/
def read (p : Blocks) := p.1 ++ p.2

/-- The pair violates the marked inequality at the join. -/
def bad (b : Bool) (p : Blocks) := ¬ link b p.1 p.2

/-- Actual nonnegative integer labels read from left to right, with one
inequality for each prescribed edge. -/
def Fits (u : List Bool) (b : Bool) (v : List Bool) (t : List ℕ) : Prop :=
  ∃ l r, l ++ r = t ∧ Chain u l ∧ Chain v r ∧ link b l r

/-- All valid pairs with total weight N. -/
def good (u : List Bool) (b : Bool) (v : List Bool) (N : ℕ) :=
  ((pairs u v).fibre N).filter (fun p => ¬bad b p)

/-- All admissible label lists of total weight N. -/
def labels (u : List Bool) (b : Bool) (v : List Bool) (N : ℕ) :=
  (good u b v N).image read

/-- Weight series for the path with one reversed edge. -/
def path (u : List Bool) (b : Bool) (v : List Bool) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => (labels u b v N).card)

theorem verifyE_mem_labels {u v : List Bool} {b : Bool} {t : List ℕ} {N : ℕ} :
    t ∈ labels u b v N ↔ Fits u b v t ∧ t.sum = N := by sorry

theorem verifyE_coeff_labels (u : List Bool) (b : Bool) (v : List Bool) (N : ℕ) :
    PowerSeries.coeff N (path u b v) = (labels u b v N).card := by sorry

/-- Exact identity for all edge marks, including strict edges before
the negative edge. The two block lengths are both positive. -/
theorem verifyE_series (u : List Bool) (b : Bool) (v : List Bool) :
    path u b v * (Q ℂ (u.length+1+(v.length+1)) : PowerSeries ℂ) =
      ((X^(B u + B v) * MarkedRoot.H (u.length+1) (v.length+1) (h b v) : ℂ[X]) :
        PowerSeries ℂ) := by sorry

theorem verifyE_B_positions (u : List Bool) :
    ((u.zipIdx 1).map (fun p => p.2 * p.1.toNat)).sum = B u := by sorry

end PathPeriods.MarkedCount

namespace PathPeriods.MarkedPower

variable {X y p e a b d m h : ℕ}

/-- Congruence for an arbitrary marking. The positive term 2hX is moved
to the right so that both sides can be written as natural numbers. -/
def Test (m h d : ℕ) : Prop :=
  (m + 1) * m ≡ m * d + (m + 1) * (2 * h) [MOD 2 * d]

/-- Distance of the marking from the centre for even m. -/
def offset (m h : ℕ) : ℕ := m / 2 - h + (h - m / 2)

end PathPeriods.MarkedPower

namespace PathPeriods.MarkedBridge

open Polynomial MarkedRoot
variable {A m h d f p q i j : ℕ} {z w : ℂ}

/-- A geometrically supported order with no remaining pole at z. -/
def Lost (A m h d : ℕ) (z : ℂ) : Prop :=
  Intervals.hasSize (A-1) 1 (m-1) d ∧
    rootMultiplicity z (Poles.Q ℂ (A+m)) ≤ rootMultiplicity z (H A m h)

/-- Prime-power loss is equivalent to the parity, length and divisibility
conditions. Exponent zero is harmless because the length test excludes it. -/
theorem verifyE_lost_power_iff (ha : m+2 ≤ A) (hm : 1 ≤ m) (hh : h ≤ m) (hne : 2*h ≠ m)
    (hp : Nat.Prime p) (hz : IsPrimitiveRoot z (p^i)) :
    Lost A m h (p^i) z ↔ Even m ∧ A+m+1 = 2*p^i ∧ Odd p ∧
      p^i ∣ (m+1) * MarkedPower.offset m h := by sorry

/-- The sharp quadratic bound, with the equality criterion, for actual
loss of a supported prime-power pole of H / Q. -/
theorem verifyE_sharp (ha : m+2 ≤ A) (hm : 1 ≤ m) (hh : h ≤ m) (hne : 2*h ≠ m)
    (hp : Nat.Prime p) (hz : IsPrimitiveRoot z (p^i)) (hl : Lost A m h (p^i) z) :
    Even m ∧ Odd p ∧ 3*p^i ≤ (m+1)^2 ∧
      (3*p^i = (m+1)^2 ↔
        (∃ s : ℕ, 2 ≤ s ∧ m+1 = 3^s) ∧ 3 * MarkedPower.offset m h = m+1 ∧
          p^i = (m+1)^2 / 3) := by sorry

/-- Both choices of the mark in the equality family give a supported loss
at every primitive root of the stated order. -/
theorem verifyE_attained (s : ℕ) (hs : 2 ≤ s) :
    let m := 3^s - 1
    let y := 3^(s-1)
    let d := 3^(2*s-1)
    let A := 2*d - (m+1)
    m+2 ≤ A ∧ A+m+1 = 2*d ∧ 3*d = (m+1)^2 ∧
      ∀ h : ℕ, h = m/2 - y ∨ h = m/2 + y →
        h ≤ m ∧ 2*h ≠ m ∧ MarkedPower.offset m h = y ∧
        ∀ z : ℂ, IsPrimitiveRoot z d → Lost A m h d z := by sorry

end PathPeriods.MarkedBridge

namespace PathPeriods.MarkedBudget

open MarkedPower
variable {t m h X y p e j s q : ℕ}

/-- An odd prime power. -/
def OddPower (q : ℕ) : Prop :=
  ∃ p j : ℕ, Nat.Prime p ∧ Odd p ∧ 0 < j ∧ q = p ^ j

/-- The largest odd prime power at most 2t+3. -/
noncomputable def H (t : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest OddPower (2 * t + 3)

/-- The marking has length m, at most t strict edges, and parameter h. -/
def Marked (m t h : ℕ) : Prop :=
  ∃ (minus : Bool) (plus : List Bool), plus.length + 1 = m ∧
    minus.toNat + plus.count true ≤ t ∧ 1 - minus.toNat + plus.count true = h

/-- Infinitely many suffix lengths attain the linear bound for every t.
The displayed arm length gives n = 2d-1 and a ≥ m+1. -/
theorem verifyE_sharp (t N : ℕ) :
    ∃ m h a p e : ℕ, N < m ∧ Marked m t h ∧ 2 * h < m ∧ m + 1 ≤ a ∧
      Nat.Prime p ∧ Odd p ∧ 0 < e ∧ a + m + 2 = 2 * p ^ e ∧
      Test m h (p ^ e) ∧ p ^ e = H t * (m + 1) := by sorry

/-- Classification of equality in the linear bound. Beyond fixing the
prime powers, equality uniquely fixes the marking parameter h. -/
theorem verifyE_equality_iff (hp : Nat.Prime p) :
    (Marked m t h ∧ 2 * h ≠ m ∧ m + 1 < p ^ e ∧ Test m h (p ^ e) ∧
      p ^ e = H t * (m + 1)) ↔
    Odd p ∧ ∃ j s : ℕ, 0 < j ∧ j < s ∧ H t = p ^ j ∧
      m + 1 = p ^ s ∧ 2 * h + 1 = H t ∧ e = s + j := by sorry

end PathPeriods.MarkedBudget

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

namespace PathPeriods.Quasi

open Polynomial Poles
variable {t k : ℕ} {A B : ℂ[X]} {F : PowerSeries ℂ}

/-- The j-th coefficient of a formal power series. -/
def seq (F : PowerSeries ℂ) (j : ℕ) : ℂ := PowerSeries.coeff j F

/-- Residue r is parametrized as r+j*t, with j starting at zero. -/
def HasPeriod (f : ℕ → ℂ) (t : ℕ) : Prop :=
  0 < t ∧ ∃ p : ℕ → ℂ[X], ∀ r < t, ∀ j : ℕ, f (r + j * t) = eval (j : ℂ) (p r)

end PathPeriods.Quasi

namespace PathPeriods.MarkedPeriod

open Polynomial Poles Quasi MarkedRoot SingleGaussian
variable {A m h B d t p e : ℕ} {ζ : ℂ} {F : PowerSeries ℂ}
open scoped Classical

/-- Lcm of all pole orders of roots of unity, expressed arithmetically. -/
def T (A m h : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (2*d ≤ A+m ∨ ¬ Endpoint A m h d)) (A+m)

theorem verifyE_clears (ha : 1 ≤ A) (hm : 1 ≤ m) :
    (∀ x : PathGeometry.V (A-1) 1 (m-1) → ℝ,
      Geometry.Vertex (PathGeometry.edge (A-1) 1 (m-1)) x → Geometry.Clears t x) ↔
    Single.D (A-1) m ∣ t := by sorry

/-- Missing supported orders for the shifted numerator. This detects
individual orders and does not require a prime-power hypothesis. -/
theorem verifyE_missing_iff (B : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    (Intervals.hasSize (A-1) 1 (m-1) d ∧
      rootMultiplicity ζ (Q ℂ (A+m)) ≤ rootMultiplicity ζ (X ^ B * H A m h)) ↔
    Intervals.hasSize (A-1) 1 (m-1) d ∧ A+m < 2*d ∧ Endpoint A m h d := by sorry

/-- Expanding support removes the geometric omission d = A. The
remaining alternatives may coincide. -/
theorem verifyE_power_loss_cases (ha : 1 ≤ A) (hm : 1 ≤ m) (hp : p.Prime) (he : 0 < e) :
    p ^ e ∣ Single.D (A-1) m ∧ ¬ p ^ e ∣ T A m h ↔
    (A < m ∧ p ^ e = m ∧ p ^ e ∣ h*A) ∨
    (p ^ e ≠ A ∧ A+m+1 = 2*p ^ e ∧ Phase (m % p ^ e) (p ^ e) (h*A)) := by sorry

theorem verifyE_loss_unique {q f : ℕ} (ha : 1 ≤ A) (hm : 1 ≤ m)
    (hh : 2*h ≠ m) (hh' : h ≤ m)
    (hp : p.Prime) (he : 0 < e) (hq : q.Prime) (hf : 0 < f)
    (h₁ : p ^ e ∣ Single.D (A-1) m ∧ ¬ p ^ e ∣ T A m h)
    (h₂ : q ^ f ∣ Single.D (A-1) m ∧ ¬ q ^ f ∣ T A m h) :
    p = q ∧ e = f := by sorry

/-- One lost prime power lowers the denominator by precisely its base. -/
theorem verifyE_prime_ratio (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m) (hh' : h ≤ m)
    (hp : p.Prime) (he : 0 < e)
    (hl : p ^ e ∣ Single.D (A-1) m ∧ ¬ p ^ e ∣ T A m h) :
    Single.D (A-1) m = p * T A m h := by sorry

theorem verifyE_equal_iff (ha : 1 ≤ A) (hm : 1 ≤ m) :
    Single.D (A-1) m = T A m h ↔
      ¬ ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ Intervals.hasSize (A-1) 1 (m-1) (p ^ e) ∧
        A+m < 2*p ^ e ∧ Endpoint A m h (p ^ e) := by sorry

/-- For every off-centre marking, the denominator equals the period
or a prime times the period. -/
theorem verifyE_dichotomy (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m) (hh' : h ≤ m) :
    Single.D (A-1) m = T A m h ∨
      ∃ p : ℕ, Nat.Prime p ∧ Single.D (A-1) m = p * T A m h := by sorry

end PathPeriods.MarkedPeriod

namespace PathPeriods.MarkedFull

open MarkedCount MarkedPeriod Quasi
variable {u v : List Bool} {b : Bool} {A m g p e t : ℕ}

/-- Number of marked labelings of weight N. -/
noncomputable def counts (u : List Bool) (b : Bool) (v : List Bool) (N : ℕ) : ℂ :=
  (labels u b v N).card

theorem verifyE_sequence_eq (u : List Bool) (b : Bool) (v : List Bool) :
    counts u b v = seq (path u b v) := by sorry

theorem verifyE_period_iff_count (hne : 2*h b v ≠ v.length+1) :
    HasPeriod (counts u b v) t ↔
      0 < t ∧ T (u.length+1) (v.length+1) (h b v) ∣ t := by sorry

theorem verifyE_least (u : List Bool) (hne : 2*h b v ≠ v.length+1) :
    let s := T (u.length+1) (v.length+1) (h b v)
    HasPeriod (counts u b v) s ∧ ∀ t, HasPeriod (counts u b v) t → s ≤ t := by sorry

/-- Compare the vertex denominator with the period above for noncentral marks. -/
def Lost (u : List Bool) (b : Bool) (v : List Bool) (d : ℕ) : Prop :=
  d ∣ Single.D u.length (v.length+1) ∧ ¬ d ∣ T (u.length+1) (v.length+1) (h b v)

theorem verifyE_criterion (ha : v.length+2 ≤ u.length) (hne : 2*h b v ≠ v.length+1)
    (hp : p.Prime) (he : 0 < e) :
    Lost u b v (p^e) ↔
      Even (v.length+1) ∧ u.length+1+(v.length+1)+1 = 2*p^e ∧ Odd p ∧
      p^e ∣ (v.length+2)*MarkedPower.offset (v.length+1) (h b v) := by sorry

theorem verifyE_cost (ha : v.length+2 ≤ u.length) (hne : 2*h b v ≠ v.length+1)
    (hp : p.Prime) (he : 0 < e) (hc : b.toNat + v.count true ≤ t)
    (hl : Lost u b v (p^e)) :
    p^e ≤ min (MarkedBudget.H t * (v.length+2)) ((v.length+2)^2/3) := by sorry

theorem verifyE_ratio (hne : 2*h b v ≠ v.length+1) (hp : p.Prime) (he : 0 < e)
    (hl : Lost u b v (p^e)) :
    Single.D u.length (v.length+1) = p * T (u.length+1) (v.length+1) (h b v) := by sorry

theorem verifyE_long_equal_iff (ha : v.length+2 ≤ u.length) (hne : 2*h b v ≠ v.length+1) :
    Single.D u.length (v.length+1) = T (u.length+1) (v.length+1) (h b v) ↔
    ¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ Even (v.length+1) ∧
      u.length+1+(v.length+1)+1 = 2*p^e ∧ Odd p ∧
      p^e ∣ (v.length+2)*MarkedPower.offset (v.length+1) (h b v) := by sorry

theorem verifyE_realized (t N : ℕ) :
    ∃ (u : List Bool) (b : Bool) (v : List Bool) (p e : ℕ),
    N < v.length+1 ∧ b.toNat + v.count true ≤ t ∧ 2*h b v < v.length+1 ∧
    v.length+2 ≤ u.length ∧ Nat.Prime p ∧ 0 < e ∧
    Lost u b v (p^e) ∧ p^e = MarkedBudget.H t * (v.length+2) ∧
    HasPeriod (counts u b v) (T (u.length+1) (v.length+1) (h b v)) ∧
    ∀ s, HasPeriod (counts u b v) s → T (u.length+1) (v.length+1) (h b v) ≤ s := by sorry

/-- Both equality markings of the quadratic bound give ratio three
for the original count. -/
theorem verifyE_quadratic (s : ℕ) (hs : 2 ≤ s) :
    let m := 3^s - 1
    let d := 3^(2*s-1)
    let y := 3^(s-1)
    ∀ g : ℕ, g = m/2 - y ∨ g = m/2 + y →
      ∃ (u : List Bool) (b : Bool) (v : List Bool),
        v.length+1 = m ∧ u.length+m+2 = 2*d ∧ h b v = g ∧
        3*d = (m+1)^2 ∧ Lost u b v d ∧
        Single.D u.length m = 3 * T (u.length+1) m g ∧
        HasPeriod (counts u b v) (T (u.length+1) m g) ∧
        ∀ t, HasPeriod (counts u b v) t → T (u.length+1) m g ≤ t := by sorry

end PathPeriods.MarkedFull

namespace PathPeriods.CentreRatio

variable {A m t p e d : ℕ}

/-- Supported orders missing from the centred pole list. -/
def Missing (A m d : ℕ) : Prop :=
  (A < m ∧ d = m ∧ Even A) ∨
  (m+1 < A ∧ A+m+1 = 2*d) ∨
  (max A m = 2*min A m+2 ∧ d = min A m+1)

/-- Universal property of the lcm of the surviving orders. -/
def Period (A m t : ℕ) : Prop :=
  ∀ x : ℕ, t ∣ x ↔ ∀ d, 0 < d → d ≤ A+m → (m < A → d ≠ A) → ¬ Missing A m d → d ∣ x

theorem verifyE_dichotomy (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (ht : Period A m t) :
    Single.D (A-1) m / t = 1 ∨ Nat.Prime (Single.D (A-1) m / t) := by sorry

theorem verifyE_ratio_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (ht : Period A m t)
    (hp : p.Prime) :
    Single.D (A-1) m / t = p ↔ Even (min A m) ∧ ∃ e : ℕ, 0 < e ∧ Missing A m (p^e) := by sorry

theorem verifyE_odd_ratio (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (ht : Period A m t)
    (ho : Odd (min A m)) : Single.D (A-1) m / t = 1 := by sorry

theorem verifyE_long_ratio_iff (hm : 1 ≤ m) (he : Even m) (ht : Period (a+1) m t)
    (ha : 2*(m+1) ≤ a) (hp : p.Prime) :
    Single.D a m / t = p ↔ ∃ e : ℕ, 0 < e ∧ a+1+m = 2*p^e-1 := by sorry

theorem verifyE_long_one_iff (hm : 1 ≤ m) (he : Even m) (ht : Period (a+1) m t)
    (ha : 2*(m+1) ≤ a) :
    Single.D a m / t = 1 ↔
      ¬ ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ a+1+m = 2*p^e-1 := by sorry

/-- One step below the threshold n is even, but the order m+1 disappears. -/
theorem verifyE_sharp (he : Even m) :
    Even (2*m+1+1+m) ∧ (∀ d, Missing (2*m+1+1) m d ↔ d = m+1) := by sorry

theorem verifyE_sharp_ratio_iff (hm : 1 ≤ m) (he : Even m) (ht : Period (2*m+1+1) m t)
    (hp : p.Prime) :
    Single.D (2*m+1) m / t = p ↔ ∃ e : ℕ, 0 < e ∧ p^e = m+1 := by sorry

theorem verifyE_six_two (ht : Period 2 6 t) :
    (∀ d, Missing 2 6 d ↔ d = 3 ∨ d = 6) ∧ Single.D 1 6 / t = 3 := by sorry

theorem verifyE_four_one (ht : Period 1 4 t) :
    (∀ d, Missing 1 4 d ↔ d = 2) ∧ 4 ∣ t ∧ Single.D 0 4 / t = 1 := by sorry

end PathPeriods.CentreRatio

namespace PathPeriods.CentreMissing

open CentreRatio
open scoped Classical
variable {A m d n : ℕ}

/-- Centred numerator multiplicity on the denominator range. -/
noncomputable def zeros (A m d : ℕ) : ℕ :=
  if 2 ≤ d ∧ min A m < d ∧ (d ∣ max A m ∨ d ∣ A+m+1) ∧ Even ((A+m)/d * min A m)
  then (if min A m+1 = d then 2 else 1) else 0

theorem verifyE_missing_supported (h : Missing A m d) :
    0 < d ∧ d ≤ A+m ∧ (m < A → d ≠ A) := by sorry

end PathPeriods.CentreMissing

namespace PathPeriods.CentreFull

open Polynomial Poles Quasi MarkedRoot SingleGaussian CentreRatio CentreMissing
variable {A m h B d t p e : ℕ} {ζ : ℂ} {F : PowerSeries ℂ}
open scoped Classical
open MarkedCount MarkedFull

theorem verifyE_multiplicity (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h=m)
    (hd : 0 < d) (hl : d ≤ A+m) (hz : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ (H A m h) = CentreMissing.zeros A m d := by sorry

theorem verifyE_numerator_ne_zero (B : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ m) :
    (X : ℂ[X]) ^ B * H A m h ≠ 0 := by sorry

theorem verifyE_pole_iff (B : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h=m)
    (hd : 0 < d) (hl : d ≤ A+m) (hz : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ (X^B * H A m h) < rootMultiplicity ζ (Q ℂ (A+m)) ↔
      (m < A → d ≠ A) ∧ ¬ Missing A m d := by sorry

/-- LCM of the retained orders for the central case. -/
def T (A m : ℕ) : ℕ :=
  One.foldLcm (fun d => decide ((m < A → d ≠ A) ∧ ¬ Missing A m d)) (A+m)

theorem verifyE_period (A m : ℕ) : Period A m (T A m) := by sorry

theorem verifyE_period_full_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h = m)
    (hB : B ≤ A*(A-1)/2 + m*(m-1)/2)
    (hF : F * (Q ℂ (A+m) : PowerSeries ℂ) = ((X ^ B * H A m h : ℂ[X]) : PowerSeries ℂ)) :
    HasPeriod (seq F) t ↔ 0 < t ∧ T A m ∣ t := by sorry

theorem verifyE_from_labels {u v : List Bool} {b : Bool} (hh : 2*MarkedCount.h b v = v.length+1) :
    HasPeriod (counts u b v) t ↔ 0 < t ∧ T (u.length+1) (v.length+1) ∣ t := by sorry

theorem verifyE_least {u v : List Bool} {b : Bool} (hh : 2*MarkedCount.h b v = v.length+1) :
    let s := T (u.length+1) (v.length+1)
    HasPeriod (counts u b v) s ∧ ∀ t, HasPeriod (counts u b v) t → s ≤ t := by sorry

theorem verifyE_classification {u v : List Bool} {b : Bool} (hh : 2*MarkedCount.h b v = v.length+1) :
    let s := T (u.length+1) (v.length+1)
    let D := Single.D u.length (v.length+1)
    HasPeriod (counts u b v) s ∧ (∀ t, HasPeriod (counts u b v) t → s ≤ t) ∧
      (D/s = 1 ∨ Nat.Prime (D/s)) ∧ (∀ p, Nat.Prime p →
        (D/s = p ↔ Even (min (u.length+1) (v.length+1)) ∧
          ∃ e : ℕ, 0 < e ∧ Missing (u.length+1) (v.length+1) (p^e))) := by sorry

theorem verifyE_unbounded (hm : 1 ≤ m) (he : Even m) (k : ℕ) :
    ∃ a : ℕ, 2*(m+1) ≤ a ∧ k < Single.D a m / T (a+1) m := by sorry

theorem verifyE_examples :
    (∀ d, Missing 2 6 d ↔ d = 3 ∨ d = 6) ∧ Single.D 1 6 / T 2 6 = 3 ∧
    (∀ d, Missing 1 4 d ↔ d = 2) ∧ 4 ∣ T 1 4 ∧ Single.D 0 4 / T 1 4 = 1 := by sorry

end PathPeriods.CentreFull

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

/-- Prepend a weak plus chain of the indicated length. -/
def prepend (a : ℕ) (w : W) : W := List.replicate a (true,false) ++ w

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

end PathPeriods.WordFull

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

namespace PathPeriods.WordObstruction

open Word WordFull WordSub Asymptotics Filter

/-- For every s ≥ 2, the suffix has one minus and at least one strict plus.
WordFull.marked identifies T with the least period for the weak prefix. -/
theorem verifyE_quadratic (s : ℕ) (hs : 2 ≤ s) :
    let m := 3^s - 1
    ∃ (a : ℕ) (b : Bool) (v : List Bool),
      let w := (false,b)::block true v
      w.length = m ∧ 0 < v.count true ∧ ¬ (InFirst w ∨ InSecond w) ∧
      3 * (a + m + 2) = 2 * (m+1)^2 ∧ T a w < D (signs a w) := by sorry

/-- Any candidate threshold o(m²) fails for arbitrarily large m,
even with just one minus and outside both exceptional families. -/
theorem verifyE_no_subquadratic (f : ℕ → ℕ)
    (hf : (fun m => (f m : ℝ)) =o[atTop] (fun m : ℕ => (m : ℝ)^2)) (M : ℕ) :
    ∃ (m a : ℕ) (b : Bool) (v : List Bool),
      let w := (false,b)::block true v
      M ≤ m ∧ w.length = m ∧ 0 < v.count true ∧ ¬ (InFirst w ∨ InSecond w) ∧
      3 * (a + m + 2) = 2 * (m+1)^2 ∧ f m ≤ a ∧ T a w < D (signs a w) := by sorry

end PathPeriods.WordObstruction
