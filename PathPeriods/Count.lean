module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

open Polynomial
noncomputable section
namespace PathPeriods.Count

open scoped Classical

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

def rows (k N : ℕ) : Finset (List ℕ) :=
  (box N k).filter (fun l => l.sum = N ∧ l.Pairwise (· ≤ ·))

theorem mem_rows {k N : ℕ} {l : List ℕ} :
    l ∈ rows k N ↔ l.length = k ∧ l.sum = N ∧ l.Pairwise (· ≤ ·) := by
  rw [rows, Finset.mem_filter, mem_box]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, ?_⟩
  rintro ⟨hl,rfl,hp⟩
  exact ⟨⟨hl,fun _ h => List.le_sum_of_mem h⟩, rfl,hp⟩

def shifted (k m N : ℕ) := if k ≤ N then rows m (N-k) else ∅

theorem mem_shifted {k m N : ℕ} {l : List ℕ} :
    l ∈ shifted k m N ↔ l.length = m ∧ l.sum + k = N ∧ l.Pairwise (· ≤ ·) := by
  unfold shifted
  split
  · rw [mem_rows]
    have h : l.sum = N - k ↔ l.sum + k = N := by omega
    rw [h]
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨_,hs,_⟩
    omega

theorem succ_sum (l : List ℕ) :
    (l.map Nat.succ).sum = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons]
    omega

theorem succ_sorted (l : List ℕ) :
    (l.map Nat.succ).Pairwise (· ≤ ·) ↔ l.Pairwise (· ≤ ·) := by
  simp [List.pairwise_map]

theorem unshift {l : List ℕ} (hp : ∀ x ∈ l, 0 < x) : ∃ t, l = List.map Nat.succ t := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    rw [List.forall_mem_cons] at hp
    obtain ⟨t,rfl⟩ := ih hp.2
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.1.ne'
    exact ⟨b::t,rfl⟩

theorem rows_step (k N : ℕ) :
    (rows (k+1) N).card = (rows k N).card + (shifted (k+1) (k+1) N).card := by
  let A := (rows k N).image (List.cons 0)
  let B := (shifted (k+1) (k+1) N).image (List.map Nat.succ)
  have h : rows (k+1) N = A ∪ B := by
    ext l
    simp only [A, B, Finset.mem_union, Finset.mem_image, mem_rows, mem_shifted]
    constructor
    · rintro ⟨hl,hs,hp⟩
      obtain ⟨a,tail,rfl⟩ := List.exists_of_length_succ l hl
      cases a with
      | zero =>
        exact Or.inl ⟨tail,⟨Nat.succ.inj hl,by simpa using hs,
          (List.pairwise_cons.mp hp).2⟩,rfl⟩
      | succ a =>
        have hall : ∀ x ∈ a.succ :: tail, 0 < x := by
          rw [List.forall_mem_cons]
          exact ⟨Nat.succ_pos _,fun x hx =>
            lt_of_lt_of_le (Nat.succ_pos _) ((List.pairwise_cons.mp hp).1 x hx)⟩
        obtain ⟨t,ht⟩ := unshift hall
        rw [ht, List.length_map] at hl
        rw [ht, succ_sum, hl] at hs
        rw [ht, succ_sorted] at hp
        exact Or.inr ⟨t,⟨hl,hs,hp⟩,ht.symm⟩
    · rintro (⟨t,⟨hl,hs,hp⟩,rfl⟩|⟨t,⟨hl,hs,hp⟩,rfl⟩)
      · simp [hl,hs,hp]
      · simp only [List.length_map, succ_sum, hl, hs, succ_sorted, hp, and_self]
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro l ha hb
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hb
    cases u <;> simp at hu
  rw [h, Finset.card_union_of_disjoint hd]
  unfold A B
  rw [Finset.card_image_of_injective _ (fun _ _ he => (List.cons.inj he).2),
      Finset.card_image_of_injective _ (List.map_injective_iff.mpr Nat.succ_injective)]

def chain (k : ℕ) : PowerSeries ℂ := PowerSeries.mk (fun N => (rows k N).card)

theorem chain_zero : chain 0 = 1 := by
  apply PowerSeries.ext
  intro N
  rw [chain, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases h : N = 0
  · simp [h, rows, box, Finset.filter_singleton]
  · simp [h, rows, box, Ne.symm h]

theorem chain_shift (k m N : ℕ) :
    PowerSeries.coeff N (chain m * (PowerSeries.X : PowerSeries ℂ) ^ k) = (shifted k m N).card := by
  rw [PowerSeries.coeff_mul_X_pow', shifted]
  split <;> simp [chain]

theorem chain_step (k : ℕ) :
    chain (k+1) * (1-PowerSeries.X ^ (k+1)) = chain k := by
  apply PowerSeries.ext
  intro N
  rw [mul_sub, mul_one, map_sub, chain_shift]
  simp only [chain, PowerSeries.coeff_mk, rows_step k N, Nat.cast_add, add_sub_cancel_right]

def denom (k : ℕ) : ℂ[X] := ∏ j ∈ Finset.range k, (1 - X ^ (j+1))

theorem chain_mul_denom (k : ℕ) :
    chain k * (denom k : PowerSeries ℂ) = 1 := by
  induction k with
  | zero => simp [chain_zero, denom]
  | succ k ih =>
    have h : denom (k+1) = denom k * (1-X^(k+1)) := Finset.prod_range_succ _ _
    rw [h, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X, mul_left_comm, chain_step, mul_comm, ih]

abbrev Blocks := List ℕ × List ℕ

def pairs (k N : ℕ) : Finset Blocks :=
  (Finset.antidiagonal N).biUnion fun p => rows k p.1 ×ˢ rows 2 p.2

theorem mem_pairs {k N : ℕ} {l r : List ℕ} :
    (l,r) ∈ pairs k N ↔ l.length = k ∧ r.length = 2 ∧
      l.sum + r.sum = N ∧ l.Pairwise (· ≤ ·) ∧ r.Pairwise (· ≤ ·) := by
  simp only [pairs, Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_product, mem_rows]
  constructor
  · rintro ⟨⟨i,j⟩,h,⟨hl,hi,hpl⟩,⟨hr,hj,hpr⟩⟩
    exact ⟨hl,hr,by rw [hi,hj]; exact h,hpl,hpr⟩
  · rintro ⟨hl,hr,h,hpl,hpr⟩
    exact ⟨(l.sum,r.sum),h,⟨hl,rfl,hpl⟩,hr,rfl,hpr⟩

theorem pairs_coeff (k N : ℕ) :
    PowerSeries.coeff N (chain k * chain 2) = (pairs k N).card := by
  have hd : (↑(Finset.antidiagonal N) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p => rows k p.1 ×ˢ rows 2 p.2) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hi hj
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_product.mp hi
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_product.mp hj
    exact hij (Prod.ext ((mem_rows.mp hi₁).2.1.symm.trans (mem_rows.mp hj₁).2.1)
      ((mem_rows.mp hi₂).2.1.symm.trans (mem_rows.mp hj₂).2.1))
  unfold pairs
  rw [Finset.card_biUnion hd, PowerSeries.coeff_mul]
  simp only [Nat.cast_sum, Finset.card_product, Nat.cast_mul, chain, PowerSeries.coeff_mk]

/-- The left minimum exceeds the right maximum, violating the middle edge. -/
def violates (p : Blocks) : Prop := ∀ x ∈ p.1, ∀ y ∈ p.2, y < x

theorem middle_edge {l r : List ℕ} (hl : l.Pairwise (· ≤ ·)) (hr : r.Pairwise (· ≤ ·))
    (h₁ : l ≠ []) (h₂ : r ≠ []) :
    ¬ violates (l,r) ↔ l.head h₁ ≤ r.getLast h₂ := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hgt
    exact h fun x hx y hy =>
      lt_of_le_of_lt (hr.rel_getLast hy) (lt_of_lt_of_le hgt (hl.rel_head hx))
  · intro h hv
    exact (not_lt_of_ge h) (hv _ (List.head_mem h₁) _ (List.getLast_mem h₂))

/-- The right block takes the two smallest entries. Increase the rest by one. -/
def splitRow (l : List ℕ) : Blocks := ((l.drop 2).map Nat.succ, l.take 2)

theorem splitRow_inj : Function.Injective splitRow := by
  intro l r he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have h₃ : l.drop 2 = r.drop 2 := List.map_injective_iff.mpr Nat.succ_injective h₁
  calc
    l = l.take 2 ++ l.drop 2 := (List.take_append_drop _ _).symm
    _ = r.take 2 ++ r.drop 2 := by rw [h₂,h₃]
    _ = r := List.take_append_drop _ _

theorem splitRow_mem {k N : ℕ} {l : List ℕ} (h : l ∈ shifted k (k+2) N) :
    splitRow l ∈ (pairs k N).filter violates := by
  obtain ⟨hl,hs,hp⟩ := mem_shifted.mp h
  have hw := List.take_append_drop 2 l
  have ht : (l.take 2).length = 2 := by rw [List.length_take]; omega
  have hd : (l.drop 2).length = k := by rw [List.length_drop]; omega
  have hi : (l.take 2).sum + (l.drop 2).sum = l.sum := by rw [← List.sum_append, hw]
  obtain ⟨hr,hleft,hlt⟩ := List.pairwise_append.mp (hw.symm ▸ hp :
    (l.take 2 ++ l.drop 2).Pairwise (· ≤ ·))
  rw [Finset.mem_filter, splitRow, mem_pairs]
  refine ⟨⟨by rw [List.length_map,hd],ht,?_,(succ_sorted _).mpr hleft,hr⟩,?_⟩
  · rw [succ_sum,hd]
    omega
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact Nat.lt_succ_of_le (hlt y hy a ha)

theorem bad_card (k N : ℕ) :
    ((pairs k N).filter violates).card = (shifted k (k+2) N).card := by
  symm
  apply Finset.card_bij (fun l _ => splitRow l)
  · exact fun _ h => splitRow_mem h
  · exact fun _ _ _ _ h => splitRow_inj h
  · rintro ⟨l,r⟩ h
    rw [Finset.mem_filter, mem_pairs] at h
    obtain ⟨⟨hl,hr,hs,hpl,hpr⟩,hv⟩ := h
    obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (show 0 < r.length by omega)
    obtain ⟨t,rfl⟩ := unshift (l := l) fun x hx =>
      lt_of_le_of_lt (Nat.zero_le z) (hv x hx z hz)
    rw [List.length_map] at hl
    rw [succ_sum,hl] at hs
    rw [succ_sorted] at hpl
    refine ⟨r ++ t, ?_, ?_⟩
    · rw [mem_shifted,List.length_append,List.sum_append,List.pairwise_append]
      refine ⟨by omega,by omega,hpr,hpl,?_⟩
      intro y hy x hx
      exact Nat.le_of_lt_succ (hv (x+1) (List.mem_map.mpr ⟨x,hx,rfl⟩) y hy)
    · rw [splitRow,← hr,List.take_left,List.drop_left]

/-- Labels of the two blocks are stored in reverse order within each block. -/
def labellings (a N : ℕ) := (pairs (a+1) N).filter (fun p => ¬ violates p)

def path (a : ℕ) : PowerSeries ℂ := PowerSeries.mk (fun N => (labellings a N).card)

theorem path_formula (a : ℕ) :
    path a = chain (a+1) * chain 2 - chain (a+3) * (PowerSeries.X : PowerSeries ℂ) ^ (a+1) := by
  apply PowerSeries.ext
  intro N
  rw [path,PowerSeries.coeff_mk,map_sub,pairs_coeff,chain_shift,eq_sub_iff_add_eq]
  have h := Finset.card_filter_add_card_filter_not (s := pairs (a+1) N) violates
  rw [bad_card] at h
  rw [add_comm,← Nat.cast_add]
  exact congrArg (fun x : ℕ => (x : ℂ)) h

end PathPeriods.Count
