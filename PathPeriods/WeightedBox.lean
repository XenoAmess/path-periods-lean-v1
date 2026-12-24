module

public import PathPeriods.MajorIndex

@[expose] public section
noncomputable section

namespace PathPeriods.WeightedBox

open Poles
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- Independent nonnegative differences with an initial weight b. -/
def weight (d : ι → ℕ) (b : ℕ) (c : ι → ℕ) := b + ∑ i, d i * c i

def fibre (d : ι → ℕ) (b N : ℕ) (s : Finset ι) :=
  (Fintype.piFinset (fun _ : ι => Finset.range (N+1))).filter fun c =>
    weight d b c = N ∧ ∀ i, i ∉ s → c i = 0

def series (d : ι → ℕ) (b : ℕ) (s : Finset ι) : PowerSeries ℂ :=
  PowerSeries.mk fun N => ((fibre d b N s).card : ℂ)

variable {d : ι → ℕ} {b N : ℕ} {s : Finset ι} {c : ι → ℕ}

theorem mem (hd : ∀ i, 0 < d i) :
    c ∈ fibre d b N s ↔ weight d b c = N ∧ ∀ i, i ∉ s → c i = 0 := by
  rw [fibre,Finset.mem_filter,Fintype.mem_piFinset]
  refine ⟨And.right,fun h => ⟨fun i => ?_,h⟩⟩
  have h1 := Finset.single_le_sum (f:=fun j => d j * c j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [Finset.mem_range,← h.1]
  exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (hd i)).trans
    (h1.trans (Nat.le_add_left _ _)))

private def unit (i : ι) : ι → ℕ := fun j => if j = i then 1 else 0

private theorem raise (d : ι → ℕ) (b : ℕ) (c : ι → ℕ) (i : ι) :
    weight d b (c+unit i) = weight d b c + d i := by
  simp [weight,unit,Nat.mul_add,Finset.sum_add_distrib,mul_ite,add_assoc]

private theorem add_mem (hd : ∀ i, 0 < d i) {i : ι} (hi : i ∈ s) (h : d i ≤ N) :
    c+unit i ∈ (fibre d b N s).filter (fun f => f i ≠ 0) ↔
      c ∈ fibre d b (N-d i) s := by
  rw [Finset.mem_filter,mem hd,mem hd,raise]
  have hh : (∀ j, j ∉ s → (c+unit i) j = 0) ↔ ∀ j, j ∉ s → c j = 0 := by
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    have hne : j ≠ i := fun he => hj (he.symm ▸ hi)
    simp [unit,hne]
  rw [hh,show weight d b c = N-d i ↔ weight d b c+d i = N by omega]
  simp [unit]

private theorem nonzero (hd : ∀ i, 0 < d i) {i : ι} (hi : i ∈ s) (b N : ℕ) :
    (((fibre d b N s).filter (fun f => f i ≠ 0)).card : ℂ) =
      if d i ≤ N then ((fibre d b (N-d i) s).card : ℂ) else 0 := by
  split
  next h =>
    symm
    apply congrArg (fun k : ℕ => (k : ℂ))
    apply Finset.card_bij (fun c _ => c+unit i)
    · exact fun c hc => (add_mem hd hi h).mpr hc
    · exact fun _ _ _ _ he => add_right_cancel he
    · intro c hc
      have hpos := (Finset.mem_filter.mp hc).2
      have he : c-unit i+unit i = c := by
        funext j
        apply Nat.sub_add_cancel
        by_cases hj : j=i
        · subst j; simp [unit]; omega
        · simp [unit,hj]
      exact ⟨c-unit i,(add_mem hd hi h).mp (he.symm ▸ hc),he⟩
  next h =>
    have he : (fibre d b N s).filter (fun f => f i ≠ 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨hc,hi'⟩ := Finset.mem_filter.mp hc
      have h1 := Finset.single_le_sum (f:=fun j => d j * c j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      apply h
      rw [← ((mem hd).mp hc).1]
      exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi')).trans
        (h1.trans (Nat.le_add_left _ _))
    rw [he,Finset.card_empty,Nat.cast_zero]

theorem step (hd : ∀ i, 0 < d i) {i : ι} (hi : i ∈ s) (b : ℕ) :
    series d b s * (factor ℂ (d i) : PowerSeries ℂ) = series d b (s.erase i) := by
  apply PowerSeries.ext
  intro N
  rw [factor,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X,
    mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',series,series]
  simp only [PowerSeries.coeff_mk]
  have he : fibre d b N (s.erase i) = (fibre d b N s).filter (fun f => f i = 0) := by
    ext c
    rw [Finset.mem_filter,mem hd,mem hd]
    simp only [Finset.mem_erase,not_and_or,not_not]
    grind
  rw [← nonzero hd hi,he,sub_eq_iff_eq_add,← Nat.cast_add]
  exact congrArg (fun k : ℕ => (k : ℂ))
    (Finset.card_filter_add_card_filter_not (s:=fibre d b N s) (fun c => c i = 0)).symm

theorem product (hd : ∀ i, 0 < d i) (b : ℕ) (s : Finset ι) :
    series d b s * ((∏ i ∈ s, factor ℂ (d i) : Polynomial ℂ) : PowerSeries ℂ) =
      PowerSeries.X ^ b := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Polynomial.coe_one,mul_one]
    apply PowerSeries.ext
    intro N
    rw [series,PowerSeries.coeff_mk,PowerSeries.coeff_X_pow]
    have he : fibre d b N ∅ = if N=b then {0} else ∅ := by
      ext c
      rw [mem hd]
      by_cases hc : c = 0
      · subst c; split <;> simp_all [weight,eq_comm]
      · have hn : ¬∀ i, c i = 0 := fun h => hc (funext h)
        split <;> simp [hn,hc]
    rw [he]
    split <;> simp_all [eq_comm]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Polynomial.coe_mul,← mul_assoc,
      step hd (Finset.mem_insert_self _ _),Finset.erase_insert hi,ih]

end PathPeriods.WeightedBox
