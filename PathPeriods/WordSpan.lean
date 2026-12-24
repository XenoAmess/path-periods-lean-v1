module

public import PathPeriods.WordNonneg

@[expose] public section
noncomputable section

namespace PathPeriods.WordSpan

open Polynomial hiding factor
open Word WordCut WordSub WordNonneg SingleGaussian Poles WordExpansion

/-- Before the shift at an old cut, its available degree increases by j. -/
private theorem step (v : W) {j : ℕ} (hj : j ∈ cuts v) :
    (nextEntry v j).natDegree = (A v j).natDegree + j := by
  have h := WordCut.le hj
  have hn : nextEntry v j ≠ 0 := mul_ne_zero (G_ne_zero _ _) (B_ne_zero _ _)
  have he := congrArg natDegree (entry_eq v hj)
  rw [natDegree_mul hn (factor_ne_zero (by omega)), degree_factor,
    natDegree_mul (A_ne_zero _ _) (factor_ne_zero (Nat.succ_pos _)), degree_factor] at he
  omega

private theorem entry_bound (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    (A w j).natDegree ≤ (Q ℂ w.length).natDegree := by
  induction w generalizing j with
  | nil =>
    obtain rfl : j = 0 := by simpa [cuts] using hj
    simp [A, G_zero_left, B]
  | cons e v ih =>
    obtain ⟨s,b⟩ := e
    have shift (h : j ∈ cuts v) (c : Bool) :
        (X^((v.length+1-j)*c.toNat) * nextEntry v j).natDegree ≤
        (Q ℂ (v.length+1)).natDegree := by
      refine le_trans natDegree_mul_le ?_
      rw [natDegree_X_pow, step v h, degree_Q_step]
      have := WordCut.le h
      have hi := ih h
      cases c <;> simp only [Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.mul_one] <;> omega
    rw [List.length_cons]
    cases s with
    | false =>
      rw [cuts] at hj
      rw [(entry_shift v b hj).1]
      exact shift hj b
    | true =>
      rw [cuts, Finset.mem_insert] at hj
      rcases hj with rfl | h
      · rw [entry_constant]
        refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
        rw [step v hi, degree_Q_step]
        exact Nat.add_le_add (ih hi) (Nat.le_succ_of_le (WordCut.le hi))
      · rw [(entry_shift v b h).2, natDegree_neg]
        exact shift h (!b)

private theorem twice_Q (n : ℕ) : 2*(Q ℂ n).natDegree = n*(n+1) := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    rw [degree_Q_step, Nat.mul_add, ih]
    ring

theorem coeff_bound (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    2*(WordCut.A w j).natDegree ≤ w.length*(w.length+1) := by
  rw [← twice_Q]
  exact Nat.mul_le_mul_left _ (entry_bound w hj)

/-- The q-degrees of all coefficients of a product of factors q^i − Z
are bounded by the sum of their indices. -/
private theorem product_span (s : Finset ℕ) (j : ℕ) :
    ((∏ i ∈ s, (C (X^i) - X : Polynomial ℂ[X])).coeff j).natDegree ≤ ∑ i ∈ s, i := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.prod_empty, coeff_one, Finset.sum_empty]
    split <;> simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, sub_mul, coeff_sub]
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [coeff_C_mul]
      refine le_trans natDegree_mul_le ?_
      rw [natDegree_X_pow]
      exact Nat.add_le_add_left (ih j) _
    · cases j with
      | zero => simp
      | succ j =>
        rw [coeff_X_mul]
        exact le_trans (ih j) (Nat.le_add_left _ _)

private theorem term (w : W) {k : ℕ} (hk : k ∈ cuts w) (j : ℕ) :
    ((C (A w k * X^(0+k)) * ∏ i ∈ (cuts w).erase k,
      (C (X^(0+i)) - X : Polynomial ℂ[X])).coeff j).natDegree ≤
    (Q ℂ w.length).natDegree + ∑ i ∈ cuts w, i := by
  simp only [Nat.zero_add, coeff_C_mul]
  refine le_trans natDegree_mul_le ?_
  refine le_trans (Nat.add_le_add natDegree_mul_le (product_span _ _)) ?_
  rw [natDegree_X_pow, Nat.add_assoc, Finset.add_sum_erase _ (fun i => i) hk]
  exact Nat.add_le_add_right (entry_bound w hk) _

theorem bound (b : Bool) (v : W) (j : ℕ) :
    ((WordSub.neg 0 ((false,b)::v)).coeff j).natDegree ≤ (v.length+1)^2 := by
  rw [WordSub.neg, finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine le_trans (term _ hk j) ?_
  rw [List.length_cons, cuts]
  have hs : cuts v ⊆ Finset.range (v.length+1) :=
    fun _ hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (WordCut.le hi))
  refine le_trans (Nat.add_le_add_left
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)) _) ?_
  have ht := twice_Q (v.length+1)
  have hu := Finset.sum_range_id_mul_two (v.length+1)
  rw [Nat.add_sub_cancel] at hu
  have he : (v.length+1)*(v.length+1+1) + (v.length+1)*v.length = 2*(v.length+1)^2 := by ring
  omega

end PathPeriods.WordSpan
