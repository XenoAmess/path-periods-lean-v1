module

public import PathPeriods.WordSub

@[expose] public section
noncomputable section

namespace PathPeriods.WordNonneg

open Polynomial Word WordSub WordCut SingleGaussian

theorem zero_mem (w : W) : 0 ∈ cuts w := by
  induction w with
  | nil => simp [cuts]
  | cons e v ih =>
    obtain ⟨s,b⟩ := e
    cases s <;> simp [cuts, ih]

theorem B_ne_zero (w : W) (j : ℕ) : B w j ≠ 0 := by
  induction w with
  | nil => simp [B]
  | cons e v ih =>
    obtain ⟨s,b⟩ := e
    cases s with
    | false =>
      rw [B]
      exact mul_ne_zero (pow_ne_zero _ X_ne_zero) ih
    | true =>
      rw [B]
      split
      · exact WordSeries.nonzero _ _
      · exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ X_ne_zero) ih)

theorem A_ne_zero (w : W) (j : ℕ) : A w j ≠ 0 :=
  mul_ne_zero (G_ne_zero _ _) (B_ne_zero w j)

/-- At a cut, the corresponding summand is the only one left. -/
theorem at_cut (w : W) {t : ℕ} (ht : t ∈ cuts w) : pos t w ≠ 0 := by
  rw [pos, Finset.sum_eq_single_of_mem t ht]
  · refine mul_ne_zero (mul_ne_zero (A_ne_zero _ _) (pow_ne_zero _ X_ne_zero)) ?_
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply sub_ne_zero.mpr
    intro he
    exact (Finset.mem_erase.mp hi).1 (by
      simpa only [natDegree_X_pow] using congrArg natDegree he)
  · intro j _ hj
    have hh := Finset.mem_erase.mpr ⟨Ne.symm hj,ht⟩
    rw [Finset.prod_eq_zero hh (by rw [sub_self]), mul_zero]

/-- At complementary index zero, the coefficient is a signed monomial. -/
theorem coeff_zero (w : W) {z : ℂ} (hz : z ≠ 0) : (A w 0).eval z ≠ 0 := by
  rw [A, G_zero_right, one_mul]
  induction w with
  | nil => simp [B]
  | cons e v ih =>
    obtain ⟨s,b⟩ := e
    cases s <;> simp [B, ih, hz]

/-- Away from the cuts, a primitive root of order the suffix length
kills every term except the one with complementary index zero. -/
theorem small (b : Bool) (v : W) (t : ℕ) (h : t ≤ v.length+1) :
    pos t ((false,b)::v) ≠ 0 := by
  by_cases ht : t ∈ cuts ((false,b)::v)
  · exact at_cut _ ht
  have hd : 0 < v.length+1 := Nat.succ_pos _
  let z := Complex.exp (2 * Real.pi * Complex.I / (v.length+1 : ℕ))
  have hz : IsPrimitiveRoot z (v.length+1) := Complex.isPrimitiveRoot_exp _ hd.ne'
  suffices (pos t ((false,b)::v)).eval z ≠ 0 by
    intro he
    exact this (by rw [he,eval_zero])
  rw [cuts] at ht
  rw [pos, cuts, eval_finsetSum, Finset.sum_eq_single_of_mem 0 (zero_mem v)]
  · rw [eval_mul, eval_mul, pow_zero, eval_one, mul_one, eval_prod]
    refine mul_ne_zero (coeff_zero _ (hz.ne_zero hd.ne')) (Finset.prod_ne_zero_iff.mpr ?_)
    intro i hi
    have hm := (Finset.mem_erase.mp hi).2
    rw [eval_sub,eval_X_pow,eval_X_pow]
    apply sub_ne_zero.mpr
    intro he
    have hil := Nat.lt_succ_of_le (WordCut.le hm)
    rcases h.eq_or_lt with heq | hlt
    · rw [heq, hz.pow_eq_one] at he
      exact hz.pow_ne_one_of_pos_of_lt (Finset.mem_erase.mp hi).1 hil he
    · exact ht ((hz.pow_inj hil hlt he) ▸ hm)
  · intro j hj hj0
    have hjm := Nat.lt_succ_of_le (WordCut.le hj)
    rw [eval_mul, eval_mul, A, eval_mul, List.length_cons,
      eval_carry hz (by omega) hjm (by omega), zero_mul, zero_mul, zero_mul]

/-- For sufficiently large t the cleared evaluation differs from the
ordinary numerator by a monomial independent of t. -/
theorem clear (w : W) {t : ℕ} (ht : w.length ≤ t) :
    pos t w = X ^ (∑ i ∈ cuts w, i) * WordCut.H w t := by
  rw [pos, H, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hprod :
      (∏ i ∈ (cuts w).erase j, (X^i - X^t : ℂ[X])) =
        (∏ i ∈ (cuts w).erase j, X^i) * R t ((cuts w).erase j) := by
    rw [R, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hle := (WordCut.le (Finset.mem_erase.mp hi).2).trans ht
    rw [Poles.factor, mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hle]
  rw [hprod, ← Finset.mul_prod_erase (cuts w) (fun i => (X : ℂ[X])^i) hj]
  ac_rfl

theorem high (a : ℕ) (w : W) : pos (a+w.length+1) w ≠ 0 := by
  rw [clear w (by omega)]
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (WordFull.H_ne a w)

theorem all_pos (b : Bool) (v : W) (t : ℕ) : pos t ((false,b)::v) ≠ 0 := by
  by_cases h : t ≤ v.length+1
  · exact small b v t h
  · have he : t = t-(v.length+2) + ((false,b)::v).length + 1 := by
      rw [List.length_cons]
      omega
    rw [he]
    exact high _ _

end PathPeriods.WordNonneg
