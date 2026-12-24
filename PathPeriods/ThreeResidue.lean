module

public import PathPeriods.ThreeFull

@[expose] public section

namespace PathPeriods.ThreeResidue

open Polynomial hiding factor
open SingleGaussian Poles ThreeNumerator

noncomputable section

/-- Coefficient of the summand omitting the factor with exponent a+b+1+i. -/
def A (b c i : ℕ) : ℂ[X] :=
  (-1 : ℂ[X])^i * X^(i*(i+1)/2) * G (c-i) (b+i)

variable {a b c d i t : ℕ} {z : ℂ}

/-- Remove a copy of 1-X^d precisely when d divides the exponent. -/
private def B (d t : ℕ) : ℂ[X] :=
  if d ∣ t then ∑ j ∈ Finset.range (t/d), ((X : ℂ[X])^d)^j else factor ℂ t

private def r (d t : ℕ) : ℂ[X] :=
  if d ∣ t then 1 else factor ℂ d

private theorem split_factor (d t : ℕ) :
    factor ℂ d * B d t = factor ℂ t * r d t := by
  by_cases h : d ∣ t
  · rw [B, r, ite_eq_left h, ite_eq_left h, mul_one, factor, factor, mul_neg_geom_sum,
      ← pow_mul, Nat.mul_div_cancel' h]
  · rw [B, r, ite_eq_right h, ite_eq_right h, mul_comm]

private theorem eval_B (hz : IsPrimitiveRoot z d) (h : d ∣ t) :
    (B d t).eval z = (↑(t/d) : ℂ) := by
  simp only [B, ite_eq_left h, eval_finsetSum, eval_pow, eval_X, hz.pow_eq_one, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private theorem eval_B_ne (hd : 0 < d) (hz : IsPrimitiveRoot z d) (ht : 0 < t) :
    (B d t).eval z ≠ 0 := by
  by_cases h : d ∣ t
  · rw [eval_B hz h]
    exact Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd ht h) hd).ne'
  · rw [B, ite_eq_right h]
    exact mt (factor_isRoot hz t).mp h

private def L (a b c d : ℕ) : ℂ[X] :=
  ∏ i ∈ Finset.range (c+1), B d (a+b+1+i)

private def omitB (a b c d i : ℕ) : ℂ[X] :=
  ∏ j ∈ (Finset.range (c+1)).erase i, B d (a+b+1+j)

private theorem split_L (a b d : ℕ) (hi : i ∈ Finset.range (c+1)) :
    L a b c d = B d (a+b+1+i) * omitB a b c d i :=
  (Finset.mul_prod_erase _ (fun j => B d (a+b+1+j)) hi).symm

private theorem eval_L_ne (a b c : ℕ) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    (L a b c d).eval z ≠ 0 := by
  rw [L, eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => eval_B_ne hd hz (by omega)

private def R (a b c d : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (c+1), A b c i * r d (a+b+1+i) * omitB a b c d i

/-- Clear each summand before specializing, so the remaining common
denominator L is nonzero at every primitive d-th root. -/
private theorem clear (a b c d : ℕ) :
    H a b c * factor ℂ d * L a b c d = tail ℂ (a+(b+c)+1) (c+1) * R a b c d := by
  rw [H, R, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [split_L a b d hi, split_tail a b c i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
    mul_assoc (_ * rest a b c i), ← mul_assoc (factor ℂ d), split_factor, A]
  ac_rfl

private theorem eval_R (a b c : ℕ) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    (R a b c d).eval z =
      (∑ i ∈ Finset.range (c+1), if d ∣ a+b+1+i then
        (A b c i).eval z / (↑((a+b+1+i)/d) : ℂ) else 0) * (L a b c d).eval z := by
  rw [R, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_mul, eval_mul, r]
  by_cases h : d ∣ a+b+1+i
  · have hn := eval_B_ne hd hz (show 0 < a+b+1+i by omega)
    rw [ite_eq_left h, ite_eq_left h, eval_one, mul_one, split_L a b d hi, eval_mul,
      ← eval_B hz h, ← mul_assoc, div_mul_cancel₀ _ hn]
  · have he : (factor ℂ d).eval z = 0 := (factor_isRoot hz d).mpr (dvd_refl d)
    rw [ite_eq_right h, ite_eq_right h, he, mul_zero, zero_mul, zero_mul]

private theorem multiplicities (a b c : ℕ) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    R a b c d ≠ 0 ∧
    rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) + rootMultiplicity z (R a b c d) =
      a/d + (b+c)/d + rootMultiplicity z (H a b c) + 1 := by
  have hL : ¬ IsRoot (L a b c d) z := eval_L_ne a b c hd hz
  have hL' : L a b c d ≠ 0 := fun e => hL (by rw [e, IsRoot.def, eval_zero])
  have hF := mul_ne_zero (ThreeSeries.nonzero a b c) (factor_ne_zero hd)
  have h₁ := mul_ne_zero hF hL'
  have h₂ := h₁
  rw [clear] at h₂
  refine ⟨right_ne_zero_of_mul h₂, ?_⟩
  have he := congrArg (rootMultiplicity z) (clear a b c d)
  rw [rootMultiplicity_mul h₁, rootMultiplicity_mul hF, rootMultiplicity_eq_zero hL,
    factor_mult hd hz hd, ite_eq_left (dvd_refl d), rootMultiplicity_mul h₂] at he
  rw [den, rootMultiplicity_mul (den_ne_zero a (b+c) (by omega)),
    rootMultiplicity_mul (mul_ne_zero (Q_ne_zero _) (Q_ne_zero _)), Q_mult hd hz, Q_mult hd hz]
  omega

/-- The whole tail can increase the pole order by at most one. -/
theorem pole_le (a b c : ℕ) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c) ≤
      a/d + (b+c)/d + 1 := by
  have h₀ := Nat.zero_le (a/d + (b+c)/d)
  have he := (multiplicities a b c hd hz).2
  omega

/-- Equality in the upper bound is equivalent to a nonzero weighted sum
over the omitted exponents divisible by d. This also holds for d = 1. -/
theorem pole_iff (a b c : ℕ) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c) =
      a/d + (b+c)/d + 1 ↔
    (∑ i ∈ Finset.range (c+1), if d ∣ a+b+1+i then
      (A b c i).eval z / (↑((a+b+1+i)/d) : ℂ) else 0) ≠ 0 := by
  have h₀ := Nat.zero_le (a/d + (b+c)/d)
  obtain ⟨hr,he⟩ := multiplicities a b c hd hz
  have hs : 0 < rootMultiplicity z (R a b c d) ↔ (R a b c d).eval z = 0 :=
    rootMultiplicity_pos hr
  rw [eval_R a b c hd hz, mul_eq_zero, or_iff_left (eval_L_ne a b c hd hz)] at hs
  rw [ne_eq, ← hs]
  omega

theorem pole {a b c d : ℕ} {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (h : (∑ i ∈ Finset.range (c+1), if d ∣ a+b+1+i then
      (A b c i).eval z / (↑((a+b+1+i)/d) : ℂ) else 0) ≠ 0) :
    rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c) =
      a/d + (b+c)/d + 1 :=
  (pole_iff a b c hd hz).mpr h

end
end PathPeriods.ThreeResidue
