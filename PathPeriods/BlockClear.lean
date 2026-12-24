module

public import PathPeriods.ThreeForced

@[expose] public section

namespace PathPeriods.BlockClear

open Polynomial hiding factor
open SingleGaussian Poles ThreeNumerator ThreeResidue

noncomputable section

variable {a b c d : ℕ} {z : ℂ}

/-- Clear the regular representatives simultaneously. Each summand has the
same tail after multiplying by the product of the local denominators. -/
private theorem clear (f : ℕ → ℂ)
    (h : ∀ i, i ≤ c → ∃ U V : ℂ[X], V.eval z ≠ 0 ∧
      A b c i * V = factor ℂ (a+b+1+i) * U ∧ U.eval z = f i * V.eval z) :
    ∃ L R : ℂ[X], L.eval z ≠ 0 ∧
      H a b c * L = tail ℂ (a+(b+c)+1) (c+1) * R ∧
      R.eval z = (∑ i ∈ Finset.range (c+1), f i) * L.eval z := by
  choose! U V hUV using h
  let L := ∏ i ∈ Finset.range (c+1), V i
  let omitV := fun i => ∏ j ∈ (Finset.range (c+1)).erase i, V j
  have splitL (i : ℕ) (hi : i ∈ Finset.range (c+1)) : L = V i * omitV i :=
    (Finset.mul_prod_erase _ V hi).symm
  refine ⟨L, ∑ i ∈ Finset.range (c+1), U i * omitV i, ?_, ?_, ?_⟩
  · unfold L
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi =>
      (hUV i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  · rw [H, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    change A b c i * rest a b c i * L = _
    rw [splitL i hi, split_tail a b c i hi', mul_mul_mul_comm,
      (hUV i hi').2.1]
    ac_rfl
  · rw [eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_mul, (hUV i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2.2,
      splitL i hi, eval_mul, mul_assoc]

/-- If the sum of the regular representatives is nonzero, the two Q factors
give the exact pole multiplicity for an arbitrary positive order. -/
theorem nonzero_sum (hd : 0 < d) (hz : IsPrimitiveRoot z d) (f : ℕ → ℂ)
    (h : ∀ i, i ≤ c → ∃ U V : ℂ[X], V.eval z ≠ 0 ∧
      A b c i * V = factor ℂ (a+b+1+i) * U ∧ U.eval z = f i * V.eval z)
    (hf : (∑ i ∈ Finset.range (c+1), f i) ≠ 0) :
    rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c) =
      a/d + (b+c)/d := by
  obtain ⟨L,R,hL,he,hv⟩ := clear f h
  have hn : ¬ IsRoot L z := hL
  have hL' : L ≠ 0 := fun e => hL (by rw [e,eval_zero])
  have hh := mul_ne_zero (ThreeSeries.nonzero a b c) hL'
  have hh' := hh
  rw [he] at hh'
  have hn' : ¬ IsRoot R z := by rw [IsRoot.def,hv]; exact mul_ne_zero hf hL
  have hr := congrArg (rootMultiplicity z) he
  rw [rootMultiplicity_mul hh,rootMultiplicity_mul hh',rootMultiplicity_eq_zero hn,
    rootMultiplicity_eq_zero hn'] at hr
  rw [den, rootMultiplicity_mul (den_ne_zero a (b+c) (by omega)),
    rootMultiplicity_mul (mul_ne_zero (Q_ne_zero _) (Q_ne_zero _)), Q_mult hd hz, Q_mult hd hz]
  have := Nat.zero_le (a/d + (b+c)/d)
  omega

private theorem compare_orders (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (hm : d ∣ b+c) (hm0 : 0 < b+c) (hl : a+1 < d) (f : ℕ → ℂ)
    (h : ∀ i, i ≤ c → ∃ U V : ℂ[X], V.eval z ≠ 0 ∧
      A b c i * V = factor ℂ (a+b+1+i) * U ∧ U.eval z = f i * V.eval z) :
    rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c) ≤
      (b+c)/d ∧
    (rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c) <
      (b+c)/d ↔ (∑ i ∈ Finset.range (c+1), f i) = 0) := by
  obtain ⟨L, R, hL, he, hv⟩ := clear f h
  have hn : ¬ IsRoot L z := hL
  have hL' : L ≠ 0 := fun e => hL (by rw [e, eval_zero])
  have h₁ := mul_ne_zero (ThreeSeries.nonzero a b c) hL'
  have h₂ := h₁
  rw [he] at h₂
  have hs : 0 < rootMultiplicity z R ↔ R.eval z = 0 :=
    rootMultiplicity_pos (right_ne_zero_of_mul h₂)
  rw [hv, mul_eq_zero, or_iff_left hL] at hs
  have hr := congrArg (rootMultiplicity z) he
  rw [rootMultiplicity_mul h₁, rootMultiplicity_eq_zero hn, rootMultiplicity_mul h₂] at hr
  have hp : 0 < (b+c)/d := Nat.div_pos (Nat.le_of_dvd hm0 hm) hd
  rw [den, rootMultiplicity_mul (den_ne_zero a (b+c) (by omega)),
    rootMultiplicity_mul (mul_ne_zero (Q_ne_zero _) (Q_ne_zero _)), Q_mult hd hz, Q_mult hd hz,
    Nat.div_eq_of_lt (show a < d by omega), ← hs]
  omega

/-- Regularity of every summand after removing the tail bounds the pole
order by the number of complete blocks. -/
theorem pole_le (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (hm : d ∣ b+c) (hm0 : 0 < b+c) (hl : a+1 < d) (f : ℕ → ℂ)
    (h : ∀ i, i ≤ c → ∃ U V : ℂ[X], V.eval z ≠ 0 ∧
      A b c i * V = factor ℂ (a+b+1+i) * U ∧ U.eval z = f i * V.eval z) :
    rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c) ≤
      (b+c)/d :=
  (compare_orders hd hz hm hm0 hl f h).1

/-- The pole order drops below the number of complete blocks exactly
when the values of the regular representatives sum to zero. -/
theorem drop_iff (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (hm : d ∣ b+c) (hm0 : 0 < b+c) (hl : a+1 < d) (f : ℕ → ℂ)
    (h : ∀ i, i ≤ c → ∃ U V : ℂ[X], V.eval z ≠ 0 ∧
      A b c i * V = factor ℂ (a+b+1+i) * U ∧ U.eval z = f i * V.eval z) :
    rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c) <
      (b+c)/d ↔ (∑ i ∈ Finset.range (c+1), f i) = 0 :=
  (compare_orders hd hz hm hm0 hl f h).2

end
end PathPeriods.BlockClear
