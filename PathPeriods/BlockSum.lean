module

public import PathPeriods.ThreeForced

@[expose] public section

namespace PathPeriods.BlockSum

noncomputable section

def B (u t : ℕ) : ℂ := (-1:ℂ)^t * (u.choose t : ℂ)

def val (u C s L : ℕ) (w : ℂ) : ℂ :=
  B (u-1) C - w * (if L ≤ s then B (u-1) C else if C = 0 then 0 else B (u-1) (C-1))

/-- A proper alternating binomial prefix reduces to its boundary term. -/
theorem partial_sum {u C : ℕ} (hc : C < u) :
    (∑ t ∈ Finset.range (C+1), B u t) = B (u-1) C := by
  induction C with
  | zero => simp [B]
  | succ C ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    unfold B
    rw [Nat.choose_succ_right u C (by omega), Nat.cast_add, pow_succ]
    ring

private theorem B_ne {n k : ℕ} (hk : k ≤ n) : B n k ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')

private theorem adjacent {u k : ℕ} (hk : k+1 < u) :
    (u-1).choose (k+1) = (u-1).choose k ↔ u = 2*(k+1) := by
  have hr := Nat.choose_succ_right_eq (u-1) k
  constructor
  · intro h
    rw [h] at hr
    have := Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (show k ≤ u-1 by omega)) hr
    omega
  · intro h
    rw [show u-1-k = k+1 by omega] at hr
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hr

/-- Equal moduli force the two adjacent coefficients to be central.
The alternating signs then fix the phase. -/
theorem vanish {u C s L : ℕ} {w : ℂ} (hc : C < u) (hw : ‖w‖ = 1) :
    val u C s L w = 0 ↔ (L ≤ s ∧ w = 1) ∨ (s < L ∧ u = 2*C ∧ w = -1) := by
  unfold val
  rw [sub_eq_zero]
  by_cases h : L ≤ s
  · simp only [h, ite_true, not_lt.mpr h, false_and, or_false, true_and]
    constructor
    · intro he
      exact mul_right_cancel₀ (B_ne (show C ≤ u-1 by omega))
        (he.symm.trans (one_mul _).symm)
    · intro he
      rw [he, one_mul]
  simp only [h, ite_false, lt_of_not_ge h, false_and, false_or, true_and]
  cases C with
  | zero => simp [B, show u ≠ 0 by omega]
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    have hs (he : (u-1).choose (k+1) = (u-1).choose k) :
        B (u-1) (k+1) = -1 * B (u-1) k := by
      unfold B
      rw [he, pow_succ]
      ring
    constructor
    · intro he
      have hn := congrArg (fun z : ℂ => ‖z‖) he
      simp only [B, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        Complex.norm_natCast, hw, one_mul] at hn
      have heq : (u-1).choose (k+1) = (u-1).choose k := by exact_mod_cast hn
      exact ⟨(adjacent hc).mp heq, mul_right_cancel₀ (B_ne (show k ≤ u-1 by omega))
        (he.symm.trans (hs heq))⟩
    · rintro ⟨hu, rfl⟩
      exact hs ((adjacent hc).mpr hu)

end
end PathPeriods.BlockSum
