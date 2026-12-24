module

public import PathPeriods.ThreeForced

@[expose] public section

namespace PathPeriods.BlockRatio

open Polynomial hiding factor
open SingleGaussian Poles

noncomputable section

/-- Lower the first side of the Gaussian rectangle before evaluating at a root. -/
private theorem lower {j : ℕ} (hj : 0 < j) (m : ℕ) :
    G j m * factor ℂ j = factor ℂ (j+m) * G (j-1) m := by
  cases j with
  | zero => omega
  | succ j =>
    rw [Nat.succ_sub_one]
    apply mul_right_cancel₀ (Q_ne_zero (K := ℂ) m)
    apply mul_right_cancel₀ (Q_ne_zero (K := ℂ) j)
    calc
      _ = G (j+1) m * Q ℂ (j+1) * Q ℂ m := by rw [Q_step]; ac_rfl
      _ = Q ℂ (j+1+m) := product _ _
      _ = Q ℂ (j+m) * factor ℂ (j+1+m) := by
        rw [show j+1+m = j+m+1 by omega, Q_step]
      _ = _ := by rw [← product j m]; ac_rfl

private def geom (d k : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range k, ((X : ℂ[X])^d)^i

private theorem split_factor (d k : ℕ) :
    factor ℂ d * geom d k = factor ℂ (k*d) := by
  rw [geom, factor, factor, mul_neg_geom_sum, ← pow_mul, Nat.mul_comm d k]

private theorem eval_geom {d : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d) (k : ℕ) :
    (geom d k).eval z = (k : ℂ) := by
  simp only [geom, eval_finsetSum, eval_pow, eval_X, hz.pow_eq_one, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Cancel the common factor of two complete blocks in the polynomial ring.
The denominator left after cancellation is a unit at every primitive d-th root. -/
theorem regular {d u t L : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d)
    (hl : 0 < L) (hd : L < d) (ht : t < u) :
    ∃ U V : ℂ[X], V.eval z ≠ 0 ∧
      G (t*d+L) (u*d-(t*d+L)) * V = factor ℂ ((u-t)*d) * U ∧
      U.eval z = ((G (t*d+L-1) (u*d-(t*d+L))).eval z * (u : ℂ) /
        (↑(u-t) : ℂ) / (1-z^L)) * V.eval z := by
  have hj : t*d+L ≤ u*d := by
    have h := Nat.mul_le_mul_right d (show t+1 ≤ u from ht)
    rw [Nat.succ_mul] at h
    omega
  have hf : (factor ℂ (t*d+L)).eval z = 1-z^L := by
    rw [factor, eval_sub, eval_one, eval_pow, eval_X, pow_add, Nat.mul_comm t d,
      pow_mul, hz.pow_eq_one, one_pow, one_mul]
  have hL : 1-z^L ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ne_eq, hz.pow_eq_one_iff_dvd]
    exact fun h => hd.not_ge (Nat.le_of_dvd hl h)
  have hu : (↑(u-t) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt ht).ne'
  refine ⟨G (t*d+L-1) (u*d-(t*d+L)) * geom d u,
    factor ℂ (t*d+L) * geom d (u-t), ?_, ?_, ?_⟩
  · rw [eval_mul, hf, eval_geom hz]
    exact mul_ne_zero hL hu
  · rw [← mul_assoc, lower (by omega), Nat.add_sub_of_le hj, ← split_factor d u,
      ← split_factor d (u-t)]
    ac_rfl
  · rw [eval_mul, eval_geom hz, eval_mul, hf, eval_geom hz, ← mul_assoc,
      div_mul_cancel₀ _ hL, div_mul_cancel₀ _ hu]

end
end PathPeriods.BlockRatio
