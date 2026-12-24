module

public import PathPeriods.Word
public import PathPeriods.SingleChord

@[expose] public section

noncomputable section

namespace PathPeriods.WordChord

open Polynomial SingleGaussian Real

theorem nz {N m d : ℕ} (hd : N+m < d) :
    (G N m).eval (Complex.exp (2 * π * Complex.I / d)) ≠ 0 := by
  intro h
  apply eval_Q_ne_zero (Complex.isPrimitiveRoot_exp d (by omega)) hd
  rw [← product, eval_mul, eval_mul, h, zero_mul, zero_mul]

private def chord (d i : ℕ) : ℝ := ‖1 - Complex.exp (2 * π * Complex.I / d) ^ i‖

private theorem chord_pos {d i : ℕ} (hi : 0 < i) (hd : i < d) :
    0 < chord d i := by
  simpa only [chord, pow_zero, sub_self, norm_zero] using
    SingleChord.chord_lt hi (show 0 + i < d by omega)

private theorem chord_le {d i j : ℕ} (hij : i ≤ j) (hs : i+j ≤ d) :
    chord d i ≤ chord d j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  rcases hs.lt_or_eq with h' | h'
  · exact (SingleChord.chord_lt h h').le
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (i : ℝ) * (2 * π / d) + (j : ℝ) * (2 * π / d) = 2 * π := by
    rw [← add_mul, ← Nat.cast_add, h', mul_comm, div_mul_cancel₀ _ hd.ne']
  unfold chord
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), SingleChord.chord_sq,
    SingleChord.chord_sq, eq_sub_of_add_eq he, cos_two_pi_sub]

/-- The first doubled chord already exceeds three halves of the original. -/
private theorem doubled {m d : ℕ} (hm : 2 ≤ m) (hd : 3*m^2 < d) :
    3 * chord d m < 2 * chord d (2*m) := by
  have hmd : 6*m < d := by nlinarith
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht := div_pos Real.two_pi_pos hd'
  have hα : (m : ℝ) * (2 * π / d) ≤ π / 3 := by
    have h := (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmd) ht).trans_eq
      ((mul_comm _ _).trans (div_mul_cancel₀ _ hd'.ne'))
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  have hc : 1 / 2 ≤ cos ((m : ℝ) * (2 * π / d)) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg _) ht.le)
      (by linarith [Real.pi_pos]) hα
  have he : chord d (2*m) ^ 2 =
      (2 + 2 * cos ((m : ℝ) * (2 * π / d))) * chord d m ^ 2 := by
    unfold chord
    rw [SingleChord.chord_sq, SingleChord.chord_sq, Nat.cast_mul, Nat.cast_ofNat,
      mul_assoc, cos_two_mul]
    ring
  have hp := chord_pos (d := d) (i := m) (by omega) (by omega)
  have hq : 0 < chord d (2*m) := chord_pos (by omega) (by omega)
  rw [← sq_lt_sq₀ (mul_nonneg (by norm_num) hp.le) (mul_nonneg (by norm_num) hq.le),
    mul_pow, mul_pow, he, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hp _)

/-- Cancel before evaluating, so the identity holds even at a root of a factor. -/
private theorem step (N d : ℕ) {m : ℕ} (hm : 0 < m) :
    ‖(G N m).eval (Complex.exp (2 * π * Complex.I / d))‖ * chord d m =
      ‖(G N (m-1)).eval (Complex.exp (2 * π * Complex.I / d))‖ * chord d (N+m) := by
  have he : G N m * Poles.factor ℂ m = G N (m-1) * Poles.factor ℂ (N+m) := by
    cases m with
    | zero => omega
    | succ k =>
      rw [Nat.succ_sub_one, ← Nat.add_assoc]
      apply mul_right_cancel₀ (Poles.Q_ne_zero (K := ℂ) k)
      rw [mul_right_comm, mul_assoc, ← Q_step, block_product, Finset.prod_range_succ,
        mul_right_comm, block_product]
  simpa only [eval_mul, Poles.factor, eval_sub, eval_one, eval_pow, eval_X, norm_mul, chord]
    using congrArg (fun p : ℂ[X] => ‖p.eval (Complex.exp (2 * π * Complex.I / d))‖) he

theorem mono {N k m d : ℕ} (hk : k ≤ m) (hd : N+2*m < d) :
    ‖(G N k).eval (Complex.exp (2 * π * Complex.I / d))‖ ≤
      ‖(G N m).eval (Complex.exp (2 * π * Complex.I / d))‖ := by
  induction m with
  | zero => rw [show k = 0 by omega]
  | succ m ih =>
    rcases hk.eq_or_lt with he | h
    · rw [he]
    apply le_trans (ih (by omega) (by omega))
    apply le_of_mul_le_mul_right _ (chord_pos (d := d) (i := m+1) (by omega) (by omega))
    rw [step N d (Nat.succ_pos m), Nat.succ_sub_one]
    exact mul_le_mul_of_nonneg_left (chord_le (by omega) (by omega)) (norm_nonneg _)

private theorem compare {a b : ℝ} {i j m d : ℕ} (ha : 0 < a) (hm : 2 ≤ m)
    (hd : 3*m^2 < d) (hi : i ≤ m) (hj : 2*m ≤ j) (hu : j+2*m ≤ d)
    (he : b * chord d i = a * chord d j) : 3*a < 2*b := by
  have hc : 3 * chord d i < 2 * chord d j :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (chord_le hi (by omega)) (by norm_num))
      ((doubled hm hd).trans_le
        (mul_le_mul_of_nonneg_left (chord_le hj (by omega)) (by norm_num)))
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ chord d i from norm_nonneg _)
  rw [mul_assoc 2, he]
  linarith only [mul_lt_mul_of_pos_left hc ha]

theorem bound {N m d : ℕ} (hm : 2 ≤ m) (hd : 3*m^2 < d) (hN : m ≤ N) (hu : N+3*m ≤ d) :
    3 * ‖(G N (m-1)).eval (Complex.exp (2 * π * Complex.I / d))‖ <
      2 * ‖(G N m).eval (Complex.exp (2 * π * Complex.I / d))‖ :=
  compare (norm_pos_iff.mpr (nz (by omega))) hm hd le_rfl (by omega) (by omega)
    (step N d (m := m) (by omega))

theorem neg_bound {N m d : ℕ} (hm : 2 ≤ m) (hd : 3*m^2 < d) (hN : 2*m ≤ N)
    (hu : N+2*m < d) :
    3 * ‖(G (N+1) (m-2)).eval (Complex.exp (2 * π * Complex.I / d))‖ <
      2 * ‖(G N m).eval (Complex.exp (2 * π * Complex.I / d))‖ := by
  have he := step (m-2) d (Nat.succ_pos N)
  rw [symmetry (m-2) (N+1), Nat.succ_sub_one, symmetry (m-2) N,
    show m-2+(N+1) = N+(m-1) by omega, show m-2 = m-1-1 by omega,
    ← step N d (show 0 < m-1 by omega)] at he
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (mono (k := m-1) (by omega) hu) (by norm_num))
  exact compare (norm_pos_iff.mpr (nz (by omega))) hm hd (by omega) (by omega) (by omega) he.symm

end PathPeriods.WordChord
