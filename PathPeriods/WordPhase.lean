module

public import PathPeriods.Word
public import PathPeriods.SingleChord

@[expose] public section

noncomputable section

namespace PathPeriods.WordPhase

open Polynomial SingleGaussian Real

/-- The phase with angle measured in half-steps of the regular polygon. -/
def turn (d : ℕ) (i : ℝ) : ℂ := Complex.exp (((i * π / d : ℝ) : ℂ) * Complex.I)

private theorem add_turn (d : ℕ) (i j : ℝ) :
    turn d (i+j) = turn d i * turn d j := by
  rw [turn, turn, turn, add_mul, add_div, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem root_power (d k : ℕ) :
    Complex.exp (2 * π * Complex.I / d) ^ k = turn d (k + (k : ℝ)) := by
  rw [← Complex.exp_natCast_mul, turn]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast]
  simp only [div_eq_mul_inv]
  ring

private theorem chord (d k : ℕ) :
    1 - Complex.exp (2 * π * Complex.I / d) ^ k =
      (-2 * Complex.I) * (sin (k * π / d) : ℝ) * turn d k := by
  let x : ℝ := k * π / d
  have h : (1 : ℂ) = Complex.exp (-↑x * Complex.I) * turn d k := by
    change 1 = Complex.exp (-↑x * Complex.I) * Complex.exp (↑x * Complex.I)
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  rw [root_power, add_turn, h, ← sub_mul]
  congr 1
  change Complex.exp (-↑x * Complex.I) - Complex.exp (↑x * Complex.I) =
    (-2 * Complex.I) * ↑(sin x)
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_sin]
  ring

private theorem sine_pos {k d : ℕ} (hk : 0 < k) (hlt : k < d) :
    0 < sin (k * π / d) := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  apply sin_pos_of_pos_of_lt_pi (div_pos (mul_pos (Nat.cast_pos.mpr hk) pi_pos) hd)
  rw [div_lt_iff₀ hd, mul_comm π]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) pi_pos

/-- Transfer one site between the two sides of the Gaussian rectangle. -/
private theorem ratio {N m d : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d) (hm : 0 < m)
    (hN : N+1 < d) (hnz : (G N m).eval z ≠ 0) :
    (G (N+1) (m-1)).eval z / (G N m).eval z = (1-z^m)/(1-z^(N+1)) := by
  have h : G (N+1) (m-1) * Poles.factor ℂ (N+1) = G N m * Poles.factor ℂ m := by
    apply mul_right_cancel₀ (Poles.Q_ne_zero (K := ℂ) (m-1))
    apply mul_right_cancel₀ (Poles.Q_ne_zero (K := ℂ) N)
    calc
      _ = G (N+1) (m-1) * Poles.Q ℂ (N+1) * Poles.Q ℂ (m-1) := by
        rw [Q_step]
        ac_rfl
      _ = G N m * Poles.Q ℂ N * Poles.Q ℂ m := by
        rw [product, product, show N+1+(m-1) = N+m by omega]
      _ = _ := by
        have hq := Q_step (m-1)
        rw [Nat.sub_add_cancel hm] at hq
        rw [hq]
        ac_rfl
  apply (div_eq_div_iff hnz (sub_ne_zero.mpr
    (hz.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero N) hN).symm)).mpr
  have he := congrArg (fun p : ℂ[X] => p.eval z) h
  simpa only [Poles.factor, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
    mul_comm (eval z (G N m))] using he

private theorem angle {N m d : ℕ} (hm : 2 ≤ m) (hd : 0 < d)
    (hlo : d < N+3*m) (hhi : N+2*m < d) (b : Bool) :
    ∃ i : ℝ, -(2 * (m : ℝ)) ≤ i ∧ i ≤ 4*(m : ℝ)-2 ∧
      -(Complex.exp (2 * π * Complex.I / d) ^ (N*b.toNat)) * turn d m =
        turn d i * turn d ↑(N+1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlo' : (d : ℝ) + 1 ≤ N + 3 * (m : ℝ) := by exact_mod_cast hlo
  have hhi' : (N : ℝ) + 2 * (m : ℝ) + 1 ≤ d := by exact_mod_cast hhi
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have he : (d : ℝ) * π / d = π := by rw [mul_comm, mul_div_cancel_right₀ _ hd']
  cases b with
  | false =>
    refine ⟨(m : ℝ)+d-N-1, by linarith, by linarith, ?_⟩
    have h : turn d d = -1 := by rw [turn, he, Complex.exp_pi_mul_I]
    simp only [Bool.toNat_false, Nat.mul_zero, pow_zero, Nat.cast_add, Nat.cast_one]
    rw [← h, ← add_turn, ← add_turn]
    congr 1
    ring
  | true =>
    refine ⟨(m : ℝ)+N-1-d, by linarith, by linarith, ?_⟩
    have h : turn d (-d) = -1 := by
      rw [turn, neg_mul, neg_div, he, Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I]
    simp only [Bool.toNat_true, Nat.mul_one, Nat.cast_add, Nat.cast_one]
    rw [root_power, ← neg_one_mul, ← h, ← add_turn, ← add_turn, ← add_turn]
    congr 1
    ring

/-- In the negative window both markings of the shifted Gaussian ratio
have a nonnegative amplitude and a phase in the same closed interval. -/
theorem phase {N m d : ℕ} (hm : 2 ≤ m) (hd : 3*m^2 < d) (hlo : d < N+3*m)
    (hhi : N+2*m < d) (hnz : (G N m).eval (Complex.exp (2 * π * Complex.I / d)) ≠ 0)
    (b : Bool) :
    ∃ (r : ℝ) (i : ℝ), 0 ≤ r ∧ -(2 * (m : ℝ)) ≤ i ∧ i ≤ 4*(m : ℝ)-2 ∧
      -(Complex.exp (2 * π * Complex.I / d) ^ (N*b.toNat)) *
          (G (N+1) (m-1)).eval (Complex.exp (2 * π * Complex.I / d)) /
            (G N m).eval (Complex.exp (2 * π * Complex.I / d)) =
        (r : ℂ) * turn d i := by
  have hd' : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd
  obtain ⟨i, il, iu, hi⟩ := angle hm hd' hlo hhi b
  have hs := sine_pos (k := m) (d := d) (by omega) (by omega)
  have ht := sine_pos (k := N+1) (d := d) (by omega) (by omega)
  refine ⟨_, i, (div_pos hs ht).le, il, iu, ?_⟩
  have hc : (-2 * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero
  have hu : turn d ↑(N+1) ≠ 0 := Complex.exp_ne_zero _
  rw [mul_div_assoc, ratio (Complex.isPrimitiveRoot_exp d hd'.ne') (by omega) (by omega) hnz,
    chord, chord, mul_div_mul_comm, mul_div_mul_left _ _ hc, Complex.ofReal_div,
    mul_left_comm, ← mul_div_assoc, hi, mul_div_cancel_right₀ _ hu]

end PathPeriods.WordPhase
