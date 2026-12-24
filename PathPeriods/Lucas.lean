module

public import PathPeriods.SingleGaussian
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace PathPeriods.Lucas

open Polynomial hiding factor
open Poles SingleGaussian

noncomputable section

/-!
The full q-Lucas evaluation, with no bound on the number of complete
blocks. First extract one copy of 1-X^d from every factor 1-X^(kd).
All cancellations are in the polynomial ring, before specialization.
-/

/-- Q_n after removing its explicit copies of 1-X^d. -/
def clean (d : ℕ) : ℕ → ℂ[X]
  | 0 => 1
  | n+1 =>
    if d ∣ n+1 then
      clean d n * ∑ i ∈ Finset.range ((n+1)/d), (X^d)^i
    else
      clean d n * factor ℂ (n+1)

variable {A m n d r : ℕ} {ζ : ℂ}

theorem extract (d n : ℕ) :
    Q ℂ n = factor ℂ d ^ (n/d) * clean d n := by
  induction n with
  | zero => simp [Q, clean]
  | succ n ih =>
    rw [Q_step, ih, Nat.succ_div, clean]
    by_cases h : d ∣ n+1
    · have hh : factor ℂ (n+1) =
          factor ℂ d * ∑ i ∈ Finset.range ((n+1)/d), ((X : ℂ[X])^d)^i := by
        rw [factor, factor, mul_neg_geom_sum, ← pow_mul, Nat.mul_div_cancel' h]
      rw [ite_eq_left h, ite_eq_left h, pow_succ, hh]
      ac_rfl
    · rw [ite_eq_right h, ite_eq_right h, mul_assoc]
      rfl

/-- The partial block following k complete blocks has the same value
as the first r factors. -/
theorem eval_tail (hz : IsPrimitiveRoot ζ d) (k : ℕ) (hr : r < d) :
    eval ζ (clean d (d*k+r)) = eval ζ (clean d (d*k)) * eval ζ (Q ℂ r) := by
  induction r with
  | zero => simp [Q]
  | succ r ih =>
    have hn : ¬ d ∣ d*k+r+1 := by
      rw [Nat.add_assoc, Nat.dvd_add_right (Nat.dvd_mul_right d k)]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hr
    rw [← Nat.add_assoc, clean, ite_eq_right hn, eval_mul, ih (by omega), Q_step r, eval_mul,
      mul_assoc, factor, factor, eval_sub, eval_sub, eval_one, eval_X_pow, eval_X_pow,
      Nat.add_assoc, pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul]

/-- Each complete block contributes Q_(d-1) and the block number. -/
theorem eval_complete (hd : 0 < d) (hz : IsPrimitiveRoot ζ d) (k : ℕ) :
    eval ζ (clean d (d*k)) = (k.factorial : ℂ) * eval ζ (Q ℂ (d-1)) ^ k := by
  induction k with
  | zero => simp [clean]
  | succ k ih =>
    have hind : d * (k+1) = d*k+(d-1)+1 := by rw [Nat.mul_succ]; omega
    have hdiv : d ∣ d*k+(d-1)+1 := hind ▸ Nat.dvd_mul_right _ _
    have hq : (d*k+(d-1)+1)/d = k+1 := Nat.div_eq_of_eq_mul_right hd hind.symm
    rw [hind, clean, ite_eq_left hdiv, hq, eval_mul, eval_tail hz k (by omega), ih,
      eval_finsetSum, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    simp only [eval_pow, eval_X, hz.pow_eq_one, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    ac_rfl

theorem eval_clean (hd : 0 < d) (hz : IsPrimitiveRoot ζ d) (n : ℕ) :
    eval ζ (clean d n) =
      ((n/d).factorial : ℂ) * eval ζ (Q ℂ (d-1)) ^ (n/d) * eval ζ (Q ℂ (n%d)) := by
  have h := eval_tail hz (n/d) (Nat.mod_lt n hd)
  rw [Nat.div_add_mod, eval_complete hd hz] at h
  exact h

theorem eval_clean_ne_zero (hd : 0 < d) (hz : IsPrimitiveRoot ζ d) (n : ℕ) :
    eval ζ (clean d n) ≠ 0 := by
  rw [eval_clean hd hz]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
    (pow_ne_zero _ (eval_Q_ne_zero hz (by omega)))) (eval_Q_ne_zero hz (Nat.mod_lt n hd))

/-- The no-carry condition permits cancellation of all removed factors
without dividing by any zero value. -/
theorem clean_product (hd : 0 < d) (h : A%d + m%d < d) :
    G A m * clean d A * clean d m = clean d (A+m) := by
  have hdiv : (A+m)/d = A/d + m/d := by
    rw [Nat.add_div hd, ite_eq_right (Nat.not_le.mpr h), Nat.add_zero]
  have hp := product A m
  rw [extract d A, extract d m, extract d (A+m), hdiv, pow_add] at hp
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (A/d)
    (factor_ne_zero (K := ℂ) hd)) (pow_ne_zero (m/d) (factor_ne_zero (K := ℂ) hd)))
  rw [← hp]
  ac_rfl

private theorem cast_factorials (u v : ℕ) :
    (((u+v).choose v : ℕ) : ℂ) * (u.factorial : ℂ) * (v.factorial : ℂ) =
      ((u+v).factorial : ℂ) := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_choose_mul_factorial_mul_factorial]

/-- A complete-block binomial coefficient times the residual Gaussian. -/
theorem no_carry (hd : 0 < d) (hz : IsPrimitiveRoot ζ d) (h : A%d + m%d < d) :
    eval ζ (G A m) =
      (((A/d + m/d).choose (m/d) : ℕ) : ℂ) * eval ζ (G (A%d) (m%d)) := by
  have hdiv : (A+m)/d = A/d + m/d := by
    rw [Nat.add_div hd, ite_eq_right (Nat.not_le.mpr h), Nat.add_zero]
  have hmod : (A+m)%d = A%d + m%d := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt h]
  apply mul_right_cancel₀ (eval_clean_ne_zero hd hz m)
  apply mul_right_cancel₀ (eval_clean_ne_zero hd hz A)
  rw [mul_right_comm, mul_right_comm (_ * eval ζ (G (A%d) (m%d))),
    ← eval_mul, ← eval_mul, clean_product hd h, eval_clean hd hz, hdiv, hmod, pow_add,
    ← cast_factorials, ← product (A%d) (m%d), eval_mul, eval_mul,
    eval_clean hd hz A, eval_clean hd hz m]
  ac_rfl

theorem carry (hd : 0 < d) (hz : IsPrimitiveRoot ζ d) (h : d ≤ A%d + m%d) :
    eval ζ (G A m) = 0 := by
  have he := Q_mult hd hz (A+m)
  rw [← product, rootMultiplicity_mul (mul_ne_zero
      (mul_ne_zero (G_ne_zero A m) (Q_ne_zero A)) (Q_ne_zero m)),
    rootMultiplicity_mul (mul_ne_zero (G_ne_zero A m) (Q_ne_zero A)),
    Q_mult hd hz, Q_mult hd hz, Nat.add_div hd, ite_eq_left h] at he
  exact IsRoot.def.mp ((rootMultiplicity_pos (G_ne_zero A m)).mp (by omega))

/-- q-Lucas for any number of complete d-blocks, including zero. -/
theorem eval_G (hd : 2 ≤ d) (hz : IsPrimitiveRoot ζ d) :
    (G A m).eval ζ = if m%d ≤ (A+m)%d then
      (((A+m)/d).choose (m/d) : ℂ) * (G ((A+m)%d - m%d) (m%d)).eval ζ else 0 := by
  have hd' : 0 < d := by omega
  rw [Nat.add_mod]
  by_cases h : d ≤ A%d + m%d
  · have ha := Nat.mod_lt A hd'
    have hm := Nat.mod_lt m hd'
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show A%d + m%d - d < d by omega),
        ite_eq_right (by omega)]
    exact carry hd' hz h
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h), ite_eq_left (by omega),
        Nat.add_sub_cancel, Nat.add_div hd', ite_eq_right h, Nat.add_zero]
    exact no_carry hd' hz (Nat.lt_of_not_ge h)

end

end PathPeriods.Lucas
