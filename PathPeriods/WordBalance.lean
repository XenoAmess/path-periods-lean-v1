module

public import PathPeriods.WordSecond

@[expose] public section
noncomputable section

namespace PathPeriods.WordBalance

open Polynomial WordSecond Poles
variable {W : Polynomial ℂ[X]} {m h B : ℕ}

private theorem triangular (m : ℕ) : 2 * tri m = m * (m+1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)

private theorem centered (hm : 2*h = m) : (m+1)*h = tri m := by
  apply Nat.mul_left_cancel (show 0 < 2 by decide)
  rw [triangular, ← hm]
  ring

private theorem slots_step (m : ℕ) :
    slots (m+1) = slots m * (C (X^(m+1)) - X) := by
  rw [slots, slots, Finset.prod_range_succ]

private theorem slots_one (m : ℕ) :
    (slots m).eval 1 = (-1 : ℂ[X])^m * Q ℂ m := by
  induction m with
  | zero => simp [slots, Q]
  | succ m ih =>
    rw [slots_step, eval_mul, ih, eval_sub, eval_C, eval_X, SingleGaussian.Q_step,
      Poles.factor, pow_succ (-1 : ℂ[X]) m]
    ring

private theorem q_zero (m : ℕ) : (Q ℂ m).eval 0 = 1 := by
  simp [Q, Poles.factor, eval_prod]

private theorem derivative_slots (m : ℕ) :
    ((derivative (slots m)).eval 1).eval 0 = (-1 : ℂ)^m * m := by
  induction m with
  | zero => simp [slots]
  | succ m ih =>
    rw [slots_step, derivative_mul, derivative_sub, derivative_X, derivative_C,
      eval_add, eval_mul, eval_mul, eval_sub, eval_sub, eval_C, eval_X,
      eval_add, eval_mul, ih, eval_mul, slots_one m]
    simp only [eval_sub, eval_zero, eval_one, eval_neg, eval_mul, eval_pow, eval_X,
      zero_pow (Nat.succ_ne_zero m), q_zero, Nat.cast_add, Nat.cast_one, pow_succ (-1 : ℂ)]
    ring

private theorem prefactor_ne (m B : ℕ) : (X^(m+1)*X^B : ℂ[X]) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ X_ne_zero)

private theorem balance_zero (hr : relation W m h B) :
    W.eval 1 = 0 ↔ (balance m h).eval 1 = 0 := by
  have he := congrArg (eval (1 : ℂ[X])) hr
  simp only [eval_mul, eval_sub, eval_X, eval_C] at he
  have hn : (X^(m+1) - 1 : ℂ[X]) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ← sub_ne_zero]
    exact factor_ne_zero (Nat.succ_pos m)
  rw [← mul_eq_zero_iff_left (mul_ne_zero
    (pow_ne_zero ((m+1)*h) (X_ne_zero (R := ℂ))) hn), he,
    mul_eq_zero_iff_left (prefactor_ne m B)]

theorem classify (hm : 0 < m) (hr : relation W m h B) : W.eval 1 = 0 ↔ 2*h = m := by
  rw [balance_zero hr, balance, eval_sub, eval_mul, eval_C, slots_one,
    eval_mul, eval_C, eval_X_pow, one_pow, mul_one, sub_eq_zero,
    ← mul_assoc, mul_comm (Q ℂ m), mul_left_inj' (Q_ne_zero (K := ℂ) m)]
  constructor
  · intro he
    have hu := congrArg (eval (1 : ℂ)) he
    simp only [eval_mul, eval_X, one_pow, one_mul, eval_pow, eval_neg, eval_one] at hu
    have hs : (-1 : ℂ[X])^m = 1 := by
      simpa only [map_pow, map_neg, map_one] using congrArg (C : ℂ → ℂ[X]) hu
    rw [hs, mul_one] at he
    have hd := congrArg natDegree he
    rw [natDegree_X_pow, natDegree_X_pow] at hd
    apply Nat.mul_left_cancel (Nat.add_pos_left hm 1)
    calc
      _ = 2 * ((m+1) * h) := by ring
      _ = _ := by rw [hd, triangular, Nat.mul_comm m]
  · intro ht
    rw [centered ht]
    have hs : (-1 : ℂ[X])^m = 1 := by
      rw [← ht, pow_mul]
      simp
    rw [hs, mul_one]

/-- A second zero would force the univariate derivatives to agree.
After cancelling the common monomial, evaluation at zero gives m = h. -/
theorem simple (hm : 0 < m) (hr : relation W m h B) (hz : W.eval 1 = 0) :
    (derivative W).eval 1 ≠ 0 := by
  intro hd
  have ht := (classify hm hr).mp hz
  have he := congrArg (fun p : Polynomial ℂ[X] => (derivative p).eval 1) hr
  change (derivative (_ * W)).eval 1 = (derivative (_ * balance m h)).eval 1 at he
  rw [derivative_mul, eval_add, eval_mul, hz, mul_zero, eval_mul, hd, mul_zero,
    add_zero, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C] at he
  have h0 := (mul_eq_zero_iff_left (prefactor_ne m B)).mp he.symm
  rw [balance, centered ht, derivative_sub, derivative_mul, derivative_C, zero_mul,
    zero_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    eval_sub, eval_mul, eval_C, eval_mul, eval_C, eval_mul, eval_C,
    eval_X_pow, one_pow, mul_one, sub_eq_zero, mul_comm (Q ℂ m), mul_assoc,
    mul_right_inj' (pow_ne_zero _ X_ne_zero)] at h0
  have heq := congrArg (eval (0 : ℂ)) h0
  have hs : (-1 : ℂ)^m = 1 := by rw [← ht, pow_mul]; simp
  rw [derivative_slots, hs, one_mul, eval_mul, q_zero, one_mul, eval_natCast,
    Nat.cast_inj] at heq
  omega

end PathPeriods.WordBalance
