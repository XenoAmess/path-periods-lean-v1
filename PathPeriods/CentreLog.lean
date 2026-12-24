module

public import PathPeriods.SingleGaussian
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace PathPeriods.CentreLog

open Polynomial SingleGaussian Moments

/-- Logarithmic Euler derivative of a single linear factor. -/
def f (x : ℂ) : ℂ := x / (x - 1)

/-- Euler derivative of f. -/
def g (x : ℂ) : ℂ := -x / (x - 1)^2

def delta (M r : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range r, (((M+j+1 : ℕ) : ℂ) * f (z^(M+j+1)) -
    ((j+1 : ℕ) : ℂ) * f (z^(j+1)))

def curve (M r : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range r, (((M+j+1 : ℕ) : ℂ)^2 * g (z^(M+j+1)) -
    ((j+1 : ℕ) : ℂ)^2 * g (z^(j+1)))

variable {M r d K : ℕ} {z : ℂ} {p q : ℂ[X]} {a b c t : ℂ}

/- Record the first two logarithmic Euler derivatives by polynomial identities.
This lets us cancel the nonvanishing denominator after differentiating. -/
private def LogData (p : ℂ[X]) (z a b : ℂ) : Prop :=
  (euler p).eval z = a * p.eval z ∧
  (euler (euler p)).eval z = (b + a^2) * p.eval z

private theorem euler_mul (p q : ℂ[X]) : euler (p*q) = euler p * q + p * euler q := by
  rw [euler, derivative_mul, euler, euler]
  ring

private theorem euler_sub (p q : ℂ[X]) : euler (p-q) = euler p - euler q := by
  rw [euler, derivative_sub, mul_sub]
  rfl

private theorem eval_mul_first (z : ℂ) (p q : ℂ[X]) :
    (euler (p*q)).eval z = (euler p).eval z * q.eval z + p.eval z * (euler q).eval z := by
  rw [euler_mul, eval_add, eval_mul, eval_mul]

private theorem eval_mul_second (z : ℂ) (p q : ℂ[X]) :
    (euler (euler (p*q))).eval z = (euler (euler p)).eval z * q.eval z +
      2 * (euler p).eval z * (euler q).eval z + p.eval z * (euler (euler q)).eval z := by
  have add (u v : ℂ[X]) : euler (u+v) = euler u + euler v := by
    rw [euler, derivative_add, mul_add]
    rfl
  rw [euler_mul, add, eval_add, eval_mul_first, eval_mul_first]
  ring

private theorem LogData.mul (hp : LogData p z a b) (hq : LogData q z c t) :
    LogData (p*q) z (a+c) (b+t) := by
  constructor
  · rw [eval_mul_first, eval_mul, hp.1, hq.1]
    ring
  · rw [eval_mul_second, eval_mul, hp.1, hp.2, hq.1, hq.2]
    ring

private theorem LogData.cancel (hpq : LogData (p*q) z a b) (hq : LogData q z c t)
    (hne : q.eval z ≠ 0) : LogData p z (a-c) (b-t) := by
  have h₁ : (euler p).eval z = (a-c) * p.eval z := by
    apply mul_right_cancel₀ hne
    apply add_right_cancel (b := p.eval z * (euler q).eval z)
    rw [← eval_mul_first, hpq.1, eval_mul, hq.1]
    ring
  refine ⟨h₁, ?_⟩
  apply mul_right_cancel₀ hne
  apply add_right_cancel (b := 2 * (euler p).eval z * (euler q).eval z)
  apply add_right_cancel (b := p.eval z * (euler (euler q)).eval z)
  rw [← eval_mul_second, hpq.2, eval_mul, h₁, hq.1, hq.2]
  ring

private theorem euler_X_pow (n : ℕ) : euler (X^n : ℂ[X]) = C (n : ℂ) * X^n := by
  simpa only [map_one, one_mul] using euler_term (1 : ℂ) n

private theorem eval_X_first (z : ℂ) (n : ℕ) :
    (euler (X^n)).eval z = (n : ℂ) * z^n := by
  rw [euler_X_pow, eval_mul, eval_C, eval_pow, eval_X]

private theorem eval_X_second (z : ℂ) (n : ℕ) :
    (euler (euler (X^n))).eval z = (n : ℂ)^2 * z^n := by
  rw [euler_X_pow, euler_term, eval_mul, eval_C, eval_pow, eval_X, sq]

private theorem factor_data (n : ℕ) (hn : (Poles.factor ℂ n).eval z ≠ 0) :
    LogData (Poles.factor ℂ n) z ((n : ℂ) * f (z^n)) ((n : ℂ)^2 * g (z^n)) := by
  rw [Poles.factor, eval_sub, eval_one, eval_pow, eval_X] at hn
  have h : z^n - 1 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hn).symm
  have he : euler (1 : ℂ[X]) = 0 := by simp [euler]
  have he' : euler (0 : ℂ[X]) = 0 := by simp [euler]
  unfold LogData Poles.factor f g
  simp only [euler_sub, he, he', eval_sub, eval_zero, eval_one, eval_X_first,
    eval_X_second, eval_pow, eval_X]
  constructor <;> field_simp <;> ring

private theorem prod_data (e : ℕ → ℕ) (m : ℕ)
    (hn : (∏ j ∈ Finset.range m, Poles.factor ℂ (e j)).eval z ≠ 0) :
    LogData (∏ j ∈ Finset.range m, Poles.factor ℂ (e j)) z
      (∑ j ∈ Finset.range m, (e j : ℂ) * f (z^e j))
      (∑ j ∈ Finset.range m, (e j : ℂ)^2 * g (z^e j)) := by
  induction m with
  | zero => simp [LogData, euler]
  | succ m ih =>
    rw [Finset.prod_range_succ, eval_mul] at hn
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih (left_ne_zero_of_mul hn)).mul (factor_data _ (right_ne_zero_of_mul hn))

private theorem gaussian_data (hr : r < d) (hz : IsPrimitiveRoot z d)
    (he : (G M r).eval z = z^K) : LogData (G M r) z (delta M r z) (curve M r z) := by
  have hq := eval_Q_ne_zero hz hr
  have hn : (∏ j ∈ Finset.range r, Poles.factor ℂ (M+j+1)).eval z ≠ 0 := by
    rw [← block_product, eval_mul, he]
    exact mul_ne_zero (pow_ne_zero _ (hz.ne_zero (by omega))) hq
  have hp := prod_data (fun j => M+j+1) r hn
  rw [← block_product] at hp
  rw [delta, curve, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  exact hp.cancel (prod_data (fun j => j+1) r hq) hq

private theorem simple_euler (hz : z ≠ 0) (hr : p.IsRoot z)
    (hne : (euler p).eval z ≠ 0) : rootMultiplicity z p = 1 := by
  have hp : p ≠ 0 := by
    intro he
    exact hne (by simp [he, euler])
  have hpos := (rootMultiplicity_pos hp).mpr hr
  have hm := euler_mult hz hp hr
  rw [rootMultiplicity_eq_zero (show ¬(euler p).IsRoot z from hne)] at hm
  omega

/-- Inequality of the first logarithmic derivatives forces a simple zero. -/
theorem simple (hr : r < d) (hz : IsPrimitiveRoot z d) (he : (G M r).eval z = z^K)
    (hδ : delta M r z ≠ (K : ℂ)) : rootMultiplicity z (G M r - X^K) = 1 := by
  have hn := hz.ne_zero (by omega)
  apply simple_euler hn
  · rw [IsRoot.def, eval_sub, eval_pow, eval_X, he, sub_self]
  · rw [euler_sub, eval_sub, (gaussian_data hr hz he).1, he, eval_X_first, ← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hδ) (pow_ne_zero _ hn)

/-- After first-order contact, nonzero logarithmic curvature gives a double zero. -/
theorem double (hr : r < d) (hz : IsPrimitiveRoot z d) (he : (G M r).eval z = z^K)
    (hδ : delta M r z = (K : ℂ)) (hc : curve M r z ≠ 0) :
    rootMultiplicity z (G M r - X^K) = 2 := by
  have hn := hz.ne_zero (by omega)
  have hdata := gaussian_data hr hz he
  have hroot : (G M r - X^K).IsRoot z := by
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, he, sub_self]
  have h₁ : (euler (G M r - X^K)).IsRoot z := by
    rw [IsRoot.def, euler_sub, eval_sub, hdata.1, he, hδ, eval_X_first, sub_self]
  have h₂ : (euler (euler (G M r - X^K))).eval z ≠ 0 := by
    rw [euler_sub, euler_sub, eval_sub, hdata.2, he, hδ, eval_X_second, ← sub_mul,
      add_sub_cancel_right]
    exact mul_ne_zero hc (pow_ne_zero _ hn)
  have hp : G M r - X^K ≠ 0 := by
    intro h
    exact h₂ (by simp [h, euler])
  have hm := euler_mult hn hp hroot
  rw [simple_euler hn h₁ h₂] at hm
  omega

end PathPeriods.CentreLog
