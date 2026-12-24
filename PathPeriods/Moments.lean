module

public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-!
At a nonzero point, the operator X d/dX lowers the multiplicity of
a root by one. It is diagonal on monomials, so ordinary power moments
give the complete vanishing test. Repeated exponents are allowed.
-/

namespace PathPeriods.Moments

open Polynomial
open scoped Polynomial

variable {K ι : Type*} [Field K]

noncomputable def euler (p : K[X]) : K[X] := X * derivative p

theorem euler_term (w : K) (e : ℕ) :
    euler (C w * X ^ e) = C (w * e) * X ^ e := by
  rw [euler, derivative_C_mul_X_pow]
  cases e with
  | zero => simp
  | succ e =>
    rw [Nat.succ_sub_one, mul_comm X, mul_assoc, ← pow_succ]

theorem iterate_sum (s : Finset ι) (w : ι → K) (e : ι → ℕ) (k : ℕ) :
    euler^[k] (∑ i ∈ s, C (w i) * X ^ e i) =
      ∑ i ∈ s, C (w i * (e i : K) ^ k) * X ^ e i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, euler, derivative_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← euler, euler_term, mul_assoc, ← pow_succ]

theorem eval_iterate_sum (s : Finset ι) (w : ι → K) (e : ι → ℕ) (k : ℕ) (z : K) :
    eval z (euler^[k] (∑ i ∈ s, C (w i) * X ^ e i)) =
      ∑ i ∈ s, w i * (e i : K) ^ k * z ^ e i := by
  rw [iterate_sum, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]

variable [CharZero K] {z : K} {p : K[X]}

theorem euler_ne_zero (hp : p ≠ 0) (hr : p.IsRoot z) :
    euler p ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  intro h
  rw [eq_C_of_derivative_eq_zero h] at hp hr
  exact not_isRoot_C _ _ (C_ne_zero.mp hp) hr

theorem euler_mult (hz : z ≠ 0) (hp : p ≠ 0) (hr : p.IsRoot z) :
    rootMultiplicity z (euler p) = rootMultiplicity z p - 1 := by
  have hn : ¬(X : K[X]).IsRoot z := by simpa [IsRoot.def] using hz
  have hX : X * derivative p ≠ 0 := euler_ne_zero hp hr
  rw [euler, rootMultiplicity_mul hX, rootMultiplicity_eq_zero hn, zero_add,
    derivative_rootMultiplicity_of_root hr]

theorem mult_iff_euler (hz : z ≠ 0) (hp : p ≠ 0) (L : ℕ) :
    L ≤ rootMultiplicity z p ↔ ∀ k < L, (euler^[k] p).IsRoot z := by
  induction L generalizing p with
  | zero => simp
  | succ L ih =>
    constructor
    · intro h
      have hr := (rootMultiplicity_pos hp).mp (show 0 < rootMultiplicity z p by omega)
      rintro (_ | k) hk
      · exact hr
      · rw [Function.iterate_succ_apply]
        apply (ih (euler_ne_zero hp hr)).mp _ k (Nat.lt_of_succ_lt_succ hk)
        rw [euler_mult hz hp hr]
        omega
    · intro h
      have hr : p.IsRoot z := h 0 (Nat.zero_lt_succ L)
      have hpos := (rootMultiplicity_pos hp).mpr hr
      have hL : L ≤ rootMultiplicity z (euler p) := by
        apply (ih (euler_ne_zero hp hr)).mpr
        intro k hk
        exact h (k+1) (Nat.succ_lt_succ hk)
      rw [euler_mult hz hp hr] at hL
      omega

/-- A finite sum can use arbitrary indices and include coinciding monomials. -/
theorem multiplicity_iff_moments (s : Finset ι) (w : ι → K) (e : ι → ℕ)
    (hz : z ≠ 0) (hH : (∑ i ∈ s, C (w i) * X ^ e i) ≠ 0) (L : ℕ) :
    L ≤ rootMultiplicity z (∑ i ∈ s, C (w i) * X ^ e i) ↔
      ∀ k < L, (∑ i ∈ s, w i * (e i : K) ^ k * z ^ e i) = 0 := by
  rw [mult_iff_euler hz hH]
  simp only [IsRoot.def, eval_iterate_sum]

end PathPeriods.Moments
