module

public import PathPeriods.Poles
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PathPeriods.SingleGaussian

open Polynomial hiding factor
open Poles
open scoped ComplexConjugate

noncomputable section

/-!
Gaussian polynomials on a rectangle. Both parameters are side lengths,
so G a m has top index a+m. The recursion defines the polynomial even
at roots where factor quotients cannot be evaluated directly.
-/

def G : ℕ → ℕ → ℂ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, m+1 => G a (m+1) + X^(a+1) * G (a+1) m

theorem G_zero_left (m : ℕ) : G 0 m = 1 := by rw [G]

theorem G_zero_right (a : ℕ) : G a 0 = 1 := by cases a <;> rw [G]

theorem pascal (a m : ℕ) :
    G (a+1) (m+1) = G a (m+1) + X^(a+1) * G (a+1) m := by
  rw [G]

theorem Q_step (r : ℕ) : Q ℂ (r+1) = Q ℂ r * factor ℂ (r+1) :=
  Finset.prod_range_succ _ _

theorem product (a m : ℕ) :
    G a m * Q ℂ a * Q ℂ m = Q ℂ (a+m) := by
  induction a generalizing m with
  | zero => simp [G_zero_left, Q]
  | succ a ih =>
    induction m with
    | zero => simp [G_zero_right, Q]
    | succ m ih' =>
      have hl : G a (m+1) * Q ℂ (a+1) * Q ℂ (m+1) =
          Q ℂ (a+1+m) * factor ℂ (a+1) := by
        rw [show a+1+m = a+(m+1) by omega, ← ih (m+1), Q_step a]
        ac_rfl
      have hr : X^(a+1) * G (a+1) m * Q ℂ (a+1) * Q ℂ (m+1) =
          Q ℂ (a+1+m) * (X^(a+1) * factor ℂ (m+1)) := by
        rw [← ih', Q_step m]
        ac_rfl
      rw [pascal, add_mul, add_mul, hl, hr, ← mul_add,
        show a+1+(m+1) = a+1+m+1 by omega, Q_step (a+1+m)]
      congr 1
      simp only [factor, show a+1+m+1 = a+1+(m+1) by omega, pow_add]
      ring

theorem G_ne_zero (a m : ℕ) : G a m ≠ 0 := by
  intro h
  have hp := product a m
  rw [h, zero_mul, zero_mul] at hp
  exact Q_ne_zero _ hp.symm

theorem symmetry (a m : ℕ) : G a m = G m a := by
  apply mul_right_cancel₀ (Q_ne_zero (K := ℂ) m)
  apply mul_right_cancel₀ (Q_ne_zero (K := ℂ) a)
  rw [mul_right_comm, product, product, Nat.add_comm a m]

theorem map_conj (a m : ℕ) : (G a m).map (starRingEnd ℂ) = G a m := by
  induction a generalizing m with
  | zero => simp [G_zero_left]
  | succ a ih =>
    induction m with
    | zero => simp [G_zero_right]
    | succ m ih' =>
      rw [pascal, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, ih, ih']

theorem real_coeff (a m i : ℕ) : conj ((G a m).coeff i) = (G a m).coeff i := by
  rw [← coeff_map, map_conj]

theorem real_eval (a m : ℕ) (z : ℂ) :
    (G a m).eval (conj z) = conj ((G a m).eval z) := by
  rw [← eval₂_at_apply, ← eval_map, map_conj]

theorem degree_factor (n : ℕ) : (factor ℂ n).natDegree = n := by
  rw [factor, ← neg_sub (X^n : ℂ[X]) 1, natDegree_neg]
  simpa only [C_1] using natDegree_X_pow_sub_C (n := n) (1 : ℂ)

theorem degree_Q_step (n : ℕ) :
    (Q ℂ (n+1)).natDegree = (Q ℂ n).natDegree + (n+1) := by
  rw [Q_step, natDegree_mul (Q_ne_zero _) (factor_ne_zero (Nat.succ_pos n)), degree_factor]

theorem degree_Q_add (a m : ℕ) :
    (Q ℂ (a+m)).natDegree = (Q ℂ a).natDegree + (Q ℂ m).natDegree + a*m := by
  induction m with
  | zero => simp [Q]
  | succ m ih =>
    rw [← Nat.add_assoc, degree_Q_step, ih, degree_Q_step, Nat.mul_succ]
    omega

theorem natDegree_G (a m : ℕ) : (G a m).natDegree = a*m := by
  have h := congrArg natDegree (product a m)
  rw [natDegree_mul (mul_ne_zero (G_ne_zero a m) (Q_ne_zero a)) (Q_ne_zero m),
    natDegree_mul (G_ne_zero a m) (Q_ne_zero a), degree_Q_add] at h
  omega

theorem reverse_factor (n : ℕ) : (factor ℂ n).reverse = -(factor ℂ n) := by
  rw [reverse, degree_factor, factor, reflect_sub, reflect_one, reflect_monomial,
    revAt_le (Nat.le_refl n), Nat.sub_self, pow_zero, neg_sub]

theorem reverse_Q (n : ℕ) : (Q ℂ n).reverse = (-1)^n * Q ℂ n := by
  induction n with
  | zero => simp [Q, reverse]
  | succ n ih =>
    rw [Q_step, reverse_mul_of_domain, ih, reverse_factor, pow_succ]
    ring

theorem reverse_G (a m : ℕ) : (G a m).reverse = G a m := by
  have h := congrArg reverse (product a m)
  rw [reverse_mul_of_domain, reverse_mul_of_domain, reverse_Q, reverse_Q,
    reverse_Q, ← product, pow_add] at h
  have h1 : (-1 : ℂ[X])^a * Q ℂ a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Q_ne_zero a)
  have h2 : (-1 : ℂ[X])^m * Q ℂ m ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Q_ne_zero m)
  apply mul_right_cancel₀ h1
  apply mul_right_cancel₀ h2
  rw [h]
  ac_rfl

theorem reciprocal (a m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (G a m).eval z = z ^ (a*m) * (G a m).eval z⁻¹ := by
  let _ := invertibleOfNonzero hz
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) z (G a m)
  rw [invOf_eq_inv, eval₂_id, eval₂_id, reverse_G, natDegree_G, mul_comm] at h
  exact h.symm

theorem at_zero (a m : ℕ) : (G a m).eval 0 = 1 := by
  induction a generalizing m with
  | zero => simp [G_zero_left]
  | succ a ih =>
    cases m with
    | zero => simp [G_zero_right]
    | succ m => simp [pascal, ih]

theorem at_one (a m : ℕ) : (G a m).eval 1 = ((a+m).choose m : ℂ) := by
  induction a generalizing m with
  | zero => simp [G_zero_left]
  | succ a ih =>
    induction m with
    | zero => simp [G_zero_right]
    | succ m ih' =>
      rw [pascal, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul,
        ih, ih', ← Nat.add_assoc (a+1) m 1, Nat.choose_succ_succ' (a+1+m) m, Nat.cast_add,
        show a+(m+1) = a+1+m by omega, add_comm]

theorem at_one_ne_one {a m : ℕ} (ha : 0 < a) (hm : 0 < m) :
    (G a m).eval 1 ≠ 1 := by
  rw [at_one, ← Nat.cast_one (R := ℂ), Ne, Nat.cast_inj]
  cases a with
  | zero => omega
  | succ a =>
    cases m with
    | zero => omega
    | succ m =>
      rw [← Nat.add_assoc, Nat.choose_succ_succ']
      have h₁ : 0 < (a+1+m).choose m := Nat.choose_pos (by omega)
      have h₂ : 0 < (a+1+m).choose (m+1) := Nat.choose_pos (by omega)
      omega

/-- Keep the factors of the shorter block when the other block
may have factors vanishing at the evaluation point. -/
theorem block_product (a m : ℕ) :
    G a m * Q ℂ m = ∏ j ∈ Finset.range m, factor ℂ (a+j+1) := by
  apply mul_left_cancel₀ (Q_ne_zero (K := ℂ) a)
  rw [← mul_assoc, mul_comm (Q ℂ a), product]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Q_step, ih, Finset.prod_range_succ, mul_assoc]

variable {a m d : ℕ} {ζ : ℂ}

theorem eval_Q_ne_zero (hz : IsPrimitiveRoot ζ d) (hm : m < d) :
    (Q ℂ m).eval ζ ≠ 0 := by
  intro he
  have hp := (rootMultiplicity_pos (Q_ne_zero m)).mpr (IsRoot.def.mpr he)
  rw [Q_mult (by omega) hz, Nat.div_eq_of_lt hm] at hp
  omega

theorem eval_block (a m : ℕ) (z : ℂ) :
    (G a m).eval z * (Q ℂ m).eval z =
      ∏ j ∈ Finset.range m, (1 - z^(a+j+1)) := by
  rw [← eval_mul, block_product, eval_prod]
  simp only [factor, eval_sub, eval_one, eval_pow, eval_X]

theorem eval_shift (hz : IsPrimitiveRoot ζ d) (hm : m < d) (a : ℕ) :
    (G (a+d) m).eval ζ = (G a m).eval ζ := by
  apply mul_right_cancel₀ (eval_Q_ne_zero hz hm)
  rw [eval_block, eval_block]
  apply Finset.prod_congr rfl
  intro j _
  rw [show a+d+j+1 = a+j+1+d by omega, pow_add, hz.pow_eq_one, mul_one]

theorem eval_carry (hz : IsPrimitiveRoot ζ d) (ha : a < d)
    (hm : m < d) (hlo : d ≤ a+m) : (G a m).eval ζ = 0 := by
  have hpos : 0 < d := by omega
  have hmult := Q_mult hpos hz (a+m)
  rw [← product, rootMultiplicity_mul (mul_ne_zero
      (mul_ne_zero (G_ne_zero a m) (Q_ne_zero a)) (Q_ne_zero m)),
      rootMultiplicity_mul (mul_ne_zero (G_ne_zero a m) (Q_ne_zero a)),
      Q_mult hpos hz, Q_mult hpos hz, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hm] at hmult
  have h := Nat.div_pos hlo hpos
  exact IsRoot.def.mp ((rootMultiplicity_pos (G_ne_zero a m)).mp (by omega))

/-- The q-Lucas evaluation for one complete block and a remainder.
The zero case records a carry between the two smaller residues. -/
theorem lucas (hz : IsPrimitiveRoot ζ d) (hlo : d ≤ a+m) (hhi : a+m < 2*d) :
    (G a m).eval ζ = if m%d ≤ a+m-d then (G (a+m-d-m%d) (m%d)).eval ζ else 0 := by
  by_cases hm : m < d
  · rw [Nat.mod_eq_of_lt hm]
    by_cases ha : a < d
    · rw [ite_eq_right (by omega)]
      exact eval_carry hz ha hm hlo
    · rw [ite_eq_left (by omega), show a+m-d-m = a-d by omega]
      have he := eval_shift hz hm (a-d)
      rwa [Nat.sub_add_cancel (by omega)] at he
  · rw [Nat.mod_eq_sub_mod (show m ≥ d by omega),
        Nat.mod_eq_of_lt (show m-d < d by omega),
        ite_eq_left (by omega), show a+m-d-(m-d) = a by omega,
        symmetry a m, symmetry a (m-d)]
    have he := eval_shift hz (show a < d by omega) (m-d)
    rwa [Nat.sub_add_cancel (by omega)] at he

end

end PathPeriods.SingleGaussian
