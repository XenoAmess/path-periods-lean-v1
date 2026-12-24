module

public import PathPeriods.WordSub

@[expose] public section
noncomputable section

namespace PathPeriods.WordFirst

open Polynomial hiding factor
open Word WordCut WordSub SingleGaussian

private theorem cuts_minus (u : List Bool) : cuts (block false u) = {0} := by
  induction u with
  | nil => rfl
  | cons e u ih => exact ih

private theorem top (u : List Bool) : P 0 (block false u) = B (block false u) 0 := by
  have h := WordExpansion.entry_constant (block false u) false
  simpa only [A, List.length_cons, Nat.sub_self, G_zero_left, one_mul, B, ite_true,
    cuts_minus, Finset.sum_singleton, WordExpansion.nextEntry, Nat.sub_zero, G_zero_right] using h

private theorem geom (j : ℕ) :
    G 1 j * (X - 1) = X^(j+1) - 1 := by
  induction j with
  | zero => simp [G_zero_right]
  | succ j ih =>
    rw [show (1 : ℕ) = 0+1 by rfl, pascal, G_zero_left, pow_one]
    rw [show 0 + 1 = (1 : ℕ) by rfl, pow_succ _ (j+1)]
    linear_combination X * ih

/-- The two cuts leave a linear polynomial in the substitution variable. -/
private def form (j l : ℕ) : Polynomial ℂ[X] :=
  C (G 1 j * X^j) * (C X-X) - C (X^l) * (C (X^(j+1))-X)

private theorem two_terms (b c : Bool) (u : List Bool) :
    neg 1 ((false,b)::(true,c)::block false u) =
      C (X^b.toNat * P 0 (block false u) * X) *
      form (u.length+1) ((u.length+1)*b.toNat + (u.length+1)*(!c).toNat) := by
  let v := block false u
  let j := u.length+1
  let w := (false,b)::(true,c)::v
  have hc : cuts w = {j,0} := by
    simp only [w, v, cuts, cuts_minus, block_length, j]
  have hj : j ≠ 0 := Nat.succ_ne_zero _
  have hn : j ∉ ({0} : Finset ℕ) := by simp [hj]
  have ha : A w j = G 1 j * (X^b.toNat * P 0 v) := by
    simp only [A, w, B, v, List.length_cons, block_length, j, ite_true,
      Nat.add_sub_cancel_left, one_mul]
  have hb : A w 0 = -(X^((j+1)*b.toNat) * (X^(j*(!c).toNat) * P 0 v)) := by
    simp only [A, w, B, v, List.length_cons, block_length, j, Nat.sub_zero,
      G_zero_right, one_mul, Nat.zero_ne_add_one, ite_false, mul_neg, top]
  change neg 1 w = C (X^b.toNat * P 0 v * X) * form j (j*b.toNat + j*(!c).toNat)
  rw [neg, hc, Finset.sum_insert hn, Finset.sum_singleton, Finset.erase_insert hn,
    Finset.erase_insert_of_ne hj, Finset.erase_singleton, Finset.insert_empty,
    Finset.prod_singleton, Finset.prod_singleton, ha, hb]
  simp only [form, Nat.add_zero, pow_one, Nat.add_comm 1 j, Nat.add_mul, one_mul, pow_add,
    map_mul, map_neg]
  ring

private theorem form_eval (j l : ℕ) :
    (form j l).eval 1 = (X^j - X^l) * (X^(j+1) - 1) := by
  simp only [form, eval_sub, eval_mul, eval_C, eval_X]
  rw [← geom]
  ring

private theorem form_derivative (j l : ℕ) (hj : 0 < j) :
    (derivative (form j l)).eval 1 ≠ 0 := by
  intro h
  simp only [form, derivative_sub, derivative_C_mul, derivative_C, derivative_X,
    eval_sub, eval_C, eval_mul, eval_zero, eval_one] at h
  have he := congrArg (eval (1 : ℂ)) h
  simp only [eval_sub, eval_mul, at_one, Nat.add_comm 1 j, Nat.choose_succ_self_right,
    eval_X_pow, one_pow, eval_zero, eval_one, Nat.cast_add, Nat.cast_one] at he
  exact Nat.cast_ne_zero.mpr hj.ne' (show (j : ℂ) = 0 by linear_combination -he)

private theorem pref (b : Bool) (u : List Bool) :
    X^b.toNat * P 0 (block false u) * X ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) (WordSeries.nonzero _ _)) X_ne_zero

/-- The first two strictness indicators alone determine the root at one. -/
theorem classify (b c : Bool) (u : List Bool) :
    (neg 1 ((false,b)::(true,c)::block false u)).eval 1 = 0 ↔ b=c := by
  rw [two_terms, eval_mul, eval_C, form_eval]
  have hx : (X : ℂ[X])^(u.length+1+1) - 1 ≠ 0 := by
    intro h
    apply Poles.factor_ne_zero (K := ℂ) (Nat.succ_pos (u.length+1))
    exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  rw [mul_eq_zero, or_iff_right (pref b u), mul_eq_zero, or_iff_left hx, sub_eq_zero]
  constructor
  · intro h
    have hh := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_X_pow] at hh
    cases b <;> cases c <;> simp at hh ⊢
  · rintro rfl
    cases b <;> simp

/-- The linear coefficient is nonzero even for unequal indicators. -/
theorem simple (b c : Bool) (u : List Bool) :
    (derivative (neg 1 ((false,b)::(true,c)::block false u))).eval 1 ≠ 0 := by
  rw [two_terms, derivative_C_mul, eval_mul, eval_C]
  exact mul_ne_zero (pref b u) (form_derivative _ _ (Nat.succ_pos _))

end PathPeriods.WordFirst
