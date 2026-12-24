module

public import PathPeriods.WordAbove
public import PathPeriods.WordSub
public import PathPeriods.ExceptionalSeries

@[expose] public section
noncomputable section

namespace PathPeriods.WordFirstPole

open Polynomial hiding factor
open Word WordFull WordSub WordCut Poles SingleGaussian

private def first (b : Bool) (u : List Bool) : W :=
  (false,b)::(true,b)::block false u

private theorem len (b : Bool) (u : List Bool) :
    (first b u).length = u.length+2 := by
  simp only [first, List.length_cons, block_length]

private theorem cuts_minus (u : List Bool) : cuts (block false u) = {0} := by
  induction u with
  | nil => rfl
  | cons e u ih => exact ih

private theorem two_cuts (b : Bool) (u : List Bool) :
    cuts (first b u) = {u.length+1,0} := by
  simp only [first, cuts, cuts_minus, block_length]

private theorem top (u : List Bool) : P 0 (block false u) = B (block false u) 0 := by
  have h := WordExpansion.entry_constant (block false u) false
  simpa only [A, List.length_cons, Nat.sub_self, G_zero_left, one_mul, B, ite_true,
    cuts_minus, Finset.sum_singleton, WordExpansion.nextEntry, Nat.sub_zero, G_zero_right] using h

private def pref (b : Bool) (u : List Bool) := (X : ℂ[X])^b.toNat * P 0 (block false u)

private theorem pref_nonroot (b : Bool) (u : List Bool) {z : ℂ} (hz : z ≠ 0) :
    ¬ IsRoot (pref b u) z := by
  rw [IsRoot.def, pref, top, eval_mul, eval_X_pow]
  apply mul_ne_zero (pow_ne_zero _ hz)
  induction u with
  | nil => simp [block, B]
  | cons e u ih =>
    change eval z (B ((false,e)::block false u) 0) ≠ 0
    rw [B, eval_mul, eval_X_pow]
    exact mul_ne_zero (pow_ne_zero _ hz) ih

private theorem geom (j : ℕ) : G 1 j * factor ℂ 1 = factor ℂ (j+1) := by
  apply mul_right_cancel₀ (Q_ne_zero (K := ℂ) j)
  have h := product 1 j
  rw [show Q ℂ 1 = factor ℂ 1 by simp [Q], Nat.add_comm 1 j, Q_step j] at h
  exact h.trans (mul_comm _ _)

/-- After clearing the factor at one, the two cuts give the exceptional numerator. -/
private theorem numerator (a : ℕ) (b : Bool) (u : List Bool) :
    H (first b u) (a+(first b u).length+1) * factor ℂ 1 =
      pref b u * factor ℂ (Exceptional.S a u.length) * factor ℂ (u.length+1) := by
  let j := u.length+1
  let n := a+(first b u).length+1
  have hn : n = (a+2)+j := by unfold n j; rw [len]; omega
  have hs : Exceptional.S a u.length = n+1 := by unfold Exceptional.S j at *; omega
  have hj : j ≠ 0 := Nat.succ_ne_zero _
  have hnj : j ∉ ({0} : Finset ℕ) := by simp [hj]
  have ha : A (first b u) j = G 1 j * pref b u := by
    simp only [first, A, B, List.length_cons, block_length, j, ite_true,
      Nat.add_sub_cancel_left, one_mul, pref]
  have hb : A (first b u) 0 = -(X^j * pref b u) := by
    simp only [first, A, B, List.length_cons, block_length, Nat.sub_zero, G_zero_right,
      one_mul, Nat.zero_ne_add_one, ite_false, mul_neg, top, pref]
    cases b <;> simp [j, pow_succ]
    ring
  have hc : cuts (first b u) = {j,0} := two_cuts b u
  change H (first b u) n * factor ℂ 1 = pref b u * factor ℂ (Exceptional.S a u.length) * factor ℂ j
  rw [H, hc, Finset.sum_insert hnj, Finset.sum_singleton, Finset.erase_insert hnj,
    Finset.erase_insert_of_ne hj, Finset.erase_singleton, Finset.insert_empty,
    R, R, Finset.prod_singleton, Finset.prod_singleton, Nat.sub_zero,
    show n-j = a+2 by omega, ha, hb, hs]
  calc
    _ = pref b u * (factor ℂ (j+1) * factor ℂ n -
        X^j * factor ℂ (a+2) * factor ℂ 1) := by rw [← geom j]; ring
    _ = _ := by simp only [factor, hn, pow_succ, pow_add]; ring

/-- The marking contributes only a factor without roots on the unit circle. -/
private theorem cross (a : ℕ) (b : Bool) (u : List Bool) :
    H (first b u) (a+(first b u).length+1) * ExceptionalSeries.denom a u.length =
      (pref b u * factor ℂ (Exceptional.S a u.length)) * WordCut.den a (first b u) := by
  let n := a+(first b u).length+1
  have hn : n - (u.length+1) = a+2 := by unfold n; rw [len]; omega
  have hs : Exceptional.S a u.length - 1 = n := by
    unfold n Exceptional.S
    rw [len]
    omega
  have hR : R n (cuts (first b u)) = factor ℂ (a+2) * factor ℂ n := by
    rw [two_cuts, R, Finset.prod_insert (by simp), Finset.prod_singleton, Nat.sub_zero, hn]
  have he : WordCut.den a (first b u) =
      Q ℂ a * (Q ℂ u.length * factor ℂ (u.length+1) * factor ℂ (u.length+2)) *
        (factor ℂ (a+2) * factor ℂ n) := by
    rw [WordCut.den, hR, len, Q_step (u.length+1), Q_step u.length]
  rw [he, ExceptionalSeries.denom, hs]
  calc
    _ = (H (first b u) (a+(first b u).length+1) * factor ℂ 1) *
        (Q ℂ a * Q ℂ u.length * factor ℂ (a+2) * factor ℂ (u.length+2) * factor ℂ n) := by
      ac_rfl
    _ = _ := by rw [numerator]; ac_rfl

private theorem comparison (a d : ℕ) (b : Bool) (u : List Bool) (hd : 0 < d) :
    hit a (first b u) d ↔
      (if d ∣ Exceptional.S a u.length then 1 else 0) <
        Exceptional.W a u.length d + (if d ∣ 1 then 1 else 0) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne'
  have h₁ := WordTest.same_pole (WordExpansion.expand a (first b u))
    (WordSeries.nonzero a _) (WordMoments.den_ne_zero a _) z
  have h₂ := WordTest.same_pole (cross a b u) (H_ne a _) (ExceptionalSeries.denom_ne_zero _ _) z
  have hs : 0 < Exceptional.S a u.length := by unfold Exceptional.S; omega
  have hp : pref b u ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (WordSeries.nonzero _ _)
  rw [rootMultiplicity_mul (mul_ne_zero hp (factor_ne_zero hs)),
    rootMultiplicity_eq_zero (pref_nonroot b u (hz.ne_zero hd.ne')),
    factor_mult hd hz hs, ExceptionalSeries.denom_mult _ _ hd hz] at h₂
  rw [← WordFull.pole_iff hd hz]
  omega

private theorem weight_pos (a d : ℕ) (b : Bool) (u : List Bool)
    (ha : 2*((first b u).length+1) ≤ a) (hd : 0 < d)
    (hs : ∃ j, Word.size (signs a (first b u)) j ∧ d ∣ j) :
    0 < Exceptional.W a u.length d := by
  unfold Exceptional.W
  have hk := Nat.zero_le (u.length/d)
  have hq := Nat.zero_le (a/d)
  by_cases h : d ≤ a
  · have := Nat.div_pos h hd
    omega
  obtain ⟨j,hj,he⟩ := WordAbove.above (first b u) a d (by omega) (by omega) hs
  rw [two_cuts, Finset.mem_insert, Finset.mem_singleton] at hj
  rw [len] at he
  rcases hj with rfl | rfl
  · rw [ite_eq_left (show d ∣ a+2 from dvd_of_eq (by omega))]
    omega
  · rw [ite_eq_left (show d ∣ Exceptional.S a u.length - 1 from
        dvd_of_eq (by unfold Exceptional.S; omega))]
    omega

/-- For the first exceptional family the only supported order that can
disappear under the long-arm bound is half of the shifted total. -/
theorem criterion (w : Word.W) (hw : InFirst w) (a d : ℕ)
    (ha : 2*(w.length+1) ≤ a) (hd : 0 < d)
    (hs : ∃ j, Word.size (signs a w) j ∧ d ∣ j) :
    hit a w d ↔ a+w.length+2 ≠ 2*d := by
  obtain ⟨b,u,rfl⟩ := hw
  have hp := weight_pos a d b u ha hd hs
  have he : a+(first b u).length+2 = Exceptional.S a u.length := by
    rw [len, Exceptional.S]
    omega
  change hit a (first b u) d ↔ a+(first b u).length+2 ≠ 2*d
  rw [comparison a d b u hd, he]
  by_cases h : d = 1
  · subst d
    simp only [one_dvd, ite_true, Exceptional.S]
    omega
  have h₁ : 1 < d := by omega
  have ha' : 2*(u.length+2+1) ≤ a := by rw [← len b u]; exact ha
  rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt (by decide) h₁), ne_eq,
    ← Exceptional.long_arm h₁ ha']
  split <;> omega

end PathPeriods.WordFirstPole
