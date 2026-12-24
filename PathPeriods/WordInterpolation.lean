module

public import PathPeriods.WordFree
public import PathPeriods.WordBalance

@[expose] public section
noncomputable section

namespace PathPeriods.WordInterpolation

open Word WordCut WordSub WordSecond Poles SingleGaussian
open Polynomial hiding factor

theorem monomial (m : ℕ) :
    (∏ i ∈ Finset.range m, (X : ℂ[X])^(i+1)) = X^tri m := by
  induction m with
  | zero => simp [tri]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ← pow_add]
    congr 1
    unfold tri
    rw [show (m+1)*(m+1+1)=m*(m+1)+2*(m+1) by ring]
    omega

theorem slots_eval {m n : ℕ} (h : m ≤ n) :
    (slots m).eval (X^(n+1)) = X^tri m * R n (Finset.range m) := by
  rw [slots, eval_prod, ← monomial, R, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [eval_sub, eval_C, eval_X, factor, mul_sub, mul_one, ← pow_add,
    show i+1+(n-i) = n+1 by omega]

theorem neg_spec (w : W) (n : ℕ) (h : w.length ≤ n) :
    (neg 1 w).eval (X^(n+1)) =
      (∏ i ∈ cuts w, (X : ℂ[X])^(i+1)) * H w n := by
  rw [neg_eval, H, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hr : (∏ i ∈ (cuts w).erase j, (X^(1+i) - X^(n+1) : ℂ[X])) =
      (∏ i ∈ (cuts w).erase j, (X : ℂ[X])^(i+1)) * R n ((cuts w).erase j) := by
    rw [R, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := WordCut.le (Finset.mem_erase.mp hi).2
    rw [factor, mul_sub, mul_one, ← pow_add, Nat.add_comm 1 i,
      show i+1+(n-i) = n+1 by omega]
  rw [hr, Nat.add_comm 1 j, ← Finset.mul_prod_erase (cuts w) (fun i => (X : ℂ[X])^(i+1)) hj]
  ac_rfl

theorem interval (a m : ℕ) :
    R (a+m+1) (Finset.range m) * Q ℂ (a+1) = Q ℂ (a+m+1) := by
  unfold R
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ']
    simp only [show ∀ i, a+(m+1)+1-(i+1)=a+m+1-i from fun i => by omega]
    rw [Nat.sub_zero, mul_right_comm, ih, ← Nat.add_assoc, Q_step (a+m+1)]

theorem slot_product (a m : ℕ) :
    R (a+m+1) (Finset.range m) = G (a+1) m * Q ℂ m := by
  apply mul_right_cancel₀ (Q_ne_zero (K := ℂ) (a+1))
  rw [interval, mul_right_comm (G _ _), product, show a+1+m=a+m+1 by omega]

theorem reduce (a : ℕ) (w : W) (hc : cuts w = Finset.range w.length) :
    factor ℂ (a+1) * H w (a+w.length+1) = P a w * Q ℂ w.length := by
  have h := WordExpansion.expand a w
  rw [WordCut.den, hc] at h
  have hr := interval a w.length
  have hn : R (a+w.length+1) (Finset.range w.length) ≠ 0 :=
    left_ne_zero_of_mul (hr.symm ▸ Q_ne_zero (K := ℂ) (a+w.length+1) :
      R (a+w.length+1) (Finset.range w.length) * Q ℂ (a+1) ≠ 0)
  apply mul_right_cancel₀ hn
  apply mul_right_cancel₀ (Q_ne_zero (K := ℂ) a)
  rw [← hr, Q_step a] at h
  calc
    _ = H w (a+w.length+1) * (R (a+w.length+1) (Finset.range w.length) *
        (Q ℂ a * factor ℂ (a+1))) := by ac_rfl
    _ = _ := by rw [← h]; ac_rfl

/-- Identify the polynomial in the extra variable by all chain lengths. -/
theorem interpolate (w : W) (h B : ℕ)
    (hc : cuts w = Finset.range w.length)
    (hp : ∀ a, P a w = X^B * (G (a+1) w.length - X^((a+1)*h))) :
    relation (neg 1 w) w.length h B := by
  let f : ℕ → ℂ[X] := fun a => X^(a+w.length+1+1)
  have hfi : Function.Injective f := by
    intro a b e
    have hdeg := congrArg natDegree e
    simp only [f,natDegree_X_pow] at hdeg
    omega
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hfi).mono
  rintro _ ⟨a,rfl⟩
  simp only [Set.mem_ofPred_eq,f,balance,eval_mul,eval_sub,eval_C,eval_pow,eval_X]
  rw [slots_eval (show w.length ≤ a+w.length+1 by omega), slot_product,
    neg_spec w _ (by omega),hc,monomial]
  have he : (X^(a+w.length+1+1) : ℂ[X]) = X^(w.length+1) * X^(a+1) := by
    rw [← pow_add, show w.length+1+(a+1) = a+w.length+1+1 by omega]
  have hpow : ((X : ℂ[X])^(a+w.length+1+1))^h =
      X^((w.length+1)*h) * X^((a+1)*h) := by
    rw [he, mul_pow, pow_mul, pow_mul]
  rw [hpow, he, show (X^(w.length+1) : ℂ[X]) - X^(w.length+1)*X^(a+1) =
    X^(w.length+1) * factor ℂ (a+1) by rw [factor,mul_sub,mul_one]]
  calc
    _ = X^((w.length+1)*h) * X^(w.length+1) * X^tri w.length *
        (factor ℂ (a+1) * H w (a+w.length+1)) := by ring
    _ = _ := by rw [reduce a w hc,hp]; ring

theorem full (b : Bool) (u : List Bool) :
    relation (neg 1 ((false,b)::block true u)) (u.length+1)
      ((!b).toNat + mass u) (weight u) := by
  have he : ((false,b)::block true u).length = u.length+1 := by
    simp only [List.length_cons,block_length]
  rw [← he]
  exact interpolate _ _ _ (by rw [he,WordFree.cuts_eq]) (fun a => by rw [he,WordFree.numerator])

theorem classify (b : Bool) (u : List Bool) :
    (neg 1 ((false,b)::block true u)).eval 1 = 0 ↔ 2*((!b).toNat + mass u) = u.length+1 :=
  WordBalance.classify (Nat.succ_pos _) (full b u)

theorem simple (b : Bool) (u : List Bool)
    (hz : (neg 1 ((false,b)::block true u)).eval 1 = 0) :
    (derivative (neg 1 ((false,b)::block true u))).eval 1 ≠ 0 :=
  WordBalance.simple (Nat.succ_pos _) (full b u) hz

end PathPeriods.WordInterpolation
