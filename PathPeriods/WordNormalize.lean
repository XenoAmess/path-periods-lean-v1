module

public import PathPeriods.WordIdentity

@[expose] public section
noncomputable section

namespace PathPeriods.WordNormalize

open Polynomial Word WordCut WordSub

theorem positive (w : W) (t : ℕ) :
    (neg 0 w).eval (X^t) = pos t w := by
  simp only [neg_eval,pos,Nat.zero_add]

theorem scale (s : ℕ) (w : W) (z : ℂ[X]) :
    (neg s w).eval (X^s * z) =
      X^(s * (cuts w).card) * (neg 0 w).eval z := by
  rw [neg_eval,neg_eval,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hp : (∏ i ∈ (cuts w).erase j, (X^(s+i) - X^s*z : ℂ[X])) =
      (X^s) ^ ((cuts w).erase j).card *
        ∏ i ∈ (cuts w).erase j, (X^(0+i)-z) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Nat.zero_add, pow_add,mul_sub]
  have hc : (cuts w).card = ((cuts w).erase j).card + 1 := by
    rw [Finset.card_erase_add_one hj]
  rw [hp,hc, pow_mul, pow_succ, Nat.zero_add, pow_add]
  ring

theorem homogeneous (s : ℕ) (w : W) :
    (neg s w).comp (C (X^s)*X) = C (X^(s*(cuts w).card)) * neg 0 w := by
  apply Polynomial.funext
  intro z
  rw [eval_comp,eval_mul,eval_C,eval_X,scale,eval_mul,eval_C]

theorem at_length (w : W) (a : ℕ) :
    (neg 0 w).eval (X^(a+w.length+1)) =
      X^(∑ i ∈ cuts w, i) * WordCut.H w (a+w.length+1) := by
  rw [positive, WordNonneg.clear w (by omega)]

end PathPeriods.WordNormalize
