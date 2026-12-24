module

public import PathPeriods.WordLimit
public import PathPeriods.WordSub

@[expose] public section
noncomputable section

namespace PathPeriods.WordAtOne

open Word WordCut Polynomial

/-- The first minus introduces no extra cut, and the marking shift
evaluates to one. -/
theorem sum (b : Bool) (v : W) :
    (∑ j ∈ cuts ((false,b)::v), (A ((false,b)::v) j).eval 1) = (P 0 v).eval 1 := by
  rw [cuts, ← WordLimit.entry_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(WordExpansion.entry_shift v b hj).1, eval_mul, eval_X_pow, one_pow, one_mul]

/-- Specializing the cleared bivariate numerator at q = 1 retains
one factor 1-X for each cut other than the selected one. -/
theorem eval (b : Bool) (v : W) :
    (WordSub.neg 0 ((false,b)::v)).map (Polynomial.evalRingHom (1:ℂ)) =
      C ((P 0 v).eval 1) * (1-X)^((cuts v).card-1) := by
  rw [← sum b v, WordSub.neg, Polynomial.map_sum, map_sum, Finset.sum_mul, cuts]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he (f : ℂ[X]) : evalRingHom (1:ℂ) f = Polynomial.eval 1 f := rfl
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_C, Polynomial.map_sub,
    Polynomial.map_X, he, eval_mul, eval_X_pow, one_pow, mul_one,
    map_one, Finset.prod_const, Finset.card_erase_of_mem hj]

end PathPeriods.WordAtOne
