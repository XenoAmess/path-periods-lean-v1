module

public import PathPeriods.WordNormalize

@[expose] public section
noncomputable section

namespace PathPeriods.WordReflect

open Polynomial Word WordSub

private theorem specialize (s : ℕ) (w : W) (x y : ℂ[X]) (z : ℂ)
    (h : x.eval z = y.eval z) :
    ((neg s w).eval x).eval z = ((neg s w).eval y).eval z := by
  simp only [neg_eval, eval_finsetSum, eval_mul, eval_prod, eval_sub, h]

/-- At a nonzero point we may replace the length exponent by any
nonnegative exponent giving the same power. -/
theorem positive (w : W) (n t : ℕ) (hn : w.length < n) (z : ℂ) (hz : z ≠ 0)
    (he : z^n = z^t) :
    (WordCut.H w n).eval z = 0 ↔ (pos t w).eval z = 0 := by
  have h : (X^n : ℂ[X]).eval z = (X^t : ℂ[X]).eval z := by
    simpa only [eval_X_pow] using he
  rw [← WordNormalize.positive, ← specialize 0 w _ _ z h, WordNormalize.positive,
    WordNonneg.clear w hn.le, eval_mul, eval_X_pow, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hz)]

/-- If the length exponent represents a negative offset, the monomial
clearing the negative powers does not change vanishing at the point. -/
theorem negative (w : W) (n s : ℕ) (hn : w.length < n) (z : ℂ) (hz : z ≠ 0)
    (he : z^(n+s) = 1) :
    (WordCut.H w n).eval z = 0 ↔ ((neg s w).eval 1).eval z = 0 := by
  have h : (1 : ℂ[X]).eval z = (X^s * X^n : ℂ[X]).eval z := by
    rw [eval_one, eval_mul, eval_X_pow, eval_X_pow, ← pow_add, Nat.add_comm, he]
  rw [specialize s w _ _ z h, WordNormalize.scale, WordNormalize.positive,
    eval_mul, eval_X_pow, mul_eq_zero, or_iff_right (pow_ne_zero _ hz)]
  exact positive w n n hn z hz rfl

end PathPeriods.WordReflect
