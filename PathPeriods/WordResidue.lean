module

public import PathPeriods.WordLimit
public import PathPeriods.WordSub

@[expose] public section
noncomputable section

namespace PathPeriods.WordResidue

open Word WordSub WordCut Polynomial

/-- Cancel the same power of X-1 from each complementary product. -/
theorem cleared (s : ℕ) (w : W) (hz : (neg s w).eval 1 = 0) :
    ∑ j ∈ cuts w, (A w j).eval 1 *
      ∏ i ∈ (cuts w).erase j, ((s+i : ℕ) : ℂ) = 0 := by
  let G (i : ℕ) := ∑ k ∈ Finset.range (s+i), (X : ℂ[X]) ^ k
  have he (i : ℕ) : (G i).eval 1 = ((s+i : ℕ) : ℂ) := by
    simp [G, eval_finsetSum]
  have hg (i : ℕ) : G i * (X-1) = X^(s+i) - 1 := geom_sum_mul X (s+i)
  have hc : (X-1 : ℂ[X]) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    simpa using congrArg (eval (0 : ℂ)) h
  have hf : ∑ j ∈ cuts w, A w j * X^(s+j) *
      ∏ i ∈ (cuts w).erase j, G i = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero ((cuts w).card-1) hc)
    rw [zero_mul, ← hz, neg_eval, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_assoc, ← Finset.card_erase_of_mem hj, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    simp only [hg]
  simpa only [eval_finsetSum, eval_mul, eval_prod, eval_X_pow, one_pow, mul_one, he,
    eval_zero] using congrArg (eval (1 : ℂ)) hf

/-- A negative substitution root forces the normalized sum to vanish. -/
theorem necessary {s : ℕ} (hs : 0 < s) (w : W) (hz : (neg s w).eval 1 = 0) :
    WordLimit.L s w = 0 := by
  have hp (i : ℕ) : ((s+i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : ∏ i ∈ cuts w, ((s+i : ℕ) : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  apply mul_right_cancel₀ hn
  rw [zero_mul, ← cleared s w hz, WordLimit.L, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_prod_erase _ (fun i => ((s+i : ℕ) : ℂ)) hj,
    ← mul_assoc, div_mul_cancel₀ _ (hp j)]

end PathPeriods.WordResidue
