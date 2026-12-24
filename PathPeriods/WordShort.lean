module

public import PathPeriods.WordNegative
public import PathPeriods.WordPosShort
public import PathPeriods.WordReflect
public import PathPeriods.WordField
public import PathPeriods.WordCyclo

@[expose] public section
noncomputable section

namespace PathPeriods.WordShort

open Polynomial Word WordSub

/-- The nonnegative offsets need no assumption on the marks. -/
theorem positive (b : Bool) (v : W) (n t d : ℕ) (z : ℂ)
    (hn : v.length+1 < n) (ht : t ≤ v.length+1)
    (hz : IsPrimitiveRoot z d) (he : z^n = z^t)
    (hφ : (v.length+1)*(v.length+2) < d.totient) :
    (WordCut.H ((false,b)::v) n).eval z ≠ 0 := by
  let w := (false,b)::v
  have hd : 0 < d := by
    by_contra! h
    simp [show d = 0 by omega] at hφ
  rw [ne_eq, WordReflect.positive w n t hn z (hz.ne_zero hd.ne') he]
  obtain ⟨f, hf, h⟩ := WordPosShort.reduce w t ht
  rw [h z (hz.ne_zero hd.ne')]
  apply WordCyclo.nonzero hd hz f _ (lt_of_le_of_lt hf hφ)
  intro heq
  have hzero : X * pos t w = 0 := by
    apply Polynomial.funext
    intro x
    rw [eval_mul, eval_X, eval_zero]
    by_cases hx : x = 0
    · simp [hx]
    rw [(h x hx).mpr (by simp [heq]), mul_zero]
  exact mul_ne_zero X_ne_zero (WordNonneg.all_pos b v t) hzero

/-- The negative specialization tests the actual numerator, including all
monomial shifts. The bound is expressed with twice the degree. -/
theorem negative (w : W) (n s d : ℕ) (z : ℂ)
    (hn : w.length < n) (hs : 0 < s) (hd : s+w.length < d)
    (hz : IsPrimitiveRoot z d) (he : z^(n+s) = 1)
    (hφ : w.length*(w.length+1)+2*w.length*s < 2*d.totient) :
    (WordCut.H w n).eval z = 0 ↔ (neg s w).eval 1 = 0 := by
  have hd0 : 0 < d := by omega
  have hz0 := hz.ne_zero hd0.ne'
  rw [WordReflect.negative w n s hn z hz0 he]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  refine ⟨?_,fun h => by rw [h, eval_zero]⟩
  intro h
  by_contra hne
  have hf := WordNegative.nonzero w u hne
  have hnz := WordCyclo.nonzero hd0 hz _ hf (by
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (WordNegative.degree w u) hφ))
  have hq := SingleGaussian.eval_Q_ne_zero hz (show w.length < d by omega)
  have heq := congrArg (Polynomial.eval z) (WordNegative.identity w u)
  rw [eval_mul,h,mul_zero,eval_mul,eval_mul,eval_mul,eval_pow,eval_neg,eval_one,eval_X_pow] at heq
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hz0)) hq) hnz heq.symm

/-- Lemma 5.2 for the actual length n. Use the same rational-function
root predicate as the statement of the substitution theorem. -/
theorem iff_field (b : Bool) (v : W) (n d : ℕ) (t : ℤ) (z : ℂ)
    (hn : v.length+1 < n) (ht : t.natAbs ≤ v.length+1)
    (hd : 3*(v.length+1)^2 < d) (hz : IsPrimitiveRoot z d) (he : z^n = z^t)
    (hφ : if t < 0 then (v.length+1)*(v.length+2)+2*(v.length+1)*t.natAbs < 2*d.totient
          else (v.length+1)*(v.length+2) < d.totient) :
    (WordCut.H ((false,b)::v) n).eval z = 0 ↔
      (WordField.H ((false,b)::v)).eval (WordField.q^t) = 0 := by
  rw [← WordField.root_iff, Root]
  split
  · rename_i h
    have hz0 := hz.ne_zero (by omega)
    have hh : z^(n+t.natAbs) = 1 := by
      rw [pow_add,he,← zpow_natCast,Int.natCast_natAbs,abs_of_neg h,← zpow_add₀ hz0,
        add_neg_cancel,zpow_zero]
    rw [ite_eq_left h] at hφ
    exact negative _ _ _ _ _ hn (Int.natAbs_pos.mpr h.ne)
      (by rw [List.length_cons]; nlinarith) hz hh hφ
  · rename_i h
    have hh : z^n = z^t.toNat := by
      rw [he,← zpow_natCast,Int.toNat_of_nonneg (by omega)]
    rw [ite_eq_right h] at hφ
    exact iff_of_false (positive b v n _ _ _ hn (by omega) hz hh hφ)
      (WordNonneg.all_pos b v _)

end PathPeriods.WordShort
