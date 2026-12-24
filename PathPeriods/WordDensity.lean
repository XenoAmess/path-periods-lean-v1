module

public import PathPeriods.WordCoefficient
public import PathPeriods.WordLimit
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section

namespace PathPeriods.WordDensity

open Polynomial hiding factor
open Word WordCut WordExpansion WordTransfer Poles

/-- The factor left in Q_m after stripping (1-q)^m. -/
def regular (m : ℕ) : ℂ[X] :=
  ∏ j ∈ Finset.range m, ∑ i ∈ Finset.range (j+1), X^i

theorem cancel (m : ℕ) :
    regular m * (1-X)^m = Q ℂ m := by
  have hh : (1-X : ℂ[X])^m = ∏ _i ∈ Finset.range m, (1-X : ℂ[X]) := by simp
  rw [hh,regular,← Finset.prod_mul_distrib,Q]
  exact Finset.prod_congr rfl fun j _ => geom_sum_mul_neg X (j+1)

theorem regular_one (m : ℕ) : (regular m).eval 1 = (m.factorial : ℂ) := by
  induction m with
  | zero => simp [regular]
  | succ m ih =>
    rw [regular,Finset.prod_range_succ,eval_mul]
    rw [regular] at ih
    rw [ih,Nat.factorial_succ]
    simp [eval_finsetSum,mul_comm]

/-- At one use the real coefficients of the integer lift. -/
def value (w : W) (x : ℝ) :=
  ∑ j ∈ cuts w, ((A w j).eval 1).re * x^(w.length-j)

def prim (w : W) (x : ℝ) :=
  ∑ j ∈ cuts w, ((nextEntry w j).eval 1).re * x^(w.length+1-j)

def normalized (w : W) (x : ℝ) := value w x / (w.length.factorial : ℝ)

theorem real_coeff (w : W) (j : ℕ) :
    (A w j).eval 1 = (((A w j).eval 1).re : ℂ) := by
  have h (p : ℤ[X]) : (p.map (Int.castRingHom ℂ)).eval 1 = ((p.eval 1 : ℤ) : ℂ) := by
    simp
  rw [A,← ThreeNumerator.map_GZ,← WordMoments.map_BZ,← Polynomial.map_mul,h]
  simp

/-- Exact specialization of the normalized polynomial, with a nonzero denominator. -/
theorem specialize (w : W) (x : ℝ) :
    (regular w.length).eval 1 ≠ 0 ∧
    ((cleared w).map (evalRingHom (1 : ℂ))).eval (x : ℂ) / (regular w.length).eval 1 =
      (normalized w x : ℂ) := by
  rw [regular_one]
  refine ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne',?_⟩
  rw [normalized,Complex.ofReal_div,Complex.ofReal_natCast,cleared,
      Polynomial.map_sum,eval_finsetSum,value,Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_X,eval_mul,eval_C,eval_X_pow,Complex.ofReal_mul,Complex.ofReal_pow]
  exact congrArg (fun y : ℂ => y * (x : ℂ)^(w.length-j)) (real_coeff w j)

theorem minus (b : Bool) (w : W) (x : ℝ) :
    value ((false,b)::w) x = prim w x := by
  rw [value,cuts,prim]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(entry_shift w b hj).1,eval_mul,eval_X_pow,one_pow,one_mul,List.length_cons]

theorem plus (b : Bool) (w : W) (x : ℝ) :
    value ((true,b)::w) x = prim w 1 - prim w x := by
  have hn : w.length+1 ∉ cuts w := by intro h; have := WordCut.le h; omega
  rw [value,cuts,Finset.sum_insert hn,entry_constant,List.length_cons,
    Nat.sub_self,pow_zero,mul_one,eval_finsetSum,Complex.re_sum,prim,prim,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [(entry_shift w b hj).2, eval_neg,eval_mul, eval_X_pow,one_pow,one_mul,
      Complex.neg_re,neg_mul]

theorem zero (w : W) : prim w 0 = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  have h := WordCut.le hj
  rw [zero_pow (by omega),mul_zero]

/-- The derivative relation avoids any interchange of limits and integrals. -/
theorem derivative (w : W) (x : ℝ) :
    HasDerivAt (prim w) ((w.length+1 : ℝ) * value w x) x := by
  rw [value,Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro j hj
  have hh := WordCut.le hj
  have he := congrArg Complex.re (WordLimit.entry_one w hj)
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,
    sub_zero] at he
  rw [Nat.cast_succ] at he
  have hd := (hasDerivAt_pow (w.length+1-j) x).const_mul ((nextEntry w j).eval 1).re
  rw [← mul_assoc,he,show w.length+1-j-1 = w.length-j by omega,mul_comm _ (w.length+1 : ℝ),
      mul_assoc] at hd
  exact hd

theorem increasing (w : W) (h : ∀ x : ℝ, 0 < x → x < 1 → 0 < value w x) :
    StrictMonoOn (prim w) (Set.Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (continuous_iff_continuousAt.mpr fun x => (derivative w x).continuousAt).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [(derivative w x).deriv]
    exact mul_pos (by positivity) (h x hx.1 hx.2)

private theorem interior (w : W) : ∀ x : ℝ, 0 < x → x < 1 → 0 < value w x := by
  induction w with
  | nil => simp [value,cuts,A,B,SingleGaussian.G_zero_left]
  | cons e v ih =>
    obtain ⟨s,b⟩ := e
    intro x hx hx'
    have hm := increasing v ih
    have hu : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.le,hx'.le⟩
    cases s with
    | false =>
      rw [minus,← zero v]
      exact hm (Set.left_mem_Icc.mpr zero_le_one) hu hx
    | true =>
      rw [plus,sub_pos]
      exact hm hu (Set.right_mem_Icc.mpr zero_le_one) hx'

theorem positive (w : W) {x : ℝ} (h : 0 < x) (h' : x < 1) : 0 < normalized w x :=
  div_pos (interior w x h h') (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem endpoint (b : Bool) (w : W) : 0 < normalized ((false,b)::w) 1 := by
  apply div_pos _ (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [minus,← zero w]
  exact increasing w (interior w) (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one

end PathPeriods.WordDensity
