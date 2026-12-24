module

public import PathPeriods.WordConditional
public import PathPeriods.WordNonneg
public import PathPeriods.WordExpansion

@[expose] public section
noncomputable section

namespace PathPeriods.WordTransfer

open Polynomial hiding factor
open Word WordCut WordExpansion Poles SingleGaussian WordConditional

/-- The suffix polynomial after multiplication by Q_m. -/
def cleared (w : W) : Polynomial ℂ[X] :=
  ∑ j ∈ cuts w, C (A w j) * X^(w.length-j)

/-- Clearing the tail above an inclusive lower bound uses Q_(m+1). -/
def raised (w : W) : Polynomial ℂ[X] :=
  ∑ j ∈ cuts w, C (nextEntry w j) * X^(w.length+1-j)

theorem at_one (w : W) : (raised w).eval 1 = P 0 w := by
  have h := (entry_constant w false).symm
  simp only [A, List.length_cons, Nat.sub_self, G_zero_left, B, ite_true, one_mul] at h
  simp only [raised, eval_finsetSum, eval_mul, eval_C, eval_X_pow, one_pow, mul_one]
  exact h

theorem minus (b : Bool) (w : W) (u : ℂ[X]) :
    (cleared ((false,b)::w)).eval u = (raised w).eval (X^b.toNat * u) := by
  rw [cleared,cuts,raised,eval_finsetSum,eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [eval_mul,eval_C,eval_X_pow,eval_mul,eval_C,eval_X_pow,
    List.length_cons,(entry_shift w b hj).1,mul_pow,← pow_mul,Nat.mul_comm b.toNat]
  ring

theorem plus (b : Bool) (w : W) (u : ℂ[X]) :
    (cleared ((true,b)::w)).eval u + (raised w).eval (X^(!b).toNat * u) = P 0 w := by
  have hn : w.length+1 ∉ cuts w := by intro h; have := WordCut.le h; omega
  rw [cleared,cuts,Finset.sum_insert hn,eval_add,eval_mul,eval_C,eval_X_pow,
    List.length_cons,Nat.sub_self,pow_zero,mul_one,entry_constant,
    raised,eval_finsetSum,eval_finsetSum,add_assoc,← Finset.sum_add_distrib]
  have h := (entry_constant w false).symm
  simp only [A, List.length_cons, Nat.sub_self, G_zero_left, B, ite_true, one_mul] at h
  rw [h,add_eq_left]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [eval_mul,eval_C,eval_X_pow,eval_mul,eval_C,eval_X_pow,
    (entry_shift w b hj).2,mul_pow,← pow_mul,Nat.mul_comm (!b).toNat]
  ring

theorem drop (w : W) (t : ℕ) :
    (raised w).eval (X^(t+1)) + (cleared w).eval (X^t) * X^t * factor ℂ (w.length+1) =
      (raised w).eval (X^t) := by
  simp only [raised,cleared,eval_finsetSum,eval_mul,eval_C,eval_X_pow,
    Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := WordCut.le hj
  let e := w.length+1-j
  have he : w.length-j+1 = e := by unfold e; omega
  have hpow : (X^t : ℂ[X])^(w.length-j)*X^t = (X^t)^e := by rw [← pow_succ,he]
  rw [mul_assoc (A w j),hpow,pow_succ,mul_pow]
  calc
    _ = (X^t)^e * (nextEntry w j * X^e + A w j * factor ℂ (w.length+1)) := by
      unfold e
      ring
    _ = _ := by
      rw [← entry_eq w hj]
      unfold e factor
      ring

private theorem boxes (w : W)
    (ih : ∀ t : ℕ, tail w t * (Q ℂ w.length : PowerSeries ℂ) =
      (((cleared w).eval (X^t) : ℂ[X]) : PowerSeries ℂ)) (t : ℕ) :
    bound w t * (Q ℂ (w.length+1) : PowerSeries ℂ) =
      (((raised w).eval (X^t) : ℂ[X]) : PowerSeries ℂ) := by
  induction t with
  | zero =>
    rw [start,pow_zero,at_one]
    simpa only [zero_add] using WordSeries.series 0 w
  | succ t ih' =>
    have h := congrArg (fun s : PowerSeries ℂ => s * (Q ℂ (w.length+1) : PowerSeries ℂ)) (step w t)
    rw [add_mul,ih'] at h
    have eq : tail w t * PowerSeries.X^t * (Q ℂ (w.length+1) : PowerSeries ℂ) =
        (( (cleared w).eval (X^t) * X^t * factor ℂ (w.length+1) : ℂ[X]) : PowerSeries ℂ) := by
      rw [Q_step,Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_mul,← ih,
        Polynomial.coe_pow,Polynomial.coe_X]
      rw [← mul_assoc, mul_right_comm (tail w t)]
    rw [eq,← drop,Polynomial.coe_add] at h
    exact add_right_cancel h

/-- At every specified initial label t this is the conditional counting series,
cleared by Q_m, including all contributions of weight zero. -/
theorem conditional (w : W) (t : ℕ) :
    tail w t * (Q ℂ w.length : PowerSeries ℂ) =
      (((cleared w).eval (X^t) : ℂ[X]) : PowerSeries ℂ) := by
  induction w generalizing t with
  | nil => simp [WordConditional.nil,cleared,cuts,A,B,G_zero_left,Q]
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    rw [List.length_cons]
    cases s with
    | false =>
      rw [lower,minus,← pow_add,Nat.add_comm b.toNat,boxes w ih]
    | true =>
      have h := congrArg (fun s : PowerSeries ℂ => s * (Q ℂ (w.length+1) : PowerSeries ℂ))
        (upper b w t)
      have hw := WordSeries.series 0 w
      rw [zero_add] at hw
      rw [add_mul,boxes w ih,hw,← plus b w (X^t),← pow_add,Nat.add_comm (!b).toNat,
        Polynomial.coe_add] at h
      exact add_right_cancel h

theorem at_lower_bound (w : W) (t : ℕ) :
    bound w t * (Q ℂ (w.length+1) : PowerSeries ℂ) =
      (((raised w).eval (X^t) : ℂ[X]) : PowerSeries ℂ) :=
  boxes w (conditional w) t

theorem constant (b : Bool) (w : W) :
    (cleared ((true,b)::w)).eval 0 = P 0 w ∧
    (cleared ((true,b)::w)).eval 0 ≠ 0 ∧
    (cleared ((true,b)::w)).eval 0 = (raised w).eval 1 := by
  have hr : (raised w).eval 0 = 0 := by
    rw [raised,eval_finsetSum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h := WordCut.le hj
    rw [eval_mul,eval_X_pow,zero_pow (by omega),mul_zero]
  have hp := plus b w 0
  rw [mul_zero,hr,add_zero] at hp
  rw [hp,at_one]
  exact ⟨rfl,WordSeries.nonzero _ _,rfl⟩

end PathPeriods.WordTransfer
