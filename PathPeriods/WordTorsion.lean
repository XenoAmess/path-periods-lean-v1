module
public import PathPeriods.WordAtOne
public import PathPeriods.WordNonneg
public import PathPeriods.WordField
public import PathPeriods.WordValuation

@[expose] public section
noncomputable section
namespace PathPeriods.WordTorsion
open Polynomial Word WordCut WordSub

/-- Clearing H(x,y) by the product of the cut monomials changes
no zero on the algebraic torus. -/
def clear (w : W) (x y : ℂ) : ℂ :=
  ((neg 0 w).map (evalRingHom x)).eval y

def value (w : W) (x y : ℂ) : ℂ :=
  ∑ j ∈ cuts w, (A w j).eval x * ∏ i ∈ (cuts w).erase j, (1 - y * (x^i)⁻¹)

theorem factor (w : W) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    clear w x y = (∏ i ∈ cuts w, x^i) * value w x y := by
  have he (f : ℂ[X]) : evalRingHom x f = Polynomial.eval x f := rfl
  simp only [clear,neg,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,eval_finsetSum,
    eval_mul,eval_C,eval_prod,eval_sub,eval_X,he,zero_add,eval_X_pow,value,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hf (i : ℕ) : x^i-y=x^i*(1-y*(x^i)⁻¹) := by
    have := pow_ne_zero i hx
    field_simp
  simp only [hf,Finset.prod_mul_distrib]
  rw [← Finset.mul_prod_erase (cuts w) (fun i => x^i) hj]
  ring

theorem at_one (b : Bool) (v : W) {y : ℂ}
    (h : clear ((false,b)::v) 1 y = 0) : y = 1 := by
  obtain ⟨c,hc,he⟩ := WordValuation.eval_one_pos 0 v
  rw [clear,WordAtOne.eval,eval_mul,eval_C,he,eval_pow,eval_sub,eval_one,eval_X] at h
  by_contra hn
  exact mul_ne_zero (by exact_mod_cast hc.ne') (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hn))) h

/-- On the fibre x = 1, a nonvertical binomial torus component
would force every j-th root of its constant to equal one. -/
theorem nonvertical (b : Bool) (v : W) (i j : ℤ) (hj : j ≠ 0)
    {ω : ℂ} (hω : ω ≠ 0)
    (h : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 → x^i*y^j = ω → value ((false,b)::v) x y = 0) :
    j.natAbs = 1 ∧ ω = 1 := by
  have only (y : ℂ) (hy : y ≠ 0) (e : y^j = ω) : y = 1 := by
    refine at_one b v ?_
    rw [factor _ one_ne_zero,h 1 y one_ne_zero hy (by simpa using e),mul_zero]
  have hj' : 0 < j.natAbs := Int.natAbs_pos.mpr hj
  have hex : ∃ y : ℂ, y ≠ 0 ∧ y^j = ω := by
    refine ⟨Complex.exp (Complex.log ω / j),Complex.exp_ne_zero _,?_⟩
    have hn : (j : ℂ) ≠ 0 := by exact_mod_cast hj
    rw [← Complex.exp_intCast_mul,mul_div_cancel₀ _ hn,Complex.exp_log hω]
  obtain ⟨y,hy,e⟩ := hex
  have hw : ω = 1 := by rw [← e,only y hy e,one_zpow]
  refine ⟨?_,hw⟩
  have hz := Complex.isPrimitiveRoot_exp _ hj'.ne'
  have eq := hz.pow_eq_one
  have eq' := only _ (hz.ne_zero hj'.ne') (by
    rw [hw]
    cases j with
    | ofNat n => simpa using eq
    | negSucc n => rw [zpow_negSucc, inv_eq_one]; exact eq)
  exact Nat.eq_one_of_dvd_one (hz.dvd_of_pow_eq_one 1 (by rw [pow_one,eq']))

/-- The zero cut is the only nonvanishing summand at Y = 1. -/
theorem vertical_formula (w : W) (x : ℂ) :
    value w x 1 = (A w 0).eval x * ∏ i ∈ (cuts w).erase 0, (1 - (x^i)⁻¹) := by
  rw [value, Finset.sum_eq_single_of_mem 0 (WordNonneg.zero_mem w)]
  · simp
  · intro j _ hj
    have h := Finset.mem_erase.mpr ⟨Ne.symm hj, WordNonneg.zero_mem w⟩
    rw [Finset.prod_eq_zero h (by simp),mul_zero]

theorem vertical (w : W) {d : ℕ} (hd : 0 < d) {x : ℂ} (hx : IsPrimitiveRoot x d)
    (h : ∀ y : ℂ, y ≠ 0 → value w x y = 0) : d ≤ w.length := by
  by_contra! hl
  have he := h 1 one_ne_zero
  rw [vertical_formula] at he
  refine mul_ne_zero (WordNonneg.coeff_zero w (hx.ne_zero hd.ne'))
    (Finset.prod_ne_zero_iff.mpr ?_) he
  intro i hi
  obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hi
  refine sub_ne_zero.mpr fun e => ?_
  have hpow : x^i = 1 := inv_eq_one.mp e.symm
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (hx.dvd_of_pow_eq_one i hpow)).not_gt
    (lt_of_le_of_lt (WordCut.le hin) hl)

end PathPeriods.WordTorsion
