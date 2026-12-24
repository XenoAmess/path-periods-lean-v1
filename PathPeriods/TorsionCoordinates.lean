module
public import PathPeriods.WordTorsion
public import PathPeriods.TorsionRelation

@[expose] public section
noncomputable section
namespace PathPeriods.WordTorsion
open Polynomial Word WordCut WordArray WordMoments

abbrev support (w : W) := cells (shifted w)
abbrev coeff (w : W) := weight (shifted w)
abbrev xp (w : W) := original w.length

def term (w : W) (x y : ℂ) (i : Index) := x ^ xp w i * y ^ i.1

theorem expand (w : W) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    value w x y = ∑ i ∈ support w, (coeff w i : ℂ) * term w x y i := by
  let ev := (evalRingHom x).comp (mapRingHom (Int.castRingHom ℂ))
  have ee (p : ℤ[X]) : ev p = (p.map (Int.castRingHom ℂ)).eval x := rfl
  let z := y * (x^w.length)⁻¹
  trans ((shifted w).map ev).eval z
  · have step (i : ℕ) (hi : i ≤ w.length) : x^(w.length-i) * z = y*(x^i)⁻¹ := by
      unfold z
      conv_lhs => rhs; rhs; rw [← Nat.sub_add_cancel hi,pow_add]
      have h1 := pow_ne_zero (w.length-i) hx
      have h2 := pow_ne_zero i hx
      field_simp
    simp only [shifted,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,
      eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_one,eval_X,ee,
      ThreeNumerator.map_GZ,map_BZ,Polynomial.map_pow,eval_pow,value,A]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [step i (WordCut.le (Finset.mem_erase.mp hi).2)]
  · conv_lhs => rw [as_sum_support_C_mul_X_pow (shifted w)]
    rw [Polynomial.map_sum,eval_finsetSum,support,cells,Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      eval_mul,eval_C,eval_pow,eval_X,ee]
    conv_lhs => rw [as_sum_support_C_mul_X_pow ((shifted w).coeff j)]
    rw [Polynomial.map_sum,eval_finsetSum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      eval_mul,eval_C,eval_pow,eval_X,Int.coe_castRingHom,term,xp,original,coeff,weight,
      zpow_sub₀ hx,zpow_mul,zpow_natCast,z,mul_pow,inv_pow]
    ring

theorem supported (w : W) : (support w).Nonempty := by
  by_contra hn
  have hv (y : ℂ) : value w 2 y = 0 := by
    rw [expand _ (by norm_num),Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
  have he := hv 1
  rw [vertical_formula] at he
  refine mul_ne_zero (WordNonneg.coeff_zero w (by norm_num : (2:ℂ) ≠ 0))
    (Finset.prod_ne_zero_iff.mpr ?_) he
  intro i hi
  have hi' := (Finset.mem_erase.mp hi).1
  have htwo : (1:ℕ) < 2^i := one_lt_pow₀ (by decide) hi'
  refine sub_ne_zero.mpr fun e => ?_
  have hn' : (2:ℂ)^i = 1 := inv_eq_one.mp e.symm
  exact htwo.ne' (by exact_mod_cast hn')

theorem coeff_ne_zero (w : W) {i : Index} (hi : i ∈ support w) : coeff w i ≠ 0 :=
  mem_support_iff.mp (Finset.mem_sigma.mp hi).2

end PathPeriods.WordTorsion
