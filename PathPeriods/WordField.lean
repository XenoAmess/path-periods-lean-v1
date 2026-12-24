module
public import PathPeriods.WordNormalize
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
noncomputable section

namespace PathPeriods.WordField

open Polynomial Word WordCut WordSub
abbrev K := FractionRing ℂ[X]
abbrev φ : ℂ[X] →+* K := algebraMap _ _
def q : K := φ X

theorem inj : Function.Injective φ := IsFractionRing.injective _ _

theorem qnz : q ≠ 0 := by
  unfold q
  exact (map_ne_zero_iff φ inj).mpr X_ne_zero

def H (w : W) : Polynomial K :=
  ∑ j ∈ cuts w, C (φ (A w j)) *
    ∏ i ∈ (cuts w).erase j, (1 - X * C ((q^i)⁻¹))

def shift (s : ℕ) (w : W) : K := ∏ i ∈ cuts w, q^(s+i)

theorem snz (s : ℕ) (w : W) : shift s w ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ qnz

theorem rescale (w : W) (s : ℕ) :
    (neg s w).map φ = C (shift s w) * (H w).comp (X * C ((q^s)⁻¹)) := by
  have : Infinite K := Infinite.of_injective φ inj
  apply Polynomial.funext
  intro z
  simp only [neg,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,
    Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X,
    eval_pow,eval_comp,H,eval_one,_root_.map_mul,_root_.map_pow,← show q=φ X from rfl]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hf (i : ℕ) : q^(s+i) - z = q^(s+i) * (1-z*(q^s)⁻¹*(q^i)⁻¹) := by
    rw [pow_add]
    have hs := pow_ne_zero s qnz
    have hi := pow_ne_zero i qnz
    field_simp
  simp only [hf,Finset.prod_mul_distrib]
  rw [shift,← Finset.mul_prod_erase (cuts w) (fun i => q^(s+i)) hj]
  ring

theorem negative_eval (w : W) (s : ℕ) :
    φ ((neg s w).eval 1) = shift s w * (H w).eval ((q^s)⁻¹) := by
  rw [← eval_map_apply,rescale,map_one,eval_mul,eval_C,eval_comp,eval_mul,eval_X,eval_C,one_mul]

theorem positive_eval (w : W) (t : ℕ) :
    φ (pos t w) = shift 0 w * (H w).eval (q^t) := by
  rw [← WordNormalize.positive,← eval_map_apply,rescale,eval_mul,eval_C,eval_comp,
    eval_mul,eval_X,eval_C,pow_zero,inv_one,mul_one,map_pow]
  rfl

theorem root_iff (w : W) (t : ℤ) : Root w t ↔ (H w).eval (q^t) = 0 := by
  rw [Root]
  split
  · rename_i ht
    have he : q^t = (q^t.natAbs)⁻¹ := by
      rw [← zpow_natCast,← zpow_neg,Int.natCast_natAbs,abs_of_neg ht,neg_neg]
    rw [← (map_eq_zero_iff φ inj),negative_eval,he,mul_eq_zero,or_iff_right (snz _ _)]
  · rename_i ht
    have he : q^t = q^t.toNat := by
      rw [← zpow_natCast,Int.toNat_of_nonneg (by omega)]
    rw [← (map_eq_zero_iff φ inj),positive_eval,he,mul_eq_zero,or_iff_right (snz _ _)]

theorem slope (w : W) :
    φ ((derivative (neg 1 w)).eval 1) =
      shift 1 w * (q⁻¹ * (derivative (H w)).eval q⁻¹) := by
  rw [← eval_map_apply,← derivative_map,rescale,derivative_C_mul,derivative_comp]
  simp

theorem classify (b : Bool) (v : W) (t : ℤ) :
    (H ((false,b)::v)).eval (q^t) = 0 ↔
      t = -1 ∧ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)) :=
  (root_iff _ _).symm.trans (WordIdentity.classify _ _ _)

theorem simple (b : Bool) (v : W) (hr : (H ((false,b)::v)).eval q⁻¹ = 0) :
    rootMultiplicity q⁻¹ (H ((false,b)::v)) = 1 := by
  have h := WordIdentity.simple b v ((root_iff _ _).mpr (by simpa using hr))
  have hs := (map_ne_zero_iff φ inj).mpr h
  rw [slope] at hs
  have hne : ¬ IsRoot (derivative (H ((false,b)::v))) q⁻¹ :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hs)
  have hp : H ((false,b)::v) ≠ 0 := by
    intro h0
    exact hne (by simp [h0])
  have h1 := (rootMultiplicity_pos hp).mpr hr
  have h2 := mt (one_lt_rootMultiplicity_iff_isRoot hp).mp (fun x => hne x.2)
  omega

theorem weak_iff (v : List Bool) (t : ℤ) :
    (H (weak (false::v))).eval (q^t) = 0 ↔ t = -1 ∧ Inversions.I (false::v) = 1 :=
  (root_iff _ _).symm.trans (WordIdentity.weak_iff v t)

end PathPeriods.WordField
