module
public import Mathlib.Data.ZMod.Units
public import PathPeriods.WordCyclo
public import PathPeriods.IntegerTest

@[expose] public section
noncomputable section
namespace PathPeriods.TorsionAverage
open Finset Polynomial
open scoped ArithmeticFunction.Moebius

variable {D d : ℕ} [NeZero D]

def orbit (D : ℕ) [NeZero D] (x : ℂ) := ∑ u : (ZMod D)ˣ, x ^ (u : ZMod D).val

theorem invariant {x : ℂ} (hx : x^D = 1) (v : (ZMod D)ˣ) :
    orbit D (x ^ (v : ZMod D).val) = orbit D x := by
  unfold orbit
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft v) (fun u : (ZMod D)ˣ => x ^ (u : ZMod D).val))
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.coe_mulLeft, Units.val_mul, ZMod.val_mul, ← pow_mul]
  exact (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hx).symm

theorem lift (h : d ∣ D) {k : ℕ} (hk : k.Coprime d) :
    ∃ v : (ZMod D)ˣ, (v : ZMod D).val ≡ k [MOD d] := by
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective h (ZMod.unitOfCoprime k hk)
  refine ⟨v,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  have he := congrArg (fun a : (ZMod d)ˣ => (a : ZMod d)) hv
  simpa [ZMod.unitsMap_def] using he

theorem same (h : d ∣ D) {x y : ℂ} (hx : IsPrimitiveRoot x d)
    (hy : IsPrimitiveRoot y d) : orbit D y = orbit D x := by
  have hd := Nat.pos_of_dvd_of_pos h (NeZero.pos D)
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨k,_,hk,rfl⟩ := hx.isPrimitiveRoot_iff.mp hy
  obtain ⟨v,hv⟩ := lift h hk
  rw [← pow_eq_pow_of_modEq hv hx.pow_eq_one]
  exact invariant (by obtain ⟨t,ht⟩ := h; rw [ht,pow_mul,hx.pow_eq_one,one_pow]) _

theorem trace_one (hd : 0 < d) :
    ∑ z ∈ primitiveRoots d ℂ, z = (μ d : ℂ) := by
  have h := Ramanujan.eval d 1 0 hd
  simp only [pow_one,pow_zero,star_one,mul_one] at h
  rw [← h,Ramanujan.value]
  have he : (d.divisors.filter fun f => 1 ≡ 0 [MOD f]) = {1} := by
    ext i
    simp [Nat.modEq_zero_iff_dvd,Nat.dvd_one,Nat.mem_divisors,hd.ne']
    rintro rfl
    exact one_dvd _
  rw [he]
  simp

theorem perm (u : (ZMod D)ˣ) (h : d ∣ D) :
    ∑ z ∈ primitiveRoots d ℂ, z ^ (u : ZMod D).val = (μ d : ℂ) := by
  have hd := Nat.pos_of_dvd_of_pos h (NeZero.pos D)
  rw [← trace_one hd]
  have hu := (ZMod.val_coe_unit_coprime u).of_dvd_right h
  let S := primitiveRoots d ℂ
  let f := fun z : ℂ => z ^ (u : ZMod D).val
  have hin (z : ℂ) (hz : z ∈ S) : f z ∈ S :=
    (mem_primitiveRoots hd).mpr (((mem_primitiveRoots hd).mp hz).pow_of_coprime _ hu)
  have hi : Set.InjOn f S := by
    intro z hz w hw he
    have h1 := ((mem_primitiveRoots hd).mp hz).pow_eq_one
    have h2 := ((mem_primitiveRoots hd).mp hw).pow_eq_one
    have hm (a : ℂ) (ha : a^d = 1) : f a ^ ((u⁻¹ : (ZMod D)ˣ) : ZMod D).val = a := by
      unfold f
      rw [← pow_mul]
      have hm : (u : ZMod D).val * ((u⁻¹ : (ZMod D)ˣ) : ZMod D).val ≡ 1 [MOD D] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simp
      rw [pow_eq_pow_of_modEq (hm.of_dvd h) ha,pow_one]
    exact (hm _ h1).symm.trans ((congrArg (· ^ ((u⁻¹ : (ZMod D)ˣ) : ZMod D).val) he).trans (hm _ h2))
  have he : S.image f = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr hin) (le_of_eq (card_image_of_injOn hi).symm)
  change ∑ z ∈ S, f z = ∑ z ∈ S, z
  conv_rhs => rw [← he,sum_image hi]

theorem trace (h : d ∣ D) {x : ℂ} (hx : IsPrimitiveRoot x d) :
    (d.totient : ℂ) * orbit D x = (Fintype.card (ZMod D)ˣ : ℂ) * (μ d : ℂ) := by
  have hd := Nat.pos_of_dvd_of_pos h (NeZero.pos D)
  calc
    _ = ∑ z ∈ primitiveRoots d ℂ, orbit D x := by simp [hx.card_primitiveRoots]
    _ = ∑ z ∈ primitiveRoots d ℂ, orbit D z := by
      exact sum_congr rfl fun z hz => (same h hx ((mem_primitiveRoots hd).mp hz)).symm
    _ = _ := by
      unfold orbit
      rw [sum_comm]
      simp [perm _ h]

theorem bound (h : d ∣ D) {x : ℂ} (hx : IsPrimitiveRoot x d) :
    (d.totient : ℝ) * ‖orbit D x‖ ≤ (Fintype.card (ZMod D)ˣ : ℝ) := by
  have he := congrArg norm (trace h hx)
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_intCast] at he
  rw [he]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

theorem order_bound {x : ℂ} (hx : x^D = 1) (B : ℕ)
    (hl : (Fintype.card (ZMod D)ˣ : ℝ) ≤ (B:ℝ) * ‖orbit D x‖) :
    orderOf x ≤ 2 * B^2 := by
  have he := bound (orderOf_dvd_of_pow_eq_one hx) (IsPrimitiveRoot.orderOf x)
  have hp : 0 < (Fintype.card (ZMod D)ˣ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < ‖orbit D x‖ :=
    pos_of_mul_pos_right (hp.trans_le hl) (Nat.cast_nonneg B)
  have hle : (orderOf x).totient ≤ B := by
    exact_mod_cast (le_of_mul_le_mul_right (he.trans hl) hpos)
  exact (WordCyclo.totient_square _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))

end PathPeriods.TorsionAverage
