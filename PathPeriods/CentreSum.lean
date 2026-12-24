module

public import PathPeriods.CentreLog
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace PathPeriods.CentreSum

open Finset CentreLog

variable {M r K d : ℕ} {z : ℂ}

def C (x : ℂ) := (x+1)/(x-1)

theorem reflect {x y : ℂ} (h : x*y = 1) (hx : x ≠ 1) :
    C x = -C y := by
  have hy : y ≠ 1 := by rintro rfl; simp [hx] at h
  unfold C
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hy]
  linear_combination 2*h

theorem twice {x : ℂ} (h : x ≠ 1) : 2 * f x = 1 + C x := by
  unfold f C
  field_simp [sub_ne_zero.mpr h]
  ring

theorem pow_ne (hz : IsPrimitiveRoot z d) {i : ℕ} (hi : 0 < i) (hl : i < d) : z^i ≠ 1 :=
  fun h => hl.not_ge (Nat.le_of_dvd hi ((hz.pow_eq_one_iff_dvd i).mp h))

theorem centre (hk : 2*K = M*r) (hr : r < d) (hz : IsPrimitiveRoot z d)
    (hn : ∀ j < r, z^(M+j+1) ≠ 1) :
    2 * delta M r z - 2 * (K:ℂ) =
      (∑ j ∈ range r, ((M+j+1:ℕ):ℂ)*C (z^(M+j+1))) -
      (∑ j ∈ range r, ((j+1:ℕ):ℂ)*C (z^(j+1))) := by
  have h : 2 * (K:ℂ) = ∑ _j ∈ range r, (M:ℂ) := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm (r:ℂ)]
    exact_mod_cast hk
  rw [h,delta,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  have h₁ := twice (hn j hj')
  have h₂ := twice (pow_ne hz (i:=j+1) (by omega) (by omega))
  rw [show (M : ℂ) = ((M+j+1:ℕ):ℂ) - ((j+1:ℕ):ℂ) by push_cast; ring]
  linear_combination ((M+j+1:ℕ):ℂ) * h₁ - ((j+1:ℕ):ℂ) * h₂

theorem left (hk : 2*K = M*r) (hr : r < d) (hz : IsPrimitiveRoot z d) (hm : d ∣ M) :
    2 * delta M r z - 2 * (K:ℂ) = (M:ℂ) * ∑ j ∈ range r, C (z^(j+1)) := by
  have hp (j : ℕ) : z^(M+j+1) = z^(j+1) := by
    rw [Nat.add_assoc M j 1,pow_add,(hz.pow_eq_one_iff_dvd M).mpr hm,one_mul]
  rw [centre hk hr hz (fun j hj => by rw [hp]; exact pow_ne hz (by omega) (by omega)),
    ← sum_sub_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [hp]
  push_cast
  ring

theorem right (hk : 2*K = M*r) (hr : r < d) (hz : IsPrimitiveRoot z d)
    (hm : d ∣ M+r+1) :
    2 * delta M r z - 2 * (K:ℂ) = -((M+r+1:ℕ):ℂ) * ∑ j ∈ range r, C (z^(j+1)) := by
  have hn (j : ℕ) (hj : j < r) : z^(M+j+1) ≠ 1 := by
    intro h
    have hp := (hz.pow_eq_one_iff_dvd _).mpr hm
    rw [show M+r+1 = M+j+1+(r-j) by omega,pow_add,h,one_mul] at hp
    exact pow_ne hz (by omega) (by omega) hp
  rw [centre hk hr hz hn, ← sum_range_reflect (fun j => ((M+j+1:ℕ):ℂ)*C (z^(M+j+1))),
    ← sum_sub_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  have he : M+(r-1-j)+1+(j+1) = M+r+1 := by omega
  have hp : z^(M+(r-1-j)+1)*z^(j+1) = 1 := by
    rw [← pow_add,he]
    exact (hz.pow_eq_one_iff_dvd _).mpr hm
  have hcast : ((M+(r-1-j)+1:ℕ):ℂ) + ((j+1:ℕ):ℂ) = ((M+r+1:ℕ):ℂ) := by exact_mod_cast he
  rw [reflect hp (hn _ (by omega)),← hcast]
  ring

end PathPeriods.CentreSum
