module

public import PathPeriods.BlockIndex
public import PathPeriods.BlockRoot
public import PathPeriods.BlockRatio
public import PathPeriods.BlockClear

@[expose] public section

namespace PathPeriods.BlockTerm

open Polynomial hiding factor
open SingleGaussian Poles ThreeNumerator ThreePhase ThreeResidue BlockSum BlockIndex

noncomputable section

variable {m c d j L : ℕ} {z : ℂ}

def scale (z : ℂ) (c L : ℕ) := phase z c / (1-z^L)

theorem scale_ne (hz : IsPrimitiveRoot z d) (hl : 0 < L) (hd : L < d) (c : ℕ) :
    scale z c L ≠ 0 := by
  apply div_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (hz.ne_zero (by omega)))
  · exact sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hl.ne' hd).symm

/-- Values of the regular terms, including the terms with a vanishing Gaussian. -/
theorem ordinary (hz : IsPrimitiveRoot z d) (hd : 0 < d) (hm : d ∣ m)
    (hj : j ≤ c) (hc : c < m) :
    phase z (c-j) * (G j (m-j)).eval z =
      phase z c * (if d ∣ j then B (m/d) (j/d) else 0) := by
  by_cases h : d ∣ j
  · rw [ite_eq_left h]
    have hx := Nat.div_mul_cancel h
    have hy := Nat.div_mul_cancel hm
    have he := ThreeLucas.lucas hd hz (j/d) (m/d-j/d) 0 0 (by omega)
    have hv := Nat.div_le_div_right (c := d) (show j ≤ m by omega)
    rw [Nat.add_zero, Nat.add_zero, Nat.sub_mul, hx, hy,
      Nat.add_sub_of_le hv, G_zero_left, eval_one, mul_one] at he
    rw [he, shift hd hz (c-j) (j/d), hx, Nat.sub_add_cancel hj, B]
    ac_rfl
  · have hcarry : d ≤ j%d + (m-j)%d := by
      by_contra! hh
      have ht := Nat.add_mod j (m-j) d
      rw [Nat.add_sub_of_le (show j ≤ m by omega), Nat.mod_eq_zero_of_dvd hm, Nat.mod_eq_of_lt hh] at ht
      exact h (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    rw [ite_eq_right h, Lucas.carry hd hz hcarry, mul_zero, mul_zero]

theorem remove (hz : IsPrimitiveRoot z d) (hl : 0 < L) (hd : L < d)
    (hm : d ∣ m) (hj : j ≤ c) (hc : c < m) (he : d ∣ m+L-j) :
    ∃ U V : ℂ[X], V.eval z ≠ 0 ∧
      ((-1:ℂ[X])^(c-j) * X^((c-j)*(c-j+1)/2) * G j (m-j)) * V =
        factor ℂ (m+L-j) * U ∧
      U.eval z = scale z c L * (-(z^(c*L))⁻¹ * B (m/d) (j/d)) * V.eval z := by
  have hd' : 0 < d := by omega
  have hmod : j%d = L := by
    have ht := residue hd' hd hm
    have hj' : (m+L)%d = j%d := by
      conv_lhs => rw [show m+L = j+(m+L-j) by omega, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd he, Nat.add_zero, Nat.mod_mod]
    exact hj'.symm.trans ht
  have hv := Nat.div_add_mod' j d
  rw [hmod] at hv
  have hu := Nat.div_mul_cancel hm
  have ht : j/d < m/d := (Nat.div_lt_iff_lt_mul hd').mpr (by omega)
  obtain ⟨U,V,hn,h1,h2⟩ := BlockRatio.regular hz hl hd ht
  have hr := BlockRoot.ratio hz hl hd ht (show j/d*d+L ≤ c by omega)
  have ht' : (m/d-j/d)*d = m+L-j := by rw [Nat.sub_mul]; omega
  rw [hv, hu, ht'] at h1
  rw [hv, hu] at h2 hr
  let p : ℂ[X] := (-1:ℂ[X])^(c-j) * X^((c-j)*(c-j+1)/2)
  refine ⟨p * U,V,hn,?_,?_⟩
  · rw [mul_assoc, h1, mul_left_comm]
  · have hev : p.eval z = phase z (c-j) := by simp [p, phase]
    rw [eval_mul, hev, h2, scale, B, ← mul_assoc, ← mul_div_assoc,
      ← mul_div_assoc, ← mul_assoc, hr]
    ring

theorem summand {a b i : ℕ} (hz : IsPrimitiveRoot z d) (hl : a+1 < d) (hb : 1 ≤ b)
    (hm : d ∣ b+c) (hi : i ≤ c) :
    ∃ U V : ℂ[X], V.eval z ≠ 0 ∧
      A b c i * V = factor ℂ (a+b+1+i) * U ∧
      U.eval z = scale z c (a+1) *
        term (b+c) c d (a+1) ((z^(c*(a+1)))⁻¹) i * V.eval z := by
  have hd : 0 < d := by omega
  have ht : b+c+(a+1)-c+i = a+b+1+i := by omega
  have hq : b+c+(a+1)-(c-i) = a+b+1+i := by omega
  have hr : (a+b+1+i)+(c-i) = b+c+(a+1) := by omega
  have hval := residue hd hl hm
  unfold term
  rw [ht]
  by_cases he : d ∣ a+b+1+i
  · have hnot : ¬ d ∣ c-i := by
      intro h
      have hs := dvd_add he h
      rw [hr] at hs
      have := Nat.mod_eq_zero_of_dvd hs
      omega
    rw [ite_eq_right hnot, ite_eq_left he, zero_sub, ← neg_mul]
    have h := remove hz (by omega : 0 < a+1) hl hm (Nat.sub_le c i)
      (show c < b+c by omega) (by rwa [hq])
    rw [hq, Nat.sub_sub_self hi, show b+c-(c-i) = b+i by omega] at h
    exact h
  · rw [ite_eq_right he, mul_zero, sub_zero]
    have hn : (factor ℂ (a+b+1+i)).eval z ≠ 0 := mt (factor_isRoot hz _).mp he
    refine ⟨A b c i, factor ℂ (a+b+1+i), hn, mul_comm _ _, ?_⟩
    have ho := ordinary hz hd hm (Nat.sub_le c i) (show c < b+c by omega)
    rw [Nat.sub_sub_self hi, show b+c-(c-i) = b+i by omega] at ho
    rw [ThreeForced.eval_A, ho, scale]
    split
    next hv =>
      have hpow : z^(a+b+1+i) = z^(a+1) := by
        have h := congrArg (fun k : ℕ => z^k) hr
        simpa only [pow_add z (a+b+1+i), pow_add z (b+c), (hz.pow_eq_one_iff_dvd _).mpr hv,
          (hz.pow_eq_one_iff_dvd _).mpr hm, one_mul, mul_one] using h
      have hne : 1 - z^(a+1) ≠ 0 :=
        sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by omega) hl).symm
      rw [factor, eval_sub, eval_one, eval_pow, eval_X, hpow,
        mul_right_comm (_ / _), div_mul_cancel₀ _ hne]
    next => simp

end
end PathPeriods.BlockTerm
