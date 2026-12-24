module

public import PathPeriods.IdealStrip
public import PathPeriods.IdealProduct

@[expose] public section
noncomputable section

namespace PathPeriods.IdealRegular

open scoped Classical
open IdealCount Geometry Polynomial

variable {z : ℂ} {S T : PowerSeries ℂ}

theorem reg_poly (p : ℂ[X]) : Reg z (p : PowerSeries ℂ) :=
  ⟨p, 1, by simp, by simp⟩

theorem reg_mul (hs : Reg z S) (ht : Reg z T) : Reg z (S * T) := by
  obtain ⟨p, q, hq, hp⟩ := hs
  obtain ⟨r, u, hu, hr⟩ := ht
  refine ⟨p * r, q * u, ?_, ?_⟩
  · rw [eval_mul]
    exact mul_ne_zero hq hu
  · rw [coe_mul, coe_mul, mul_mul_mul_comm, hp, hr]

theorem reg_add (hs : Reg z S) (ht : Reg z T) : Reg z (S + T) := by
  obtain ⟨p, q, hq, hp⟩ := hs
  obtain ⟨r, u, hu, hr⟩ := ht
  refine ⟨p * u + r * q, q * u, ?_, ?_⟩
  · rw [eval_mul]
    exact mul_ne_zero hq hu
  · rw [coe_mul, coe_add, coe_mul, coe_mul, add_mul, ← mul_assoc, hp,
      ← mul_assoc, mul_right_comm T, hr]

theorem reg_sum {α : Type*} {s : Finset α} {f : α → PowerSeries ℂ}
    (h : ∀ i ∈ s, Reg z (f i)) : Reg z (∑ i ∈ s, f i) := by
  have hzero : Reg z 0 := by simpa only [coe_zero] using reg_poly (z := z) 0
  exact Finset.sum_induction _ _ (fun _ _ => reg_add) hzero h

theorem reg_cancel {a : ℂ[X]} (ha : a.eval z ≠ 0)
    (hs : Reg z (S * (a : PowerSeries ℂ))) : Reg z S := by
  obtain ⟨p, q, hq, hp⟩ := hs
  refine ⟨p, a * q, ?_, ?_⟩
  · rw [eval_mul]
    exact mul_ne_zero ha hq
  · rw [coe_mul, ← mul_assoc, hp]

/-- Only the sizes of nonempty connected ideals can force a pole. -/
theorem regular {V : Type} [Fintype V] {E : V → V → Prop} (σ : V → V → Bool)
    {I : Finset V} (hi : Ideal E I) {d : ℕ} {z : ℂ} (hd : 0 < d)
    (hz : IsPrimitiveRoot z d)
    (hs : ∀ J : Finset V, J.Nonempty → Ideal E J → Connected E J → ¬ d ∣ J.card) :
    Reg z (F E σ I) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hI
    · rw [IdealProduct.empty]
      simpa only [coe_one] using reg_poly (z := z) 1
    by_cases hn : Connected E I
    · have ha : (Poles.factor ℂ I.card).eval z ≠ 0 := by
        intro h
        have hcard := Finset.card_pos.mpr hI
        have hm := (rootMultiplicity_pos (Poles.factor_ne_zero hcard)).mpr
          (show IsRoot (Poles.factor ℂ I.card) z from h)
        rw [Poles.factor_mult hd hz hcard, ite_eq_right (hs I hI hi hn)] at hm
        exact (Nat.lt_irrefl 0) hm
      apply reg_cancel ha
      rw [Poles.factor, coe_sub, coe_one, coe_pow, coe_X, IdealStrip.strip σ hi]
      apply reg_sum
      intro J hJ
      obtain ⟨hmem, hallowed⟩ := Finset.mem_filter.mp hJ
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hmem
      have hlt : J ⊂ I := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩
      refine reg_mul ?_ (ih J hlt hallowed.1)
      simpa only [coe_pow, coe_X] using reg_poly (z := z) (X ^ J.card)
    · obtain ⟨A, B, hA, hB, ha, hb, h⟩ := IdealProduct.split σ hi hn
      rw [h]
      exact reg_mul (ih A hA ha) (ih B hB hb)

end PathPeriods.IdealRegular
