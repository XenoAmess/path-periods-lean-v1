module

public import PathPeriods.SingleChord
public import PathPeriods.SingleGaussian

@[expose] public section
open Polynomial
noncomputable section
namespace PathPeriods.SingleModulus
open PathPeriods.Poles PathPeriods.SingleGaussian
variable {a r d : ℕ} {ζ : ℂ}

/-- Reflection of a full interval of chord lengths. -/
theorem reflect (hz : IsPrimitiveRoot ζ d) (h : a+r < d) :
    ‖(G a r).eval ζ‖ = ‖(G (d-1-r-a) r).eval ζ‖ := by
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (eval_Q_ne_zero hz (show r < d by omega)))
  rw [← norm_mul, ← norm_mul, eval_block, eval_block, norm_prod, norm_prod]
  rw [← Finset.prod_range_reflect (fun j => ‖1 - ζ^(a+j+1)‖) r]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  let i := a + (r - 1 - j) + 1
  let l := d - 1 - r - a + j + 1
  have he : i+l = d := by unfold i l; omega
  change ‖1 - ζ^i‖ = ‖1 - ζ^l‖
  have hu : ‖ζ^l‖ = 1 := by rw [norm_pow, hz.norm'_eq_one (by omega), one_pow]
  rw [← mul_one ‖1 - ζ^i‖, ← hu, ← norm_mul, sub_mul, one_mul, ← pow_add, he,
    hz.pow_eq_one, norm_sub_rev]

def Chords (ζ : ℂ) (d : ℕ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → j < d → i + j < d → ‖1 - ζ^i‖ < ‖1 - ζ^j‖

theorem first_half (hc : Chords ζ d)
    (ha : 1 ≤ a) (hr : 1 ≤ r) (h : 2*a+r < d) :
    1 < ‖(G a r).eval ζ‖ := by
  rw [symmetry]
  apply lt_of_mul_lt_mul_right _ (norm_nonneg ((Q ℂ a).eval ζ))
  rw [one_mul, ← norm_mul, eval_block]
  have ev := eval_block 0 a ζ
  rw [G_zero_left, eval_one, one_mul] at ev
  rw [ev]
  rw [norm_prod, norm_prod]
  simp only [zero_add]
  have core (j : ℕ) (hj : j < a) :
      ‖1 - ζ^(j+1)‖ < ‖1 - ζ^(r+j+1)‖ :=
    hc _ _ (by omega) (by omega) (by omega) (by omega)
  have aux (b : ℕ) (hp : 1 ≤ b) (hb : b ≤ a) :
      (∏ j ∈ Finset.range b, ‖1 - ζ^(j+1)‖) <
      (∏ j ∈ Finset.range b, ‖1 - ζ^(r+j+1)‖) := by
    induction b with
    | zero => omega
    | succ b ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      rcases Nat.eq_zero_or_pos b with h0 | hp'
      · subst b
        simpa using core 0 (by omega)
      · have hch := core b (by omega)
        exact lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left hch.le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
          (mul_lt_mul_of_pos_right (ih hp' (by omega)) ((norm_nonneg _).trans_lt hch))
  exact aux a ha le_rfl

theorem interior (hz : IsPrimitiveRoot ζ d) (hc : Chords ζ d)
    (ha : 1 ≤ a) (hr : 1 ≤ r) (h : a+r < d-1) :
    1 < ‖(G a r).eval ζ‖ := by
  by_cases hlt : 2*a+r < d
  · exact first_half hc ha hr hlt
  rw [reflect hz (by omega)]
  exact first_half hc (by omega) hr (by omega)

end PathPeriods.SingleModulus
