module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PathPeriods.SingleChord

open Real

/-- Squared chord of the regular polygon, including the index zero. -/
theorem chord_sq (d i : ℕ) :
    ‖1 - Complex.exp (2 * π * Complex.I / d) ^ i‖ ^ 2 =
      1 + 1 - 2 * cos ((i : ℝ) * (2 * π / d)) := by
  have harg : (i : ℂ) * (2 * π * Complex.I / d) =
      (((i : ℝ) * (2 * π / d) : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    simp only [div_eq_mul_inv]
    ring
  rw [← Complex.exp_natCast_mul, harg, Complex.sq_norm, Complex.normSq_sub,
    map_one, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow,
    one_mul, Complex.conj_re, Complex.exp_ofReal_mul_I_re]

/-- Reflection across the real axis reduces the far endpoint to the upper semicircle. -/
theorem chord_lt {i j d : ℕ} (hij : i < j) (hs : i + j < d) :
    ‖1 - Complex.exp (2 * π * Complex.I / d) ^ i‖ <
      ‖1 - Complex.exp (2 * π * Complex.I / d) ^ j‖ := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := 2 * π / d
  have hp : 0 < α := div_pos Real.two_pi_pos hd
  have hi : 0 ≤ (i : ℝ) * α := mul_nonneg (Nat.cast_nonneg _) hp.le
  have hlt : (i : ℝ) * α < (j : ℝ) * α :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hp
  have hsum : (i : ℝ) * α + (j : ℝ) * α < 2 * π := by
    rw [← add_mul, ← Nat.cast_add]
    exact (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hs) hp).trans_eq
      ((mul_comm _ α).trans (div_mul_cancel₀ _ hd.ne'))
  have hc : cos ((j : ℝ) * α) < cos ((i : ℝ) * α) := by
    rcases le_total ((j : ℝ) * α) π with h | h
    · exact cos_lt_cos_of_nonneg_of_le_pi hi h hlt
    · rw [← cos_two_pi_sub ((j : ℝ) * α)]
      exact cos_lt_cos_of_nonneg_of_le_pi hi (by linarith) (by linarith)
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), chord_sq, chord_sq]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hc (by norm_num : (0:ℝ) < 2)) _

/-- A primitive d-th root with simultaneous strict chord comparisons. -/
theorem exists_root {d : ℕ} (hd : 2 ≤ d) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧ ∀ i j : ℕ,
      1 ≤ i → i < j → j < d → i + j < d → ‖1 - ζ^i‖ < ‖1 - ζ^j‖ := by
  exact ⟨_, Complex.isPrimitiveRoot_exp d (by omega),
    fun _ _ _ hij _ hs => chord_lt hij hs⟩

end PathPeriods.SingleChord
