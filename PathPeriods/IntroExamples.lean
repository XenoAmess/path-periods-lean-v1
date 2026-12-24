module

public import PathPeriods.BlockFull
public import PathPeriods.ExceptionalCount
public import PathPeriods.ExceptionalPeriod
public import PathPeriods.ExceptionalSeries

@[expose] public section

namespace PathPeriods.IntroExamples

open Polynomial hiding factor
open Poles Exceptional ExceptionalPeriod BlockFull

noncomputable section

/-- For the suffix -+, the two counts use the same word, including at weight zero. -/
theorem series_eq (a : ℕ) :
    ThreeSeries.F a 1 1 = ExceptionalCount.path a 0 := by
  apply PowerSeries.ext
  intro n
  rw [ThreeSeries.coeff, ExceptionalCount.coeff_labels, Reverse.counts]
  have he : Reverse.labels (Fibres.word a 1 1) n = ExceptionalCount.labels a 0 n := by
    ext l
    rw [Reverse.mem_labels, ExceptionalCount.mem_labels]
    rfl
  rw [he]

private theorem denom_eq (a : ℕ) :
    den ℂ a (1+1) (a+(1+1)+1) 1 = ExceptionalSeries.denom a 0 := by
  have h : Q ℂ 0 = 1 := Finset.prod_range_zero _
  rw [den, ExceptionalSeries.denom, SingleGaussian.Q_step 1, SingleGaussian.Q_step 0, h]
  simp only [tail, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
    Nat.sub_zero, Nat.add_sub_cancel, S]
  change Q ℂ a * (factor ℂ 1 * factor ℂ 2) * (factor ℂ (a+3) * factor ℂ (a+2)) =
    Q ℂ a * factor ℂ 1 * factor ℂ (a+2) * factor ℂ 2 * factor ℂ (a+3)
  ac_rfl

/-- The collected three-run numerator for this suffix has just two terms. -/
theorem numerator (a : ℕ) : ThreeNumerator.H a 1 1 = factor ℂ (S a 0) := by
  apply Polynomial.coe_injective ℂ
  rw [← ThreeSeries.series, series_eq, denom_eq]
  exact ExceptionalCount.formula a 0

private theorem supported {a d : ℕ} (hd : 0 < d) :
    (∃ k, Intervals.hasSize a 1 1 k ∧ d ∣ k) ↔ 0 < W a 0 d := by
  rw [support_iff hd]
  simp only [Intervals.sizes (by decide : 1 ≤ 1), S]
  constructor
  · rintro ⟨k,hk,h⟩
    have := Nat.le_of_dvd (show 0 < k by omega) h
    by_cases hsmall : d ≤ 2
    · have : d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl <;> simp
    by_cases ha : d ≤ a
    · exact .inl ha
    have : k = a+2 ∨ k = a+3 := by omega
    rcases this with rfl | rfl
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr h)))
  · rintro (h|h|h|h|h)
    · exact ⟨d,by omega,dvd_refl _⟩
    · omega
    · exact ⟨a+2,by omega,h⟩
    · exact ⟨2,by omega,h⟩
    · exact ⟨a+3,by omega,h⟩

/-- A missing order is tested at an arbitrary primitive root, with support
witnessed by an actual ideal size. This includes the order one. -/
theorem missing_iff {a d : ℕ} {z : ℂ} (ha : 6 ≤ a) (hd : 0 < d)
    (hz : IsPrimitiveRoot z d) :
    (∃ k, Intervals.hasSize a 1 1 k ∧ d ∣ k) ∧ P a 1 1 z = 0 ↔ a+4 = 2*d := by
  rw [supported hd, P, numerator, denom_eq, Nat.sub_eq_zero_iff_le, ← not_lt]
  by_cases he : d = 1
  · subst d
    rw [ExceptionalSeries.denom_mult _ _ hd hz, factor_mult hd hz (by unfold S; omega)]
    simp only [W, Nat.div_one, one_dvd, ite_true]
    omega
  have ht : 1 < d := by omega
  rw [ExceptionalSeries.pole_iff a 0 ht hz]
  change 0 < W a 0 d ∧ ¬ Pole a 0 d ↔ _
  rw [← lost_iff hd, Lost, and_iff_right ht, long_arm ht ha]
  rfl

theorem six :
    D 6 0 = 360 ∧ T 6 0 = 72 ∧
    ∀ (d : ℕ) (z : ℂ), 0 < d → IsPrimitiveRoot z d →
      ((∃ k, Intervals.hasSize 6 1 1 k ∧ d ∣ k) ∧ P 6 1 1 z = 0 ↔ d = 5) := by
  refine ⟨by decide, by decide, ?_⟩
  intro d z hd hz
  rw [missing_iff (by decide : 6 ≤ 6) hd hz]
  omega

/-- The missing order six leaves poles of both prime orders two and three. -/
theorem eight :
    D 8 0 = 9240 ∧ T 8 0 = 9240 ∧
    (∀ (d : ℕ) (z : ℂ), 0 < d → IsPrimitiveRoot z d →
      ((∃ k, Intervals.hasSize 8 1 1 k ∧ d ∣ k) ∧ P 8 1 1 z = 0 ↔ d = 6)) ∧
    ∀ (d : ℕ) (z : ℂ), d = 2 ∨ d = 3 → IsPrimitiveRoot z d → 0 < P 8 1 1 z := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro d z hd hz
    rw [missing_iff (by decide : 6 ≤ 8) hd hz]
    omega
  · intro d z hd hz
    rw [P, numerator, denom_eq, Nat.sub_pos_iff_lt,
      ExceptionalSeries.pole_iff 8 0 (by omega) hz]
    rcases hd with rfl | rfl <;> decide

/-- Cleared form of the identity for (a,b,c) = (6,1,1). -/
theorem boundary_series :
    ThreeSeries.F 6 1 1 *
      ((Q ℂ 6 * Q ℂ 2 * (factor ℂ 8 * factor ℂ 9) : ℂ[X]) : PowerSeries ℂ) =
        (factor ℂ 10 : PowerSeries ℂ) := by
  have h := ThreeSeries.series 6 1 1
  rw [numerator, den, tail, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero, one_mul, mul_comm (factor ℂ _)] at h
  exact h

/-- Here 5 > b+c and 5 ≤ a. The simple zero of Q₆ cancels exactly. -/
theorem boundary {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    Intervals.hasSize 6 1 1 5 ∧ rootMultiplicity z (Q ℂ 6) = 1 ∧
    rootMultiplicity z (den ℂ 6 2 9 1) = 1 ∧
    rootMultiplicity z (ThreeNumerator.H 6 1 1) = 1 ∧ P 6 1 1 z = 0 := by
  have hD : rootMultiplicity z (den ℂ 6 2 9 1) = 1 := by
    rw [den_mult (by decide) hz 6 2 (by decide)]
  have hN : rootMultiplicity z (ThreeNumerator.H 6 1 1) = 1 := by
    rw [numerator, factor_mult (by decide) hz (by decide)]
    decide
  refine ⟨(Intervals.sizes (by decide)).mpr (by decide), ?_, hD, hN, ?_⟩
  · rw [Q_mult (by decide) hz]
  · change rootMultiplicity z (den ℂ 6 2 9 1) - _ = 0
    rw [hD,hN]

end

end PathPeriods.IntroExamples
