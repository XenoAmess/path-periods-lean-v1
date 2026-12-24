module

public import PathPeriods.SingleEndpoint
public import PathPeriods.SingleClear
public import PathPeriods.SingleCount
public import PathPeriods.SingleModulus
public import PathPeriods.PathGeometry

@[expose] public section

open Polynomial
noncomputable section
namespace PathPeriods.SingleFull

open PathPeriods.Poles PathPeriods.Quasi PathPeriods.SingleGaussian
open PathPeriods.SingleModulus

variable {a m d t : ℕ}

/-- Above half the total length, the only omitted size is a+1. -/
theorem size_large (hm : 3 ≤ m) (hi : a+m+1 < 2*d) (hl : d ≤ a+m+1) :
    Intervals.hasSize a 1 (m-1) d ↔ a+1 ≠ d := by
  rw [Intervals.sizes (by decide)]
  omega

theorem large (hm : 3 ≤ m) (d : ℕ) (hi : a+m+1 < 2*d)
    (hl : d ≤ a+m+1) :
    (∃ z : ℂ, IsPrimitiveRoot z d ∧ (G (a+1) m).eval z ≠ z^(a+1)) ↔
      Intervals.hasSize a 1 (m-1) d ∧ ¬ Single.Candidate a m d := by
  rw [size_large hm hi hl]
  have hd : 2 ≤ d := by omega
  have h₁ : d ≤ a+1+m := by omega
  have h₂ : a+1+m < 2*d := by omega
  obtain ⟨z, hz, hc⟩ := SingleChord.exists_root hd
  have hr : m % d = if m < d then m else m-d := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcases : m % d = m ∧ m < d ∨ m % d = m-d ∧ d ≤ m := by
    split at hr <;> omega
  by_cases he : a+1 = d
  · constructor
    · rintro ⟨w, hw, hn⟩
      apply False.elim
      apply hn
      rw [lucas hw h₁ h₂, ite_eq_left (by omega), show a+1+m-d-m%d = 0 by omega,
        G_zero_left, eval_one, he, hw.pow_eq_one]
    · exact fun h => False.elim (h.1 he)
  rw [and_iff_right he]
  by_cases h0 : m%d = 0
  · have hn : ¬ Single.Candidate a m d := by
      intro h
      have hcon := h.2.2.2
      rw [h0, Single.Congruence, Nat.ModEq] at hcon
      simp only [Nat.zero_add, Nat.zero_mul, Nat.mul_zero, Nat.one_mul,
        Nat.zero_mod, Nat.mod_eq_of_lt (show 2 < 2*d by omega)] at hcon
      omega
    refine iff_of_true ⟨z,hz,?_⟩ hn
    rw [lucas hz h₁ h₂, h0, ite_eq_left (by omega), G_zero_right, eval_one]
    exact (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
  by_cases heq : a+m+2 = 2*d
  · have hn : d ≠ m+1 := by omega
    have heval (w : ℂ) (hw : IsPrimitiveRoot w d) :
        (G (a+1) m).eval w = w^(a+1) ↔ Single.Congruence (m%d) d := by
      have hx : w^(a+1) = w^(d-1-m%d) := by
        rcases hcases with h | h
        · rw [show a+1 = (d-1-m%d)+d by omega, pow_add, hw.pow_eq_one, mul_one]
        · rw [show a+1 = d-1-m%d by omega]
      rw [lucas hw h₁ h₂, ite_eq_left (by omega), show a+1+m-d = d-1 by omega, hx]
      exact SingleEndpoint.endpoint_iff hd (by omega) (by omega) hw
    constructor
    · rintro ⟨w, hw, hw'⟩ h
      exact hw' ((heval w hw).mpr h.2.2.2)
    · intro h
      exact ⟨z, hz, fun hw => h ⟨hd, heq, hn, (heval z hz).mp hw⟩⟩
  refine iff_of_true ⟨z,hz,?_⟩ (fun h => heq h.2.1)
  rw [lucas hz h₁ h₂]
  have hu : ‖z^(a+1)‖ = 1 := by rw [norm_pow, hz.norm'_eq_one (by omega), one_pow]
  intro h
  split at h
  · have hv := interior (a := a+1+m-d-m%d) (r := m%d) hz hc
      (by omega) (by omega) (by omega)
    rw [h, hu] at hv
    exact (lt_irrefl _ hv)
  · rw [← h, norm_zero] at hu
    exact zero_ne_one hu


def count (a m N : ℕ) : ℂ := (SingleCount.labels a m N).card

theorem series (a : ℕ) (hm : 0 < m) :
    SingleCount.path a m * (Q ℂ (a+m+1) : PowerSeries ℂ) =
      ((G (a+1) m - X^(a+1) : ℂ[X]) : PowerSeries ℂ) := by
  have hne : ((Q ℂ (a+1) * Q ℂ m : ℂ[X]) : PowerSeries ℂ) ≠ 0 :=
    fun h => mul_ne_zero (Q_ne_zero _) (Q_ne_zero _) (Polynomial.coe_eq_zero_iff.mp h)
  apply mul_right_cancel₀ hne
  rw [mul_assoc, ← Polynomial.coe_mul, mul_comm (Q ℂ (a+m+1)), SingleCount.formula a m hm,
    ← Polynomial.coe_mul, sub_mul, ← mul_assoc, product,
    show a+1+m = a+m+1 by omega, ← mul_assoc]

theorem period_iff (hm : 3 ≤ m) :
    HasPeriod (count a m) t ↔ 0 < t ∧ Single.T a m ∣ t := by
  have h : count a m = seq (SingleCount.path a m) := by
    funext N
    exact (SingleCount.coeff_labels a m N).symm
  rw [h]
  exact SingleClear.period_iff hm (large hm) (series a (by omega))

theorem least_period (hm : 3 ≤ m) :
    HasPeriod (count a m) (Single.T a m) ∧
    ∀ t, HasPeriod (count a m) t → Single.T a m ≤ t := by
  refine ⟨(period_iff hm).mpr ⟨Single.T_pos _ _, dvd_refl _⟩, ?_⟩
  exact fun _ ht => Nat.le_of_dvd ht.1 ((period_iff hm).mp ht).2

theorem clears (hm : 3 ≤ m) :
    (∀ x : PathGeometry.V a 1 (m-1) → ℝ,
      Geometry.Vertex (PathGeometry.edge a 1 (m-1)) x → Geometry.Clears t x) ↔
    Single.D a m ∣ t :=
  PathGeometry.clears_iff.trans (Single.D_dvd_iff hm).symm

theorem missing_iff (hm : 3 ≤ m) (hd : 0 < d) (hle : d ≤ a+m+1) :
    (Intervals.hasSize a 1 (m-1) d ∧
     ¬ ∃ z : ℂ, IsPrimitiveRoot z d ∧
       rootMultiplicity z (G (a+1) m - X^(a+1)) < rootMultiplicity z (Q ℂ (a+m+1))) ↔
      Single.Candidate a m d := by
  rw [SingleClear.pole_exists_iff a hm hd hle (fun h => large hm d h hle)]
  constructor
  · exact fun h => Classical.byContradiction fun hn => h.2 ⟨h.1, hn⟩
  · exact fun h => ⟨Single.candidate_support hm h,fun h' => h'.2 h⟩

end PathPeriods.SingleFull
