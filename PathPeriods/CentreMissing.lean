module

public import PathPeriods.CentreRatio

@[expose] public section

namespace PathPeriods.CentreMissing

open CentreRatio
open scoped Classical

variable {A m d n : ℕ}

/-- Centred numerator multiplicity on the denominator range. -/
noncomputable def zeros (A m d : ℕ) : ℕ :=
  if 2 ≤ d ∧ min A m < d ∧ (d ∣ max A m ∨ d ∣ A+m+1) ∧ Even ((A+m)/d * min A m)
  then (if min A m+1 = d then 2 else 1) else 0

theorem missing_supported (h : Missing A m d) :
    0 < d ∧ d ≤ A+m ∧ (m < A → d ≠ A) := by
  unfold Missing at h
  omega

private theorem double_iff (hl : d < n) (hu : n ≤ 2*d) : d ∣ n ↔ n = 2*d := by
  constructor
  · intro h
    have hle := Nat.le_of_dvd (show 0 < n-d by omega) (Nat.dvd_sub h (dvd_refl d))
    omega
  · intro h
    rw [h]
    exact Nat.dvd_mul_left _ _

/-- With one complete block, either endpoint must itself remove the pole.
The order A is excluded from the support when m is shorter. -/
private theorem one_block (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m)
    (hl : d ≤ A+m) (hu : A+m < 2*d) :
    zeros A m d < (A+m)/d ↔ (m < A → d ≠ A) ∧ ¬ Missing A m d := by
  have hw : (A+m)/d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hM : d ∣ max A m ↔ max A m = d :=
    ⟨fun h => Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega),
      fun h => by rw [h]⟩
  have hn : d ∣ A+m+1 ↔ A+m+1 = 2*d := double_iff (by omega) (by omega)
  rw [Nat.even_iff] at he
  simp only [zeros, hw, one_mul, hM, hn, Missing, Nat.even_iff]
  split_ifs <;> omega

/-- With two complete blocks only a double zero can remove the pole.
In this case n+1 = max A m + d, so the endpoints coincide. -/
private theorem two_blocks (ha : 1 ≤ A) (hm : 1 ≤ m)
    (hl : 2*d ≤ A+m) (hu : A+m < 3*d) :
    zeros A m d < (A+m)/d ↔ (m < A → d ≠ A) ∧ ¬ Missing A m d := by
  have hw : (A+m)/d = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  by_cases hs : min A m+1 = d
  · have hf : d ∣ A+m+1 ↔ d ∣ max A m := by
      rw [show A+m+1 = max A m+d by omega, ← Nat.dvd_add_iff_left (dvd_refl d)]
    have hM : d ∣ max A m ↔ max A m = 2*d := double_iff (by omega) (by omega)
    simp only [zeros, hw, hf, hM, Missing, Nat.even_iff]
    split_ifs <;> omega
  · simp only [zeros, hw, ite_eq_right hs, Missing, Nat.even_iff]
    split <;> omega

theorem pole_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (hd : 0 < d)
    (hl : d ≤ A+m) :
    zeros A m d < (A+m)/d ↔ (m < A → d ≠ A) ∧ ¬ Missing A m d := by
  by_cases h₁ : A+m < 2*d
  · exact one_block ha hm he hl h₁
  by_cases h₂ : A+m < 3*d
  · exact two_blocks ha hm (by omega) h₂
  have hw : 3 ≤ (A+m)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  unfold zeros Missing
  split_ifs <;> omega

end PathPeriods.CentreMissing
