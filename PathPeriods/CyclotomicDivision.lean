module

public import PathPeriods.CentreOrder

@[expose] public section
noncomputable section
namespace PathPeriods.CyclotomicDivision

open Polynomial
variable {d : ℕ} {z : ℂ}

theorem once (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (cyclotomic d ℂ) = 1 := by
  have h : (X^d - (1 : ℂ[X])).Separable := by
    simpa using separable_X_pow_sub_C (1:ℂ) (Nat.cast_ne_zero.mpr hd.ne' : (d:ℂ) ≠ 0)
      one_ne_zero
  have hl := rootMultiplicity_le_one_of_separable
    (h.of_dvd (cyclotomic.dvd_X_pow_sub_one d ℂ)) z
  exact le_antisymm hl ((rootMultiplicity_pos (cyclotomic_ne_zero d ℂ)).mpr
    (hz.isRoot_cyclotomic hd))

/-- Exactly n successful divisions with zero remainder and then a nonzero remainder. -/
def stops (d : ℕ) (p : ℚ[X]) : ℕ → Prop
  | 0 => p %ₘ cyclotomic d ℚ ≠ 0
  | n+1 => p %ₘ cyclotomic d ℚ = 0 ∧ stops d (p /ₘ cyclotomic d ℚ) n

theorem iff_mult (hd : 0 < d) (hz : IsPrimitiveRoot z d) (p : ℚ[X])
    (hp : p.map (algebraMap ℚ ℂ) ≠ 0) (n : ℕ) :
    stops d p n ↔ rootMultiplicity z (p.map (algebraMap ℚ ℂ)) = n := by
  have eq (a : ℚ[X]) : a %ₘ cyclotomic d ℚ = 0 ↔
      IsRoot (a.map (algebraMap ℚ ℂ)) z := by
    rw [modByMonic_eq_zero_iff_dvd (cyclotomic.monic _ _),
      SingleConjugate.root_iff_dvd a hd hz]
  induction n generalizing p with
  | zero =>
    rw [stops,ne_eq,eq,← rootMultiplicity_pos hp,not_lt, Nat.le_zero]
  | succ n ih =>
    rw [stops]
    by_cases h : p %ₘ cyclotomic d ℚ = 0
    · rw [and_iff_right h]
      have hs := modByMonic_add_div p (cyclotomic d ℚ)
      rw [h,zero_add] at hs
      have he := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hs
      rw [Polynomial.map_mul,map_cyclotomic] at he
      have hn := ne_of_eq_of_ne he hp
      refine (ih _ (right_ne_zero_of_mul hn)).trans ?_
      rw [← he,rootMultiplicity_mul hn,once hd hz,
        add_comm, Nat.add_right_cancel_iff]
    · rw [iff_false_intro h,false_and,false_iff]
      intro hh
      exact h ((eq p).mpr ((rootMultiplicity_pos hp).mp (by omega)))

end PathPeriods.CyclotomicDivision
