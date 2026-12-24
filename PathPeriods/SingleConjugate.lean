module

public import PathPeriods.SingleGaussian
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

/-!
A single primitive-root evaluation detects vanishing at the whole orbit.
The proof descends the Gaussian polynomial to ℚ and uses the common
minimal polynomial. Applying the same argument to each derivative
also gives equality of root multiplicities.
-/

namespace PathPeriods.SingleConjugate

open Polynomial SingleGaussian

variable {d : ℕ} {z w : ℂ}

/-- The Pascal recursion defining G descends to rational coefficients. -/
theorem rational_G (A m : ℕ) : ∃ P : ℚ[X], P.map (algebraMap ℚ ℂ) = G A m := by
  induction A generalizing m with
  | zero => exact ⟨1, by rw [Polynomial.map_one, G_zero_left]⟩
  | succ A ih =>
    induction m with
    | zero => exact ⟨1, by rw [Polynomial.map_one, G_zero_right]⟩
    | succ m ih' =>
      obtain ⟨P, hP⟩ := ih (m+1)
      obtain ⟨Q, hQ⟩ := ih'
      refine ⟨P + X^(A+1) * Q, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, hP, hQ, pascal]

/-- Test a rational polynomial using divisibility by the cyclotomic polynomial. -/
theorem root_iff_dvd (P : ℚ[X]) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    IsRoot (P.map (algebraMap ℚ ℂ)) z ↔ cyclotomic d ℚ ∣ P := by
  rw [cyclotomic_eq_minpoly_rat hz hd, minpoly.dvd_iff, aeval_def, eval₂_eq_eval_map,
    IsRoot.def]

theorem rational_root_iff (P : ℚ[X]) (hd : 0 < d)
    (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w d) :
    IsRoot (P.map (algebraMap ℚ ℂ)) z ↔ IsRoot (P.map (algebraMap ℚ ℂ)) w := by
  rw [root_iff_dvd P hd hz, root_iff_dvd P hd hw]

theorem rational_mult_eq (P : ℚ[X]) (hd : 0 < d)
    (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w d) :
    rootMultiplicity z (P.map (algebraMap ℚ ℂ)) =
      rootMultiplicity w (P.map (algebraMap ℚ ℂ)) := by
  by_cases hP : P.map (algebraMap ℚ ℂ) = 0
  · rw [hP, rootMultiplicity_zero, rootMultiplicity_zero]
  have he (n : ℕ) :
      n < rootMultiplicity z (P.map (algebraMap ℚ ℂ)) ↔
        n < rootMultiplicity w (P.map (algebraMap ℚ ℂ)) := by
    rw [lt_rootMultiplicity_iff_isRoot_iterate_derivative hP,
      lt_rootMultiplicity_iff_isRoot_iterate_derivative hP]
    simp only [iterate_derivative_map, rational_root_iff _ hd hz hw]
  exact Nat.le_antisymm
    (Nat.le_of_not_gt (fun h => (Nat.lt_irrefl _) ((he _).mp h)))
    (Nat.le_of_not_gt (fun h => (Nat.lt_irrefl _) ((he _).mpr h)))

/-- All monomial perturbations of the Gaussian have uniform multiplicity
at primitive roots of the same positive order. -/
theorem mult_eq (A m u : ℕ) (hd : 0 < d)
    (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w d) :
    rootMultiplicity z (G A m - X ^ u) = rootMultiplicity w (G A m - X ^ u) := by
  obtain ⟨P, hP⟩ := rational_G A m
  have h := rational_mult_eq (P - X ^ u) hd hz hw
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, hP] at h
  exact h

theorem eval_pow_iff (A m u : ℕ) (hd : 0 < d)
    (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w d) :
    (G A m).eval z = z ^ u ↔ (G A m).eval w = w ^ u := by
  obtain ⟨P, hP⟩ := rational_G A m
  have h := rational_root_iff (P - X ^ u) hd hz hw
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, hP] at h
  simpa only [IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero] using h

/-- The single-edge specialization, including zero block sizes. -/
theorem eval_iff (A m : ℕ) (hd : 2 ≤ d)
    (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w d) :
    (G A m).eval z = z ^ A ↔ (G A m).eval w = w ^ A :=
  eval_pow_iff A m A (by omega) hz hw

end PathPeriods.SingleConjugate
