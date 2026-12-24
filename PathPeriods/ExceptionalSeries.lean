module

public import PathPeriods.Quasi
public import PathPeriods.Exceptional

@[expose] public section

/-!
The product for the exceptional family. The two arms may be empty.
The root of order one forces the clearing exponent to be at least S - 1.
-/

namespace PathPeriods.ExceptionalSeries

open Polynomial Poles Quasi Exceptional

noncomputable section

variable {a k d t r : ℕ} {ζ : ℂ} {F : PowerSeries ℂ}

/-- Unreduced denominator, retaining the factor 1-X. -/
def denom (a k : ℕ) : ℂ[X] :=
  Q ℂ a * Q ℂ k * factor ℂ 1 * factor ℂ (a+2) * factor ℂ (k+2) *
    factor ℂ (S a k - 1)

private theorem length_pos (a k : ℕ) : 0 < S a k - 1 := by
  unfold S
  omega

private theorem sum_pos (a k : ℕ) : 0 < S a k := by
  unfold S
  omega

theorem denom_ne_zero (a k : ℕ) : denom a k ≠ 0 := by
  unfold denom
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (Q_ne_zero a) (Q_ne_zero k)) (factor_ne_zero (by decide)))
    (factor_ne_zero (by omega))) (factor_ne_zero (by omega)))
    (factor_ne_zero (length_pos a k))

theorem proper (a k : ℕ) : (factor ℂ (S a k)).natDegree < (denom a k).natDegree := by
  rw [factor_degree (sum_pos a k), denom]
  have h₀ : Q ℂ a * Q ℂ k * factor ℂ 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Q_ne_zero a) (Q_ne_zero k)) (factor_ne_zero (by decide))
  have ha := factor_ne_zero (K := ℂ) (show 0 < a + 2 by omega)
  have hk := factor_ne_zero (K := ℂ) (show 0 < k + 2 by omega)
  rw [natDegree_mul (mul_ne_zero (mul_ne_zero h₀ ha) hk) (factor_ne_zero (length_pos a k)),
    natDegree_mul (mul_ne_zero h₀ ha) hk, natDegree_mul h₀ ha,
    factor_degree (show 0 < a + 2 by omega), factor_degree (show 0 < k + 2 by omega),
    factor_degree (length_pos a k), S]
  omega

theorem denom_splits (a k : ℕ) : (denom a k).Splits := by
  have h (j : ℕ) : (Q ℂ j).Splits := Splits.prod fun i _ => factor_splits (Nat.succ_pos i)
  exact (((((h a).mul (h k)).mul (factor_splits (by decide))).mul
    (factor_splits (by omega))).mul (factor_splits (by omega))).mul
    (factor_splits (length_pos a k))

/-- No other root orders are possible, even when one or both arms vanish. -/
theorem order_bounds (hr : IsRoot (denom a k) ζ) :
    0 < orderOf ζ ∧ orderOf ζ ≤ S a k - 1 := by
  have aux {j : ℕ} (hj : 0 < j) (hle : j ≤ S a k - 1) (hdj : orderOf ζ ∣ j) :
      0 < orderOf ζ ∧ orderOf ζ ≤ S a k - 1 :=
    ⟨Nat.pos_of_dvd_of_pos hdj hj, Nat.le_trans (Nat.le_of_dvd hj hdj) hle⟩
  have hS : S a k = a + 2 + (k + 2) := rfl
  simp only [denom, IsRoot.def, eval_mul, mul_eq_zero] at hr
  simp only [← IsRoot.def, Q, isRoot_prod, Finset.mem_range,
    factor_isRoot (IsPrimitiveRoot.orderOf ζ)] at hr
  rcases hr with ((((⟨j, hj, h⟩ | ⟨j, hj, h⟩) | h) | h) | h) | h <;>
    exact aux (by omega) (by omega) h

/-- W omits the extra 1-X factor. -/
theorem denom_mult (a k : ℕ) (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ (denom a k) = W a k d + (if d ∣ 1 then 1 else 0) := by
  have hQ : Q ℂ a * Q ℂ k ≠ 0 := mul_ne_zero (Q_ne_zero a) (Q_ne_zero k)
  have h₀ := mul_ne_zero hQ (factor_ne_zero (show 0 < 1 by decide))
  have h₁ := mul_ne_zero h₀ (factor_ne_zero (show 0 < a + 2 by omega))
  have h₂ := mul_ne_zero h₁ (factor_ne_zero (show 0 < k + 2 by omega))
  rw [denom, rootMultiplicity_mul (denom_ne_zero a k), rootMultiplicity_mul h₂,
    rootMultiplicity_mul h₁, rootMultiplicity_mul h₀, rootMultiplicity_mul hQ,
    Q_mult hd hζ, Q_mult hd hζ, factor_mult hd hζ (show 0 < 1 by decide),
    factor_mult hd hζ (show 0 < a + 2 by omega), factor_mult hd hζ (show 0 < k + 2 by omega),
    factor_mult hd hζ (length_pos a k), W]
  omega

theorem pole_iff (a k : ℕ) (hd : 1 < d) (hζ : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ (factor ℂ (S a k)) < rootMultiplicity ζ (denom a k) ↔
      (if d ∣ S a k then 1 else 0) < W a k d := by
  have hd₀ : 0 < d := by omega
  rw [denom_mult a k hd₀ hζ, factor_mult hd₀ hζ (sum_pos a k),
    ite_eq_right (Nat.not_dvd_of_pos_of_lt (by decide) hd), Nat.add_zero]

private theorem mult_bound (a k d : ℕ) : W a k d ≤ S a k - 1 := by
  have ha := Nat.div_le_self a d
  have hk := Nat.div_le_self k d
  unfold W S
  split <;> split <;> split <;> omega

private theorem clears_roots (a k r : ℕ) (ht : 0 < t) :
    denom a k ∣ factor ℂ (S a k) * factor ℂ t ^ r ↔
      ∀ ζ : ℂ, rootMultiplicity ζ (denom a k) ≤
        rootMultiplicity ζ (factor ℂ (S a k)) + rootMultiplicity ζ (factor ℂ t ^ r) := by
  classical
  have hne := mul_ne_zero (factor_ne_zero (K := ℂ) (sum_pos a k))
    (pow_ne_zero r (factor_ne_zero ht))
  rw [(denom_splits a k).dvd_iff_roots_le_roots (denom_ne_zero a k) hne, Multiset.le_iff_count]
  simp only [count_roots, rootMultiplicity_mul hne]

private theorem at_one (a k r : ℕ) (ht : 0 < t) (hζ : IsPrimitiveRoot ζ 1) :
    rootMultiplicity ζ (denom a k) ≤
      rootMultiplicity ζ (factor ℂ (S a k)) + rootMultiplicity ζ (factor ℂ t ^ r) ↔
      S a k - 1 ≤ r := by
  rw [denom_mult a k (by decide) hζ, factor_mult (by decide) hζ (sum_pos a k),
    factor_pow_mult (by decide) hζ ht]
  simp only [W, one_dvd, ite_true, Nat.div_one, S]
  omega

/-- The exact clearing exponent and the condition on nontrivial orders.
This includes t = 1, with the positivity of t as the only restriction. -/
theorem clears_iff (a k r : ℕ) (ht : 0 < t) :
    denom a k ∣ factor ℂ (S a k) * factor ℂ t ^ r ↔
      S a k - 1 ≤ r ∧
      ∀ d, 1 < d → (if d ∣ S a k then 1 else 0) < W a k d → d ∣ t := by
  rw [clears_roots a k r ht]
  constructor
  · intro h
    have h₁ := Complex.isPrimitiveRoot_exp 1 (by decide)
    refine ⟨(at_one a k r ht h₁).mp (h _), ?_⟩
    intro d hd hp
    have hd₀ : 0 < d := by omega
    have hζ := Complex.isPrimitiveRoot_exp d hd₀.ne'
    have hi := (pole_iff a k hd hζ).mpr hp
    have he := h (Complex.exp (2 * Real.pi * Complex.I / d))
    rw [factor_pow_mult hd₀ hζ ht] at he
    by_cases hdiv : d ∣ t
    · exact hdiv
    · rw [ite_eq_right hdiv, Nat.add_zero] at he
      exact False.elim (Nat.not_le_of_gt hi he)
  · rintro ⟨hr, ht'⟩ ζ
    by_cases hroot : IsRoot (denom a k) ζ
    · have hd₀ := (order_bounds hroot).1
      have hζ := IsPrimitiveRoot.orderOf ζ
      by_cases heq : orderOf ζ = 1
      · rw [heq] at hζ
        exact (at_one a k r ht hζ).mpr hr
      have hd : 1 < orderOf ζ := by omega
      by_cases hi : rootMultiplicity ζ (factor ℂ (S a k)) < rootMultiplicity ζ (denom a k)
      · have hdiv := ht' (orderOf ζ) hd ((pole_iff a k hd hζ).mp hi)
        rw [factor_pow_mult hd₀ hζ ht, ite_eq_left hdiv, denom_mult a k hd₀ hζ,
          ite_eq_right (Nat.not_dvd_of_pos_of_lt (by decide) hd), Nat.add_zero]
        exact Nat.le_trans (mult_bound a k _) (Nat.le_trans hr (Nat.le_add_left _ _))
      · exact Nat.le_trans (Nat.le_of_not_gt hi) (Nat.le_add_right _ _)
    · rw [rootMultiplicity_eq_zero hroot]
      exact Nat.zero_le _

/-- Full quasiperiod test for the coefficient sequence, starting at zero.
No large-arm assumption or upper bound on the orders is required. -/
theorem period_iff (hF : F * (denom a k : PowerSeries ℂ) =
    (factor ℂ (S a k) : PowerSeries ℂ)) :
    HasPeriod (seq F) t ↔ 0 < t ∧
      ∀ d, 1 < d → (if d ∣ S a k then 1 else 0) < W a k d → d ∣ t := by
  constructor
  · intro hp
    have ht := hp.1
    obtain ⟨r, hr⟩ := (hasPeriod_iff_clears hF ht (factor_ne_zero (sum_pos a k))
      (denom_ne_zero a k) (proper a k)).mp hp
    exact ⟨ht, ((clears_iff a k r ht).mp hr).2⟩
  · rintro ⟨ht, hw⟩
    apply (hasPeriod_iff_clears hF ht (factor_ne_zero (sum_pos a k))
      (denom_ne_zero a k) (proper a k)).mpr
    exact ⟨S a k - 1, (clears_iff a k _ ht).mpr ⟨Nat.le_refl _, hw⟩⟩

/-- A supported primitive root disappears exactly in the residue cases
of the arithmetic classification. The order-two correction is retained. -/
theorem missing_iff (a k : ℕ) (hd : 1 < d) (hζ : IsPrimitiveRoot ζ d) :
    0 < rootMultiplicity ζ (denom a k) ∧
      rootMultiplicity ζ (denom a k) ≤ rootMultiplicity ζ (factor ℂ (S a k)) ↔
      (S a k = 2*d ∧ 1 < (a+2)%d ∧ (a+2)%d < d-1) ∨
      (S a k = 3*d ∧ 2 < d ∧ ((a+2)%d = 1 ∨ (a+2)%d = d-1)) ∨
      (S a k = 8 ∧ d = 2 ∧ (a+2)%d = 1) := by
  have hd₀ : 0 < d := by omega
  rw [denom_mult a k hd₀ hζ, factor_mult hd₀ hζ (sum_pos a k),
    ite_eq_right (Nat.not_dvd_of_pos_of_lt (by decide) hd), Nat.add_zero,
    ← cancellation_cases a k hd]
  by_cases hs : d ∣ S a k
  · rw [ite_eq_left hs]
    omega
  · rw [ite_eq_right hs]
    omega

/-- At every admissible step the first identically zero forward
difference has order S - 1. -/
theorem diff_iff (ht : 0 < t) (hF : F * (denom a k : PowerSeries ℂ) =
    (factor ℂ (S a k) : PowerSeries ℂ)) :
    (fwdDiff t)^[r] (seq F) = 0 ↔ S a k - 1 ≤ r ∧ HasPeriod (seq F) t := by
  have h : (fwdDiff t)^[r] (seq F) = 0 ↔ denom a k ∣ factor ℂ (S a k) * factor ℂ t ^ r :=
    ⟨diff_clears hF, clears_diff hF ht (factor_ne_zero (sum_pos a k))
      (denom_ne_zero a k) (proper a k)⟩
  rw [h, clears_iff a k r ht, period_iff hF, and_iff_right ht]

end

end PathPeriods.ExceptionalSeries
