module

public import PathPeriods.Poles
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Residue polynomials, finite differences and power series.
All coefficient identities start at zero.
-/

namespace PathPeriods.Quasi

open Polynomial Poles

noncomputable section

variable {t k : ℕ} {A B : ℂ[X]} {F : PowerSeries ℂ}

/-- The j-th coefficient of a formal power series. -/
def seq (F : PowerSeries ℂ) (j : ℕ) : ℂ := PowerSeries.coeff j F

/-- Residue r is parametrized as r+j*t, with j starting at zero. -/
def HasPeriod (f : ℕ → ℂ) (t : ℕ) : Prop :=
  0 < t ∧ ∃ p : ℕ → ℂ[X], ∀ r < t, ∀ j : ℕ, f (r + j * t) = eval (j : ℂ) (p r)

theorem coeff_diff (F : PowerSeries ℂ) (t k n : ℕ) :
    PowerSeries.coeff (n + k * t) (F * ((factor ℂ t ^ k : ℂ[X]) : PowerSeries ℂ)) =
      (fwdDiff t)^[k] (seq F) n := by
  induction k generalizing n with
  | zero => simp [seq]
  | succ k ih =>
    have hf : (Poles.factor ℂ t : PowerSeries ℂ) = 1 - PowerSeries.X ^ t := by
      rw [Poles.factor, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
    rw [pow_succ, Polynomial.coe_mul, ← mul_assoc, hf, mul_sub, mul_one, map_sub,
      Nat.succ_mul, ← Nat.add_assoc, PowerSeries.coeff_mul_X_pow,
      Nat.add_right_comm, Function.iterate_succ_apply']
    exact congrArg₂ (· - ·) (ih (n+t)) (ih n)

private theorem finite_series (H : PowerSeries ℂ) (m : ℕ)
    (h : ∀ n, PowerSeries.coeff (n + m) H = 0) :
    ∃ C : ℂ[X], (C : PowerSeries ℂ) = H := by
  refine ⟨∑ j ∈ Finset.range m, monomial j (PowerSeries.coeff j H), ?_⟩
  apply PowerSeries.ext
  intro n
  rw [coeff_coe, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · next hn =>
      have he := h (n - m)
      rw [Nat.sub_add_cancel (by omega)] at he
      exact he.symm

theorem diff_clears (hF : F * (B : PowerSeries ℂ) = (A : PowerSeries ℂ))
    (hd : (fwdDiff t)^[k] (seq F) = 0) : B ∣ A * factor ℂ t ^ k := by
  obtain ⟨C, hC⟩ := finite_series (F * ((factor ℂ t ^ k : ℂ[X]) : PowerSeries ℂ))
    (k * t) (fun n => by rw [coeff_diff, hd]; rfl)
  refine ⟨C, Polynomial.coe_injective ℂ ?_⟩
  rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hF, hC, ← mul_assoc, mul_comm F]

theorem factor_degree (ht : 0 < t) : (factor ℂ t).natDegree = t := by
  unfold Poles.factor
  rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow]
  rwa [natDegree_one, natDegree_X_pow]

theorem clears_diff (hF : F * (B : PowerSeries ℂ) = (A : PowerSeries ℂ))
    (ht : 0 < t) (hA : A ≠ 0) (hB : B ≠ 0) (hdeg : A.natDegree < B.natDegree)
    (h : B ∣ A * factor ℂ t ^ k) : (fwdDiff t)^[k] (seq F) = 0 := by
  obtain ⟨C, hC⟩ := h
  have hp := pow_ne_zero k (factor_ne_zero (K := ℂ) ht)
  have hne : C ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hC
    exact mul_ne_zero hA hp hC
  have he := congrArg natDegree hC
  rw [natDegree_mul hA hp, natDegree_pow, factor_degree ht, natDegree_mul hB hne] at he
  have heq : F * ((factor ℂ t ^ k : ℂ[X]) : PowerSeries ℂ) = (C : PowerSeries ℂ) := by
    apply mul_left_cancel₀ (show (B : PowerSeries ℂ) ≠ 0 from
      fun h' => hB (Polynomial.coe_eq_zero_iff.mp h'))
    rw [← mul_assoc, mul_comm _ F, hF, ← Polynomial.coe_mul, hC, Polynomial.coe_mul]
  funext n
  rw [← coeff_diff, heq, coeff_coe]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

private def choosePoly : ℕ → ℂ[X]
  | 0 => 1
  | k+1 => choosePoly k * (X - C (k : ℂ)) * C (((k + 1 : ℕ) : ℂ)⁻¹)

private theorem choose_eval (n k : ℕ) :
    eval (n : ℂ) (choosePoly k) = (n.choose k : ℂ) := by
  induction k with
  | zero => simp [choosePoly]
  | succ k ih =>
    rw [choosePoly, eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C, ih]
    by_cases h : k ≤ n
    · rw [← Nat.cast_sub h, ← Nat.cast_mul, ← Nat.choose_succ_right_eq, Nat.cast_mul,
        mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
    · rw [Nat.choose_eq_zero_of_lt (show n < k by omega),
        Nat.choose_eq_zero_of_lt (show n < k + 1 by omega)]
      simp

theorem of_diff {f : ℕ → ℂ} (ht : 0 < t) (hd : (fwdDiff t)^[k] f = 0) :
    HasPeriod f t := by
  refine ⟨ht, fun r => ∑ i ∈ Finset.range k,
    choosePoly i * C ((fwdDiff t)^[i] f r), ?_⟩
  intro r _ j
  have he := shift_eq_sum_fwdDiff_iter t f j r
  rw [nsmul_eq_mul, Nat.cast_id] at he
  rw [he, eval_finsetSum]
  apply Finset.sum_congr_of_eq_on_inter
  · intro i _ hi
    have hle : k ≤ i := by
      rw [Finset.mem_range] at hi
      omega
    have hzero : (fwdDiff t)^[i] f = 0 := by
      rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hd]
      generalize i - k = v
      induction v with
      | zero => rfl
      | succ v ih =>
        rw [Function.iterate_succ_apply', ih]
        funext x
        simp [fwdDiff]
    rw [hzero, Pi.zero_apply, smul_zero]
  · intro i _ hi
    rw [Finset.mem_range] at hi
    rw [eval_mul, choose_eval, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · intro i _ _
    rw [eval_mul, eval_C, choose_eval, nsmul_eq_mul]

private theorem along {f : ℕ → ℂ} {r : ℕ} {p : ℂ[X]}
    (h : ∀ j : ℕ, f (r + j * t) = eval (j : ℂ) p) (k j : ℕ) :
    (fwdDiff t)^[k] f (r + j * t) =
      (fwdDiff (1 : ℂ))^[k] (fun x => eval x p) (j : ℂ) := by
  induction k generalizing j with
  | zero => exact h j
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change (fwdDiff t)^[k] f (r + j * t + t) - (fwdDiff t)^[k] f (r + j * t) =
      (fwdDiff (1 : ℂ))^[k] (fun x => eval x p) ((j : ℂ) + 1) -
      (fwdDiff (1 : ℂ))^[k] (fun x => eval x p) (j : ℂ)
    rw [Nat.add_assoc, ← Nat.succ_mul, ih, ih, Nat.cast_succ]

theorem hasPeriod_iff_diff {f : ℕ → ℂ} (ht : 0 < t) :
    HasPeriod f t ↔ ∃ k : ℕ, (fwdDiff t)^[k] f = 0 := by
  constructor
  · rintro ⟨_, p, h⟩
    let k := (Finset.range t).sup (fun r => (p r).natDegree) + 1
    refine ⟨k, ?_⟩
    funext n
    have hr := Nat.mod_lt n ht
    have hdeg : (p (n % t)).natDegree < k :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun r => (p r).natDegree)
        (Finset.mem_range.mpr hr))
    have he := along (h (n % t) hr) k (n / t)
    rw [Nat.mul_comm (n / t), Nat.mod_add_div, fwdDiff_iter_eq_zero_of_degree_lt hdeg] at he
    exact he
  · rintro ⟨k, hk⟩
    exact of_diff ht hk

/-- The exact criterion for a proper rational series, with no exceptional prefix. -/
theorem hasPeriod_iff_clears (hF : F * (B : PowerSeries ℂ) = (A : PowerSeries ℂ))
    (ht : 0 < t) (hA : A ≠ 0) (hB : B ≠ 0) (hdeg : A.natDegree < B.natDegree) :
    HasPeriod (seq F) t ↔ ∃ k : ℕ, B ∣ A * factor ℂ t ^ k := by
  rw [hasPeriod_iff_diff ht]
  exact exists_congr fun _ => ⟨diff_clears hF, clears_diff hF ht hA hB hdeg⟩

/-- The progression parametrization is equivalent to polynomial constituents
in the original variable, indexed by the least nonnegative residue. -/
theorem residue_iff {f : ℕ → ℂ} (ht : 0 < t) :
    HasPeriod f t ↔ ∃ P : ℕ → ℂ[X], ∀ n : ℕ, f n = eval (n : ℂ) (P (n % t)) := by
  constructor
  · rintro ⟨_, p, h⟩
    refine ⟨fun r => (p r).comp ((X - C (r : ℂ)) * C ((t : ℂ)⁻¹)), ?_⟩
    intro n
    have hh := h (n % t) (Nat.mod_lt n ht) (n / t)
    rw [Nat.mul_comm (n / t), Nat.mod_add_div] at hh
    rw [hh, eval_comp, eval_mul, eval_sub, eval_C, eval_C, eval_X]
    have he : (n : ℂ) - (↑(n % t) : ℂ) = (↑(n / t) : ℂ) * (t : ℂ) := by
      rw [sub_eq_iff_eq_add, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod']
    rw [he, mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr ht.ne')]
  · rintro ⟨P, h⟩
    refine ⟨ht, fun r => (P r).comp (C (r : ℂ) + X * C (t : ℂ)), ?_⟩
    intro r hr j
    rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, eval_comp, eval_add,
      eval_mul, eval_C, eval_X, eval_C, Nat.cast_add, Nat.cast_mul]

/-- Moment classification for any nonzero proper numerator in the three-run
denominator. A repeated monomial in the finite sum is permitted. -/
theorem hasPeriod_iff_moments {ι : Type*} (s : Finset ι) (w : ι → ℂ) (e : ι → ℕ)
    {a m n c : ℕ} (ha : a ≤ n) (hm : m ≤ n) (hc : c < n) (ht : 0 < t)
    (hA : A ≠ 0) (he : A = ∑ i ∈ s, C (w i) * X ^ e i)
    (hdeg : A.natDegree < (den ℂ a m n c).natDegree)
    (hF : F * (den ℂ a m n c : PowerSeries ℂ) = (A : PowerSeries ℂ)) :
    HasPeriod (seq F) t ↔ ∀ (d : ℕ) (ζ : ℂ), 0 < d → d ≤ n → IsPrimitiveRoot ζ d →
        (∃ k < a / d + m / d + (n / d - (n - (c + 1)) / d),
          (∑ i ∈ s, w i * (e i : ℂ) ^ k * ζ ^ e i) ≠ 0) → d ∣ t := by
  subst A
  exact (hasPeriod_iff_clears hF ht hA (den_ne_zero a m hc) hdeg).trans
    (clearing_iff_moments s w e ha hm hc ht hA)

theorem one_proper {n : ℕ} (hn : 4 ≤ n) :
    (factor ℂ (n + 1)).natDegree < (den ℂ (n - 3) 2 n 1).natDegree := by
  have htail : tail ℂ n (1 + 1) = factor ℂ n * factor ℂ (n - 1) := by
    rw [tail, Finset.prod_range_succ]
    simp
  rw [factor_degree (by omega), den, natDegree_mul
    (mul_ne_zero (Q_ne_zero _) (Q_ne_zero _)) (tail_ne_zero (by omega)), htail,
    natDegree_mul (factor_ne_zero (by omega)) (factor_ne_zero (by omega)),
    factor_degree (by omega), factor_degree (by omega)]
  omega

theorem one_period_iff {n : ℕ} (hn : 4 ≤ n) (ht : 0 < t)
    (hF : F * (den ℂ (n - 3) 2 n 1 : PowerSeries ℂ) =
      (factor ℂ (n + 1) : PowerSeries ℂ)) :
    HasPeriod (seq F) t ↔ One.T n ∣ t := by
  exact (hasPeriod_iff_clears hF ht (factor_ne_zero (Nat.succ_pos n))
    (den_ne_zero _ _ (by omega)) (one_proper hn)).trans (one_T_iff hn ht).symm

/-- The arithmetic lcm is the least positive quasiperiod. -/
theorem one_minimal {n : ℕ} (hn : 4 ≤ n)
    (hF : F * (den ℂ (n - 3) 2 n 1 : PowerSeries ℂ) =
      (factor ℂ (n + 1) : PowerSeries ℂ)) :
    HasPeriod (seq F) (One.T n) ∧ ∀ t, HasPeriod (seq F) t → One.T n ≤ t := by
  refine ⟨(one_period_iff hn (One.T_pos n) hF).mpr (Nat.dvd_refl _), ?_⟩
  intro t ht
  exact Nat.le_of_dvd ht.1 ((one_period_iff hn ht.1 hF).mp ht)

theorem chain_numerator {n : ℕ} (hn : 4 ≤ n) :
    factor ℂ n * factor ℂ (n - 1) - X ^ (n - 2) * Q ℂ 2 =
      factor ℂ (n + 1) * factor ℂ (n - 2) := by
  have hQ : Q ℂ 2 = factor ℂ 1 * factor ℂ 2 := by
    rw [Q, Finset.prod_range_succ]
    simp
  rw [hQ]
  obtain ⟨b, hb⟩ : ∃ b : ℕ, n = b + 2 := ⟨n - 2, by omega⟩
  rw [hb, show b + 2 - 1 = b + 1 by omega, Nat.add_sub_cancel]
  simp only [Poles.factor, pow_succ]
  ring

theorem chain_denominator {n : ℕ} (hn : 4 ≤ n) :
    Q ℂ n * Q ℂ 2 = den ℂ (n - 3) 2 n 1 * factor ℂ (n - 2) := by
  have htail : tail ℂ n (1 + 1) = factor ℂ n * factor ℂ (n - 1) := by
    rw [tail, Finset.prod_range_succ]
    simp
  have hQ (j : ℕ) : Q ℂ (j + 1) = Q ℂ j * factor ℂ (j + 1) :=
    Finset.prod_range_succ _ _
  rw [den, htail]
  obtain ⟨b, hb⟩ : ∃ b : ℕ, n = b + 3 := ⟨n - 3, by omega⟩
  rw [hb, show b + 3 - 1 = b + 2 by omega, show b + 3 - 2 = b + 1 by omega,
    Nat.add_sub_cancel, hQ (b+2), hQ (b+1), hQ b]
  ring

theorem cancel_chains {n : ℕ} (hn : 4 ≤ n)
    (hF : F * (Q ℂ n : PowerSeries ℂ) * (Q ℂ 2 : PowerSeries ℂ) =
      ((factor ℂ n * factor ℂ (n - 1) - X ^ (n - 2) * Q ℂ 2 : ℂ[X]) : PowerSeries ℂ)) :
    F * (den ℂ (n - 3) 2 n 1 : PowerSeries ℂ) =
      (factor ℂ (n + 1) : PowerSeries ℂ) := by
  rw [mul_assoc, ← Polynomial.coe_mul, chain_denominator hn, chain_numerator hn,
    Polynomial.coe_mul, Polynomial.coe_mul, ← mul_assoc] at hF
  have hne : (factor ℂ (n - 2) : PowerSeries ℂ) ≠ 0 :=
    fun h => factor_ne_zero (by omega) (Polynomial.coe_eq_zero_iff.mp h)
  exact mul_right_cancel₀ hne hF

/-- End-to-end algebraic criterion from the two-chain inclusion-exclusion identity. -/
theorem one_from_chains {n : ℕ} (hn : 4 ≤ n) (ht : 0 < t)
    (hF : F * (Q ℂ n : PowerSeries ℂ) * (Q ℂ 2 : PowerSeries ℂ) =
      ((factor ℂ n * factor ℂ (n - 1) - X ^ (n - 2) * Q ℂ 2 : ℂ[X]) : PowerSeries ℂ)) :
    HasPeriod (seq F) t ↔ One.T n ∣ t :=
  one_period_iff hn ht (cancel_chains hn hF)

end

end PathPeriods.Quasi
