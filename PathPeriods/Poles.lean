module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import PathPeriods.One
public import PathPeriods.Moments

@[expose] public section

open Polynomial
noncomputable section

/-!
Multiplicities at a primitive root in characteristic zero.
The comparison of denominator and numerator is made on polynomials,
so no choice of a reduced fraction is needed.
-/

namespace PathPeriods.Poles

variable {K : Type*} [Field K] {d : ℕ} {ζ : K}

/-- One factor of the product Q. -/
def factor (K : Type*) [Field K] (j : ℕ) : K[X] := 1 - X ^ j

/-- The first r factors, indexed from 1. -/
def Q (K : Type*) [Field K] (r : ℕ) : K[X] :=
  ∏ j ∈ Finset.range r, factor K (j + 1)

/-- The descending interval of ℓ factors ending at n. -/
def tail (K : Type*) [Field K] (n ℓ : ℕ) : K[X] :=
  ∏ j ∈ Finset.range ℓ, factor K (n - j)

/-- For three runs one takes m = b + c and n = a + m + 1. -/
def den (K : Type*) [Field K] (a m n c : ℕ) : K[X] :=
  Q K a * Q K m * tail K n (c + 1)

theorem factor_ne_zero {j : ℕ} (hj : 0 < j) : factor K j ≠ 0 := by
  unfold factor
  rw [sub_ne_zero, ne_comm, ← sub_ne_zero]
  simpa only [map_one] using X_pow_sub_C_ne_zero hj (1 : K)

theorem Q_ne_zero (r : ℕ) : Q K r ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun j _ => factor_ne_zero (Nat.succ_pos j)

theorem tail_ne_zero {n ℓ : ℕ} (h : ℓ ≤ n) : tail K n ℓ ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have := Finset.mem_range.mp hj
  exact factor_ne_zero (by omega)

theorem den_ne_zero {n c : ℕ} (a m : ℕ) (h : c < n) : den K a m n c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Q_ne_zero a) (Q_ne_zero m)) (tail_ne_zero h)

theorem factor_isRoot (hζ : IsPrimitiveRoot ζ d) (j : ℕ) :
    IsRoot (factor K j) ζ ↔ d ∣ j := by
  rw [IsRoot.def, factor, eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero, eq_comm,
    hζ.pow_eq_one_iff_dvd]

variable [CharZero K]

theorem factor_mult (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) {j : ℕ} (hj : 0 < j) :
    rootMultiplicity ζ (factor K j) = if d ∣ j then 1 else 0 := by
  by_cases h : d ∣ j
  · rw [ite_eq_left h]
    have hpos := (rootMultiplicity_pos (factor_ne_zero hj)).mpr ((factor_isRoot hζ j).mpr h)
    have hder : ¬ IsRoot (derivative (factor K j)) ζ := by
      rw [IsRoot.def, factor, derivative_sub, derivative_one, derivative_X_pow,
        eval_sub, eval_zero, eval_mul, eval_C, eval_pow, eval_X, zero_sub, neg_eq_zero]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hj.ne') (pow_ne_zero _ (hζ.ne_zero hd.ne'))
    have hle := rootMultiplicity_sub_one_le_derivative_rootMultiplicity (factor K j) ζ
    rw [rootMultiplicity_eq_zero hder] at hle
    omega
  · rw [ite_eq_right h]
    exact rootMultiplicity_eq_zero (fun hr => h ((factor_isRoot hζ j).mp hr))

theorem Q_mult (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) (r : ℕ) :
    rootMultiplicity ζ (Q K r) = r / d := by
  induction r with
  | zero =>
    rw [Nat.zero_div]
    apply rootMultiplicity_eq_zero
    simp [IsRoot.def, Q]
  | succ r ih =>
    have he : Q K (r + 1) = Q K r * factor K (r + 1) := Finset.prod_range_succ _ _
    rw [he, rootMultiplicity_mul (mul_ne_zero (Q_ne_zero r) (factor_ne_zero (Nat.succ_pos r))),
      ih, factor_mult hd hζ (Nat.succ_pos r), Nat.succ_div]

theorem tail_mult_add (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) {n ℓ : ℕ} (h : ℓ ≤ n) :
    rootMultiplicity ζ (tail K n ℓ) + (n - ℓ) / d = n / d := by
  induction ℓ with
  | zero =>
    have hzero : rootMultiplicity ζ (tail K n 0) = 0 := by
      apply rootMultiplicity_eq_zero
      simp [IsRoot.def, tail]
    rw [hzero, zero_add, Nat.sub_zero]
  | succ ℓ ih =>
    have he : tail K n (ℓ + 1) = tail K n ℓ * factor K (n - ℓ) :=
      Finset.prod_range_succ _ _
    have h' : ℓ ≤ n := by omega
    have hp : 0 < n - ℓ := by omega
    have hdiv : (n - ℓ) / d = (n - (ℓ + 1)) / d + if d ∣ n - ℓ then 1 else 0 := by
      have hh := Nat.succ_div (a := n - (ℓ + 1)) (b := d)
      rwa [show n - (ℓ + 1) + 1 = n - ℓ by omega] at hh
    rw [he, rootMultiplicity_mul (mul_ne_zero (tail_ne_zero h') (factor_ne_zero hp)),
      factor_mult hd hζ hp, add_assoc, add_comm (if d ∣ n - ℓ then 1 else 0),
      ← hdiv, ih h']

theorem tail_mult (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) {n ℓ : ℕ} (h : ℓ ≤ n) :
    rootMultiplicity ζ (tail K n ℓ) = n / d - (n - ℓ) / d := by
  exact Nat.eq_sub_of_add_eq (tail_mult_add hd hζ h)

theorem den_mult (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) {n c : ℕ}
    (a m : ℕ) (h : c < n) :
    rootMultiplicity ζ (den K a m n c) =
      a / d + m / d + (n / d - (n - (c + 1)) / d) := by
  rw [den, rootMultiplicity_mul (den_ne_zero a m h),
    rootMultiplicity_mul (mul_ne_zero (Q_ne_zero a) (Q_ne_zero m)),
    Q_mult hd hζ a, Q_mult hd hζ m, tail_mult hd hζ h]

/-- The two final factors have lengths n-1 and n when c = 1. -/
theorem one_den_mult (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) {n : ℕ} (hn : 4 ≤ n) :
    rootMultiplicity ζ (den K (n - 3) 2 n 1) = One.mult n d := by
  have h₁ := Nat.succ_div (a := n - 1) (b := d)
  have h₂ := Nat.succ_div (a := n - 2) (b := d)
  rw [show n - 1 + 1 = n by omega] at h₁
  rw [show n - 2 + 1 = n - 1 by omega] at h₂
  rw [den_mult hd hζ _ _ (by omega), One.mult, show (1 : ℕ) + 1 = 2 by rfl]
  omega

theorem one_pole_iff (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) {n : ℕ} (hn : 4 ≤ n) :
    rootMultiplicity ζ (factor K (n + 1)) < rootMultiplicity ζ (den K (n - 3) 2 n 1) ↔
      One.pole n d := by
  rw [one_den_mult hd hζ hn, factor_mult hd hζ (Nat.succ_pos n)]
  rfl

/-! Support and the common-denominator criterion. -/

omit [CharZero K] in
theorem den_root_iff (hζ : IsPrimitiveRoot ζ d) (a m n c : ℕ) :
    IsRoot (den K a m n c) ζ ↔
      ((∃ j, j < a ∧ d ∣ j + 1) ∨ (∃ j, j < m ∧ d ∣ j + 1)) ∨
      (∃ j, j ≤ c ∧ d ∣ n - j) := by
  simp only [den, IsRoot.def, eval_mul, mul_eq_zero]
  simp only [← IsRoot.def, Q, tail, isRoot_prod, Finset.mem_range,
    Nat.lt_succ_iff, factor_isRoot hζ]

omit [CharZero K] in
theorem den_order_bounds {a m n c : ℕ} (ha : a ≤ n) (hm : m ≤ n) (hc : c < n)
    (hr : IsRoot (den K a m n c) ζ) : 0 < orderOf ζ ∧ orderOf ζ ≤ n := by
  have h {j : ℕ} (hj : 0 < j) (hle : j ≤ n) (hdj : orderOf ζ ∣ j) :
      0 < orderOf ζ ∧ orderOf ζ ≤ n :=
    ⟨Nat.pos_of_dvd_of_pos hdj hj, Nat.le_trans (Nat.le_of_dvd hj hdj) hle⟩
  rw [den_root_iff (IsPrimitiveRoot.orderOf ζ)] at hr
  rcases hr with (⟨j, hj, hdiv⟩ | ⟨j, hj, hdiv⟩) | ⟨j, hj, hdiv⟩
  · exact h (by omega) (by omega) hdiv
  · exact h (by omega) (by omega) hdiv
  · exact h (by omega) (by omega) hdiv

omit [CharZero K] in
theorem den_support (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d)
    {a m n c : ℕ} (hc : c < n) :
    0 < rootMultiplicity ζ (den K a m n c) ↔
      d ≤ a ∨ d ≤ m ∨ (∃ j, j ≤ c ∧ d ∣ n - j) := by
  have h (r : ℕ) : (∃ j, j < r ∧ d ∣ j + 1) ↔ d ≤ r := by
    constructor
    · rintro ⟨j, hj, hdiv⟩
      exact Nat.le_trans (Nat.le_of_dvd (Nat.succ_pos j) hdiv) hj
    · intro hr
      exact ⟨d - 1, by omega, by rw [Nat.sub_add_cancel hd]⟩
  rw [rootMultiplicity_pos (den_ne_zero a m hc), den_root_iff hζ, h, h, or_assoc]

/-- The primitive complex roots give a splitting of every factor. -/
theorem factor_splits {j : ℕ} (hj : 0 < j) : (factor ℂ j).Splits := by
  have hs := (X_pow_sub_one_splits (Complex.isPrimitiveRoot_exp j hj.ne')).neg
  simpa only [map_one, neg_sub, factor] using hs

theorem den_splits {a m n c : ℕ} (h : c < n) : (den ℂ a m n c).Splits := by
  have hQ (r : ℕ) : (Q ℂ r).Splits :=
    Splits.prod fun j _ => factor_splits (Nat.succ_pos j)
  apply ((hQ a).mul (hQ m)).mul
  apply Splits.prod
  intro j hj
  have := Finset.mem_range.mp hj
  exact factor_splits (by omega)

theorem factor_pow_mult (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) {t : ℕ}
    (ht : 0 < t) (k : ℕ) :
    rootMultiplicity ζ (factor K t ^ k) = if d ∣ t then k else 0 := by
  induction k with
  | zero =>
    rw [pow_zero, rootMultiplicity_eq_zero (by simp [IsRoot.def])]
    simp
  | succ k ih =>
    have h : factor K t ≠ 0 := factor_ne_zero ht
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k h) h),
      ih, factor_mult hd hζ ht]
    split <;> simp

/-- Multiplication by a power of 1-X^t clears the denominator exactly when
the root multiplicities suffice at all primitive roots of orders up to n. -/
theorem clears_iff {a m n c t k : ℕ} {P : ℂ[X]} (ha : a ≤ n) (hm : m ≤ n)
    (hc : c < n) (ht : 0 < t) (hP : P ≠ 0) :
    den ℂ a m n c ∣ P * factor ℂ t ^ k ↔
      ∀ (d : ℕ) (ζ : ℂ), 0 < d → d ≤ n → IsPrimitiveRoot ζ d →
        rootMultiplicity ζ (den ℂ a m n c) ≤ rootMultiplicity ζ P +
          (if d ∣ t then k else 0) := by
  classical
  have hne := mul_ne_zero hP (pow_ne_zero k (factor_ne_zero (K := ℂ) ht))
  have hdne : den ℂ a m n c ≠ 0 := den_ne_zero a m hc
  rw [(den_splits hc).dvd_iff_roots_le_roots hdne hne, Multiset.le_iff_count]
  simp only [count_roots, rootMultiplicity_mul hne]
  constructor
  · intro h d ζ hd _ hζ
    simpa only [factor_pow_mult hd hζ ht] using h ζ
  · intro h ζ
    by_cases hr : IsRoot (den ℂ a m n c) ζ
    · obtain ⟨hd, hle⟩ := den_order_bounds ha hm hc hr
      rw [factor_pow_mult hd (IsPrimitiveRoot.orderOf ζ) ht]
      exact h _ ζ hd hle (IsPrimitiveRoot.orderOf ζ)
    · rw [rootMultiplicity_eq_zero hr]
      exact Nat.zero_le _

/-- No a priori pole bound is needed for this version. -/
theorem exists_clearing_iff {a m n c t : ℕ} {P : ℂ[X]} (ha : a ≤ n) (hm : m ≤ n)
    (hc : c < n) (ht : 0 < t) (hP : P ≠ 0) :
    (∃ k : ℕ, den ℂ a m n c ∣ P * factor ℂ t ^ k) ↔
      ∀ (d : ℕ) (ζ : ℂ), 0 < d → d ≤ n → IsPrimitiveRoot ζ d →
        rootMultiplicity ζ P < rootMultiplicity ζ (den ℂ a m n c) → d ∣ t := by
  constructor
  · rintro ⟨k, h⟩ d ζ hd hle hζ hlt
    have hmul := (clears_iff ha hm hc ht hP).mp h d ζ hd hle hζ
    by_cases hdiv : d ∣ t
    · exact hdiv
    · rw [ite_eq_right hdiv, add_zero] at hmul
      exact False.elim (Nat.not_le_of_gt hlt hmul)
  · intro h
    let B := den ℂ a m n c
    refine ⟨B.natDegree, (clears_iff ha hm hc ht hP).mpr ?_⟩
    intro d ζ hd hle hζ
    by_cases hlt : rootMultiplicity ζ P < rootMultiplicity ζ B
    · rw [ite_eq_left (h d ζ hd hle hζ hlt)]
      apply Nat.le_trans _ (Nat.le_add_left _ _)
      classical
      rw [← count_roots]
      exact Nat.le_trans (Multiset.count_le_card ζ B.roots) (card_roots' B)
    · exact Nat.le_trans (Nat.le_of_not_gt hlt) (Nat.le_add_right _ _)

/-- The arithmetic period T divides precisely the positive exponents t
for which the special fraction admits a denominator (1-X^t)^k. -/
theorem one_T_iff {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t) :
    One.T n ∣ t ↔
      ∃ k : ℕ, den ℂ (n - 3) 2 n 1 ∣ factor ℂ (n + 1) * factor ℂ t ^ k := by
  rw [exists_clearing_iff (by omega) (by omega) (by omega) ht
    (factor_ne_zero (Nat.succ_pos n)), One.T_dvd_iff]
  constructor
  · intro h d ζ hd hle hζ hp
    exact h d hd hle ((one_pole_iff hd hζ hn).mp hp)
  · intro h d hd hle hp
    have hζ := Complex.isPrimitiveRoot_exp d hd.ne'
    exact h d _ hd hle hζ ((one_pole_iff hd hζ hn).mpr hp)

/-- The order at 1 forces k ≥ n. That exponent simultaneously suffices
at every other root for any admissible t. -/
theorem one_sharp {n t k : ℕ} (hn : 4 ≤ n) (ht : 0 < t) :
    den ℂ (n - 3) 2 n 1 ∣ factor ℂ (n + 1) * factor ℂ t ^ k ↔
      n ≤ k ∧ One.T n ∣ t := by
  have hh := clears_iff (k := k) (n := n) (a := n - 3) (m := 2) (c := 1)
    (by omega) (by omega) (by omega) ht (factor_ne_zero (Nat.succ_pos n))
  constructor
  · intro h
    refine ⟨?_, (one_T_iff hn ht).mpr ⟨k, h⟩⟩
    have hζ := Complex.isPrimitiveRoot_exp 1 (by decide)
    have h₁ := hh.mp h 1 _ (by decide) (by omega) hζ
    rw [one_den_mult (by decide) hζ hn, factor_mult (by decide) hζ (Nat.succ_pos n),
      One.mult] at h₁
    simp only [one_dvd, ite_true, Nat.div_one] at h₁
    omega
  · rintro ⟨hk, hp⟩
    apply hh.mpr
    intro d ζ hd hle hζ
    by_cases hdvd : d ∣ t
    · rw [ite_eq_left hdvd, one_den_mult hd hζ hn,
        factor_mult hd hζ (Nat.succ_pos n), One.mult]
      by_cases he : d = 1
      · subst d
        simp only [one_dvd, ite_true, Nat.div_one]
        omega
      · have h₁ := Nat.div_le_self (n - 3) d
        have h₂ := (Nat.div_lt_iff_lt_mul hd).mpr (show 2 < 2 * d by omega)
        split <;> split <;> split <;> omega
    · rw [ite_eq_right hdvd, add_zero]
      apply Nat.le_of_not_gt
      intro hlt
      exact hdvd (One.T_dvd_iff.mp hp d hd hle ((one_pole_iff hd hζ hn).mp hlt))

/-- The pole test for a finite numerator with possibly repeated exponents. -/
theorem pole_iff_moment {ι : Type*} (s : Finset ι) (w : ι → K) (e : ι → ℕ)
    (hP : (∑ i ∈ s, C (w i) * X ^ e i) ≠ 0)
    (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) {a m n c : ℕ} (hc : c < n) :
    rootMultiplicity ζ (∑ i ∈ s, C (w i) * X ^ e i) <
      rootMultiplicity ζ (den K a m n c) ↔
    ∃ k < a / d + m / d + (n / d - (n - (c + 1)) / d),
      (∑ i ∈ s, w i * (e i : K) ^ k * ζ ^ e i) ≠ 0 := by
  rw [den_mult hd hζ a m hc, ← not_le,
    Moments.multiplicity_iff_moments s w e (hζ.ne_zero hd.ne') hP]
  simp only [not_forall, exists_prop, ne_eq]

/-- A common denominator (1-X^t)^r exists exactly when every witnessed
order in the moment test divides t. -/
theorem clearing_iff_moments {ι : Type*} (s : Finset ι) (w : ι → ℂ) (e : ι → ℕ)
    {a m n c t : ℕ} (ha : a ≤ n) (hm : m ≤ n) (hc : c < n) (ht : 0 < t)
    (hP : (∑ i ∈ s, C (w i) * X ^ e i) ≠ 0) :
    (∃ r : ℕ, den ℂ a m n c ∣ (∑ i ∈ s, C (w i) * X ^ e i) * factor ℂ t ^ r) ↔
      ∀ (d : ℕ) (ζ : ℂ), 0 < d → d ≤ n → IsPrimitiveRoot ζ d →
        (∃ k < a / d + m / d + (n / d - (n - (c + 1)) / d),
          (∑ i ∈ s, w i * (e i : ℂ) ^ k * ζ ^ e i) ≠ 0) → d ∣ t := by
  rw [exists_clearing_iff ha hm hc ht hP]
  constructor
  · intro h d ζ hd hle hζ hw
    exact h d ζ hd hle hζ ((pole_iff_moment s w e hP hd hζ hc).mpr hw)
  · intro h d ζ hd hle hζ hp
    exact h d ζ hd hle hζ ((pole_iff_moment s w e hP hd hζ hc).mp hp)

end PathPeriods.Poles
