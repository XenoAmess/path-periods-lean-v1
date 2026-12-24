module

public import Mathlib.Data.Nat.Factorization.Basic
public import PathPeriods.One
public import PathPeriods.Exceptional

@[expose] public section

namespace PathPeriods.ExceptionalPeriod

open PathPeriods.Exceptional

/-!
Lcms for the all-length exceptional family. The shortened period is the
lcm of the surviving orders. The argument allows several cancelled orders
and proves that at most one of them is a prime power.
-/

def Pole (a k d : ℕ) : Prop :=
  (if d ∣ S a k then 1 else 0) < W a k d

def Lost (a k d : ℕ) : Prop :=
  1 < d ∧ d ∣ S a k ∧ W a k d = 1

def D (a k : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (0 < W a k d)) (S a k - 1)

def T (a k : ℕ) : ℕ :=
  One.foldLcm (fun d => decide ((if d ∣ S a k then 1 else 0) < W a k d)) (S a k - 1)

variable {a k d e p q i j t : ℕ}

theorem D_pos (a k : ℕ) : 0 < D a k := One.fold_pos _ _

theorem T_pos (a k : ℕ) : 0 < T a k := One.fold_pos _ _

theorem pole_one (a k : ℕ) : Pole a k 1 := by
  simp [Pole, W]

theorem Pole.support (h : Pole a k d) : 0 < W a k d :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) h

theorem lost_iff (hd : 0 < d) :
    Lost a k d ↔ 0 < W a k d ∧ ¬ Pole a k d := by
  by_cases he : d = 1
  · subst d
    simp [Lost, pole_one]
  · have h₁ : 1 < d := by omega
    unfold Lost Pole
    split <;> omega

theorem support_iff (hd : 0 < d) :
    0 < W a k d ↔ d ≤ a ∨ d ≤ k ∨ d ∣ a+2 ∨ d ∣ k+2 ∨ d ∣ S a k - 1 := by
  have h (n : ℕ) : 0 < n/d ↔ d ≤ n := by
    change 1 ≤ n/d ↔ d ≤ n
    rw [Nat.le_div_iff_mul_le hd, Nat.one_mul]
  have ha := Nat.zero_le (a/d)
  have hk := Nat.zero_le (k/d)
  rw [W, ← h a, ← h k]
  split <;> split <;> split <;> omega

theorem support_le (hd : 0 < d) (h : 0 < W a k d) : d ≤ S a k - 1 := by
  rw [support_iff hd] at h
  unfold S at *
  rcases h with h | h | h | h | h
  · omega
  · omega
  · have := Nat.le_of_dvd (by omega) h
    omega
  · have := Nat.le_of_dvd (by omega) h
    omega
  · exact Nat.le_of_dvd (by omega) h

theorem D_dvd_iff : D a k ∣ t ↔ ∀ d, 0 < d → 0 < W a k d → d ∣ t := by
  simp only [D, One.fold_dvd_iff, decide_eq_true_eq]
  exact ⟨fun h d hd hw => h d hd (support_le hd hw) hw,
    fun h d hd _ hw => h d hd hw⟩

theorem T_dvd_iff : T a k ∣ t ↔ ∀ d, 0 < d → Pole a k d → d ∣ t := by
  simp only [T, One.fold_dvd_iff, decide_eq_true_eq]
  exact ⟨fun h d hd hp => h d hd (support_le hd hp.support) hp,
    fun h d hd _ hp => h d hd hp⟩

/-- Order one imposes no restriction on a period. -/
theorem T_dvd_iff_gt_one : T a k ∣ t ↔
    ∀ d, 1 < d → (if d ∣ S a k then 1 else 0) < W a k d → d ∣ t := by
  rw [T_dvd_iff]
  constructor
  · exact fun h d hd hp => h d (by omega) hp
  · intro h d hd hp
    by_cases he : d = 1
    · rw [he]; exact Nat.one_dvd _
    · exact h d (by omega) hp

theorem T_dvd_D (a k : ℕ) : T a k ∣ D a k :=
  T_dvd_iff.mpr fun d hd hp =>
    D_dvd_iff.mp (Nat.dvd_refl _) d hd hp.support

/-- The five blocks of denominator weights, omitting repetitions of 1. -/
theorem D_dvd_weights :
    D a k ∣ t ↔ (∀ d, 0 < d → d ≤ a ∨ d ≤ k → d ∣ t) ∧
      a+2 ∣ t ∧ k+2 ∣ t ∧ S a k - 1 ∣ t := by
  rw [D_dvd_iff]
  constructor
  · intro h
    have hn : 0 < S a k - 1 := by unfold S; omega
    refine ⟨?_, h _ (by omega : 0 < a+2) ((support_iff (by omega)).mpr ?_),
      h _ (by omega : 0 < k+2) ((support_iff (by omega)).mpr ?_),
      h _ hn ((support_iff hn).mpr ?_)⟩
    · intro d hd hdk
      apply h d hd
      rw [support_iff hd]
      omega
    · exact .inr (.inr (.inl (Nat.dvd_refl _)))
    · exact .inr (.inr (.inr (.inl (Nat.dvd_refl _))))
    · exact .inr (.inr (.inr (.inr (Nat.dvd_refl _))))
  · rintro ⟨h,ha,hk,hn⟩ d hd hw
    rcases (support_iff hd).mp hw with hw | hw | hw | hw | hw
    · exact h d hd (.inl hw)
    · exact h d hd (.inr hw)
    · exact Nat.dvd_trans hw ha
    · exact Nat.dvd_trans hw hk
    · exact Nat.dvd_trans hw hn

/-- Exactly the cancelled prime powers are missing from the lcm. -/
theorem power_loss_iff (hp : Nat.Prime p) (hi : 0 < i) :
    p^i ∣ D a k ∧ ¬ p^i ∣ T a k ↔ Lost a k (p^i) := by
  have hpi := Nat.one_lt_pow (Nat.ne_of_gt hi) hp.one_lt
  have hpos : 0 < p^i := by omega
  constructor
  · rintro ⟨hd, ht⟩
    unfold D at hd
    obtain ⟨e, he, _, hw, hdiv⟩ := One.power_fold (Nat.prime_def.mp hp) hi hd
    rw [decide_eq_true_eq] at hw
    have hl : Lost a k e := (lost_iff he).mpr ⟨hw, fun h =>
      ht (Nat.dvd_trans hdiv (T_dvd_iff.mp (Nat.dvd_refl _) e he h))⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_dvd he hdiv) with hlt | heq
    · have hmul := proper_divisor hl.1 hl.2 hpi hdiv hlt
      have hpol : Pole a k (p^i) := by unfold Pole; split <;> omega
      exact False.elim (ht (T_dvd_iff.mp (Nat.dvd_refl _) _ hpos hpol))
    · exact heq.symm ▸ hl
  · intro hl
    obtain ⟨hw,hn⟩ := (lost_iff hpos).mp hl
    refine ⟨D_dvd_iff.mp (Nat.dvd_refl _) _ hpos hw, ?_⟩
    intro ht
    unfold T at ht
    obtain ⟨e, he, _, hpol, hdiv⟩ := One.power_fold (Nat.prime_def.mp hp) hi ht
    rw [decide_eq_true_eq] at hpol
    rcases Nat.lt_or_eq_of_le (Nat.le_of_dvd he hdiv) with hlt | heq
    · have hew := no_larger_multiple hl.1 hl.2 hdiv hlt
      exact Nat.ne_of_gt (Pole.support hpol) hew
    · exact hn (heq.symm ▸ hpol)

/-- Two distinct cancelled orders have a nontrivial common factor. -/
theorem Lost.not_coprime (hd : Lost a k d) (he : Lost a k e) (hlt : d < e) :
    ¬ Nat.Coprime d e := by
  intro h
  have hc := (cancellation_cases a k hd.1).mp hd.2
  have hc' := (cancellation_cases a k he.1).mp he.2
  have hS : S a k = 2*e := by omega
  have hdiv := hd.2.1
  rw [hS] at hdiv
  have hd₂ := Nat.le_of_dvd (by decide : 0 < 2) (h.dvd_of_dvd_mul_right hdiv)
  have h₁ := hd.1
  have h₂ : d = 2 := by omega
  have h₄ : e = 4 := by omega
  rw [h₂, h₄] at h
  exact (by decide : ¬ Nat.Coprime 2 4) h

private theorem Lost.equal_of_dvd (hd : Lost a k d) (he : Lost a k e) (h : d ∣ e) :
    d = e := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_dvd (Nat.lt_trans (by decide) he.1) h) with hlt | heq
  · have hzero := no_larger_multiple hd.1 hd.2 h hlt
    exact False.elim (Nat.zero_ne_one (hzero.symm.trans he.2.2))
  · exact heq

/-- At most one ordered pair of prime base and exponent can be lost.
The positivity of the exponents follows from the definition of Lost. -/
theorem power_unique (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hi : Lost a k (p^i)) (hj : Lost a k (q^j)) : p = q ∧ i = j := by
  have heq : p = q := by
    by_contra hne
    have hc := Nat.coprime_pow_primes i j hp hq hne
    rcases Nat.lt_trichotomy (p^i) (q^j) with hlt | he | hgt
    · exact hi.not_coprime hj hlt hc
    · rw [← he] at hc
      have h₁ := hi.1
      have h₂ : p^i = 1 := by simpa [Nat.Coprime] using hc
      omega
    · exact hj.not_coprime hi hgt hc.symm
  subst q
  refine ⟨rfl, (Nat.pow_right_inj hp.one_lt).mp ?_⟩
  rcases Nat.le_total i j with h | h
  · exact hi.equal_of_dvd hj (Nat.pow_dvd_pow p h)
  · exact (hj.equal_of_dvd hi (Nat.pow_dvd_pow p h)).symm

/-- Restoring the unique missing prime factor suffices to recover D. -/
theorem D_dvd_prime_mul (hp : Nat.Prime p) (hi : 0 < i) (hl : Lost a k (p^i)) :
    D a k ∣ p * T a k := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q j hq hd
  by_cases ht : q^j ∣ T a k
  · exact Nat.dvd_trans ht (Nat.dvd_mul_left _ _)
  have hj : 0 < j := by
    cases j with
    | zero => simp at ht
    | succ => omega
  have hl' := (power_loss_iff hq hj).mp ⟨hd, ht⟩
  obtain ⟨rfl, rfl⟩ := power_unique hp hq hl hl'
  cases i with
  | zero => omega
  | succ i =>
    rw [Nat.pow_succ']
    apply Nat.mul_dvd_mul_left
    by_cases hi' : i = 0
    · simp [hi']
    have hpow := Nat.pow_dvd_pow p (Nat.le_succ i)
    have hmult := proper_divisor hl.1 hl.2 (Nat.one_lt_pow hi' hp.one_lt)
      hpow (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self i))
    apply T_dvd_iff.mp (Nat.dvd_refl _) _ (Nat.pow_pos hp.pos)
    unfold Pole
    split <;> omega

/-- Exact multiplicative ratio for an omitted prime power. -/
theorem prime_ratio (hp : Nat.Prime p) (hi : 0 < i) (hl : Lost a k (p^i)) :
    D a k = p * T a k := by
  have hd := D_dvd_prime_mul hp hi hl
  obtain ⟨h₁,h₂⟩ := (power_loss_iff hp hi).mpr hl
  obtain ⟨r,hr⟩ := T_dvd_D a k
  rw [hr, Nat.mul_comm p, Nat.mul_dvd_mul_iff_left (T_pos _ _)] at hd
  rcases hp.eq_one_or_self_of_dvd _ hd with he | he
  · rw [hr, he, Nat.mul_one] at h₁
    exact False.elim (h₂ h₁)
  · rw [hr, he, Nat.mul_comm]

theorem equal_iff :
    D a k = T a k ↔ ¬ ∃ p i, Nat.Prime p ∧ 0 < i ∧ Lost a k (p^i) := by
  constructor
  · rintro he ⟨p,i,hp,hi,hl⟩
    obtain ⟨h₁,h₂⟩ := (power_loss_iff hp hi).mpr hl
    exact h₂ (he ▸ h₁)
  · intro hn
    refine Nat.dvd_antisymm ?_ (T_dvd_D a k)
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p i hp hdiv
    by_cases hi : 0 < i
    · by_contra h
      exact hn ⟨p, i, hp, hi, (power_loss_iff hp hi).mp ⟨hdiv, h⟩⟩
    · rw [show i = 0 by omega, Nat.pow_zero]
      exact Nat.one_dvd _

theorem collapse_iff :
    T a k < D a k ↔ ∃ p i, Nat.Prime p ∧ 0 < i ∧ Lost a k (p^i) := by
  constructor
  · intro h
    by_contra hn
    exact Nat.ne_of_lt h (equal_iff.mpr hn).symm
  · rintro ⟨p,i,hp,hi,hl⟩
    rw [prime_ratio hp hi hl]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (T_pos a k)

/-- A concrete ratio can be tested on the exponent of this prime alone. -/
theorem ratio_eq_prime_iff (hp : Nat.Prime p) :
    D a k / T a k = p ↔ ∃ i, 0 < i ∧ Lost a k (p^i) := by
  constructor
  · intro h
    have he : D a k = p * T a k := by
      rw [← h, Nat.div_mul_cancel (T_dvd_D _ _)]
    have hlt : T a k < D a k := by
      rw [he]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (T_pos a k)
    obtain ⟨q,i,hq,hi,hl⟩ := collapse_iff.mp hlt
    have heq := Nat.eq_of_mul_eq_mul_right (T_pos a k)
      (he.symm.trans (prime_ratio hq hi hl))
    exact ⟨i, hi, heq.symm ▸ hl⟩
  · rintro ⟨i,hi,hl⟩
    exact Nat.div_eq_of_eq_mul_left (T_pos _ _) (prime_ratio hp hi hl)

theorem ratio_eq_one_iff :
    D a k / T a k = 1 ↔ ¬ ∃ p i, Nat.Prime p ∧ 0 < i ∧ Lost a k (p^i) := by
  rw [← equal_iff]
  constructor
  · intro h
    have he := Nat.div_mul_cancel (T_dvd_D a k)
    rw [h, Nat.one_mul] at he
    exact he.symm
  · intro h
    exact Nat.div_eq_of_eq_mul_left (T_pos _ _) (by simpa using h)

/-- The prime power test written directly with the two boundary indicators. -/
theorem ratio_residues (hp : Nat.Prime p) :
    D a k / T a k = p ↔ ∃ i, 0 < i ∧ p^i ∣ S a k ∧ (a+2) % (p^i) ≠ 0 ∧
      S a k / (p^i) = 2 + (if (a+2) % (p^i) = 1 then 1 else 0) +
        (if (a+2) % (p^i) = p^i - 1 then 1 else 0) := by
  rw [ratio_eq_prime_iff hp]
  constructor
  · rintro ⟨i,hi,hl⟩
    exact ⟨i,hi,(cancellation a k hl.1).mp hl.2⟩
  · rintro ⟨i,hi,h⟩
    have hd := Nat.one_lt_pow (Nat.ne_of_gt hi) hp.one_lt
    exact ⟨i,hi,hd,(cancellation a k hd).mpr h⟩

theorem ratio_long_arm (hp : Nat.Prime p) (ha : 2*(k+2+1) ≤ a) :
    D a k / T a k = p ↔ ∃ i, 0 < i ∧ S a k = 2 * p^i := by
  rw [ratio_eq_prime_iff hp]
  constructor
  · rintro ⟨i,hi,hl⟩
    exact ⟨i,hi,(long_arm hl.1 ha).mp hl.2⟩
  · rintro ⟨i,hi,h⟩
    have hd := Nat.one_lt_pow (Nat.ne_of_gt hi) hp.one_lt
    exact ⟨i,hi,hd,(long_arm hd ha).mpr h⟩


theorem ratio_one_or_prime (a k : ℕ) :
    D a k / T a k = 1 ∨ Nat.Prime (D a k / T a k) := by
  by_cases he : D a k = T a k
  · exact .inl (ratio_eq_one_iff.mpr (equal_iff.mp he))
  · have hle := Nat.le_of_dvd (D_pos a k) (T_dvd_D a k)
    obtain ⟨p,i,hp,hi,hl⟩ := collapse_iff.mp (show T a k < D a k by omega)
    right
    rw [(ratio_eq_prime_iff hp).mpr ⟨i,hi,hl⟩]
    exact hp

/-- Every fixed exceptional suffix admits arbitrarily large ratios arbitrarily
far out in the range where only the half-index can disappear. -/
theorem unbounded (k B N : ℕ) :
    ∃ a, N ≤ a ∧ 2*(k+2+1) ≤ a ∧ B < D a k / T a k := by
  obtain ⟨p,hp,hgt⟩ := One.larger_prime (N + 2*k + B + 6)
  let a := 2*p - k - 4
  have ha : 2*(k+2+1) ≤ a := by unfold a; omega
  have hS : S a k = 2 * p^1 := by rw [Nat.pow_one]; unfold S a; omega
  have hr := (ratio_long_arm (Nat.prime_def.mpr hp) ha).mpr ⟨1,by decide,hS⟩
  exact ⟨a,by unfold a; omega,ha,by omega⟩

/-- One step before the threshold, a prime m+1 already gives ratio m+1. -/
theorem sharp_ratio {m : ℕ} (hm : 2 ≤ m) (hp : Nat.Prime (m+1)) :
    D (2*m+1) (m-2) / T (2*m+1) (m-2) = m+1 := by
  obtain ⟨hd,hw,_⟩ := sharp hm
  apply (ratio_eq_prime_iff hp).mpr
  refine ⟨1,by decide,?_⟩
  rw [Nat.pow_one]
  exact ⟨hp.one_lt,hd,hw⟩

end PathPeriods.ExceptionalPeriod
