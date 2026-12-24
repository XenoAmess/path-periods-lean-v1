module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import PathPeriods.One
public import PathPeriods.Intervals

@[expose] public section

/-!
Arithmetic for one reversed edge. Candidate encodes the proposed missing
order test, including the excluded length m + 1. The analytic reduction
of the Gaussian polynomial to this test is separate.
-/

namespace PathPeriods.Single

variable {a m r d p j : ℕ}

/-- Move 2(r+1) to the right so that the congruence is valid also at r = 0, 1. -/
def Congruence (r d : ℕ) : Prop :=
  (r + 1) * r ≡ r * d + (r + 1) * 2 [MOD 2 * d]

def Candidate (a m d : ℕ) : Prop :=
  1 < d ∧ a + m + 2 = 2 * d ∧ d ≠ m + 1 ∧ Congruence (m % d) d

theorem congruence_iff (hr : 2 ≤ r) :
    Congruence r d ↔ (r + 1) * (r - 2) ≡ r * d [MOD 2 * d] := by
  have h : (r + 1) * r = (r + 1) * (r - 2) + (r + 1) * 2 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hr]
  rw [Congruence, h]
  exact ⟨Nat.ModEq.add_right_cancel' _, Nat.ModEq.add_right _⟩

theorem candidate_large (hm : 3 ≤ m) (hd : m + 1 < d) :
    Candidate a m d ↔ a + m + 2 = 2 * d ∧ (m + 1) * (m - 2) ≡ m * d [MOD 2 * d] := by
  rw [Candidate, Nat.mod_eq_of_lt (show m < d by omega), congruence_iff (by omega)]
  simp only [show 1 < d by omega, show d ≠ m + 1 by omega, true_and, ne_eq,
    not_false_eq_true]

theorem candidate_unique (h : Candidate a m d) {e : ℕ} (he : Candidate a m e) : d = e := by
  have := h.2.1
  have := he.2.1
  omega

/-- The factors m+1 and m-2 differ by three. Their product divides
the lcm of their triples, which captures every prime power in it. -/
theorem product_dvd_lcm (hm : 3 ≤ m) :
    (m + 1) * (m - 2) ∣ Nat.lcm (3 * (m + 1)) (3 * (m - 2)) := by
  have hg : Nat.gcd (m + 1) (m - 2) ∣ 3 := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_left (m + 1) (m - 2))
      (Nat.gcd_dvd_right (m + 1) (m - 2))
    rwa [show m + 1 - (m - 2) = 3 by omega] at h
  rw [Nat.lcm_mul_left, ← Nat.gcd_mul_lcm]
  exact Nat.mul_dvd_mul_right hg _

theorem prime_alternatives (hm : 3 ≤ m) (hp : p.Prime)
    (hd : p ^ j ∣ (m + 1) * (m - 2)) :
    p ^ j ∣ 3 * (m + 1) ∨ p ^ j ∣ 3 * (m - 2) :=
  One.power_lcm (Nat.prime_def.mp hp) (Nat.dvd_trans hd (product_dvd_lcm hm))

/-- Already the congruence modulo d suffices for the linear bound. -/
theorem prime_bound (hm : 3 ≤ m) (hp : p.Prime)
    (hc : (m + 1) * (m - 2) ≡ m * p ^ j [MOD 2 * p ^ j]) :
    p ^ j ≤ 3 * (m + 1) := by
  have hd := (hc.dvd_iff (Nat.dvd_mul_left (p ^ j) 2)).mpr (Nat.dvd_mul_left _ _)
  rcases prime_alternatives hm hp hd with h | h
  · exact Nat.le_of_dvd (by omega) h
  · have := Nat.le_of_dvd (by omega) h
    omega

/-- Any prime power exceeding the longer factor must be a power of three. -/
theorem prime_base (hm : 3 ≤ m) (hp : p.Prime) (hd : m + 1 < p ^ j)
    (hc : (m + 1) * (m - 2) ≡ m * p ^ j [MOD 2 * p ^ j]) : p = 3 := by
  have h := (hc.dvd_iff (Nat.dvd_mul_left (p ^ j) 2)).mpr (Nat.dvd_mul_left _ _)
  by_cases he : p = 3
  · exact he
  · have hcop : Nat.Coprime (p ^ j) 3 :=
      (hp.coprime_iff_not_dvd.mpr (fun h' =>
        he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h'))).pow_left _
    rcases prime_alternatives hm hp h with h' | h' <;>
      have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left h') <;> omega

theorem even_of_large_prime (hm : 3 ≤ m) (hp : p.Prime) (hd : m + 1 < p ^ j)
    (hc : (m + 1) * (m - 2) ≡ m * p ^ j [MOD 2 * p ^ j]) : Even m := by
  obtain rfl := prime_base hm hp hd hc
  by_cases he : Even m
  · exact he
  have ho : Odd m := by
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff]
    omega
  have he' : 2 ∣ m + 1 := by
    rw [Nat.odd_iff] at ho
    omega
  have h := (hc.dvd_iff (Nat.dvd_mul_right 2 (3 ^ j))).mp
    (dvd_mul_of_dvd_left he' _)
  exact False.elim ((ho.mul (show Odd 3 by decide).pow).not_two_dvd_nat h)

theorem linear (hm : 3 ≤ m) (hp : p.Prime) (h : Candidate a m (p ^ j)) :
    a ≤ 5 * m + 4 := by
  have hlen := h.2.1
  have hne := h.2.2.1
  by_cases hd : m + 1 < p ^ j
  · have := prime_bound hm hp ((candidate_large hm hd).mp h).2
    omega
  · omega

theorem stable (hm : 3 ≤ m) (ha : 5 * m + 5 ≤ a) (hp : p.Prime) :
    ¬ Candidate a m (p ^ j) := by
  intro h
  have := linear hm hp h
  omega

/-- The congruence at a general d, written with a prime-power witness. -/
theorem prime_power_bound (hm : 3 ≤ m) (hd : m + 1 < d)
    (hpow : ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ d = p ^ j)
    (hc : (m + 1) * (m - 2) ≡ m * d [MOD 2 * d]) :
    d ≤ 3 * (m + 1) ∧ Even m := by
  obtain ⟨p, j, hp, _, rfl⟩ := hpow
  exact ⟨prime_bound hm hp hc, even_of_large_prime hm hp hd hc⟩

/-- For every k ≥ 2 the bound a ≤ 5m+4 is attained with m = 3^k-1,
at an order whose prime base is three. -/
theorem three_family (k : ℕ) (hk : 2 ≤ k) :
    3 ≤ 3 ^ k - 1 ∧
      Candidate (5 * (3 ^ k - 1) + 4) (3 ^ k - 1) (3 ^ (k + 1)) := by
  have he : 3 ^ (k + 1) = 3 * 3 ^ k := Nat.pow_succ'
  have h₉ : 9 ≤ 3 ^ k := Nat.pow_le_pow_right (show 3 > 0 by decide) hk
  have ho : Odd (3 ^ k) := (show Odd 3 by decide).pow
  rw [Nat.odd_iff] at ho
  have h₃ : 3 ∣ 3 ^ k := Nat.pow_dvd_pow 3 (show 1 ≤ k by omega)
  have hm : 3 ≤ 3 ^ k - 1 := by omega
  refine ⟨hm, (candidate_large hm (by omega)).mpr ⟨by omega, ?_⟩⟩
  have h₂ : 2 ∣ 3 ^ k - 1 := by omega
  have h₆ : 6 ∣ 3 ^ k - 1 - 2 := by omega
  have heq : 2 * 3 ^ (k+1) = (3 ^ k - 1 + 1) * 6 := by omega
  have hleft : 2 * 3 ^ (k + 1) ∣ (3 ^ k - 1 + 1) * (3 ^ k - 1 - 2) := by
    rw [heq]
    exact Nat.mul_dvd_mul_left _ h₆
  have hright := Nat.mul_dvd_mul_right h₂ (3 ^ (k + 1))
  exact (Nat.modEq_zero_iff_dvd.mpr hleft).trans (Nat.modEq_zero_iff_dvd.mpr hright).symm

/-- Conversely, a prime-power candidate at the last possible arm length
forces the parameters of the preceding family. -/
theorem sharp_iff (hm : 3 ≤ m) (hp : p.Prime) :
    Candidate (5 * m + 4) m (p ^ j) ↔
      p = 3 ∧ ∃ k, 2 ≤ k ∧ m = 3 ^ k - 1 ∧ j = k + 1 := by
  constructor
  · intro h
    have hlen := h.2.1
    have hd : m + 1 < p ^ j := by omega
    have he := prime_base hm hp hd ((candidate_large hm hd).mp h).2
    refine ⟨he, ?_⟩
    subst p
    cases j with
    | zero => simp at hd
    | succ k =>
      rw [Nat.pow_succ'] at hlen
      have hk : 2 ≤ k := by
        by_cases hle : k ≤ 1
        · have hmax : 3 ^ k ≤ 3 := Nat.pow_le_pow_right (by decide) hle
          omega
        · omega
      exact ⟨k, hk, by omega, rfl⟩
  · rintro ⟨rfl, k, hk, rfl, rfl⟩
    exact (three_family k hk).2

/-- For odd m ≥ 5 the product itself is an admissible order above m+1. -/
theorem odd_family (hm : 5 ≤ m) (ho : Odd m) :
    0 < 2 * m ^ 2 - 3 * m - 6 ∧ m + 1 < (m + 1) * (m - 2) ∧
      Candidate (2 * m ^ 2 - 3 * m - 6) m ((m + 1) * (m - 2)) := by
  have hd : m + 1 < (m + 1) * (m - 2) := by
    have h := Nat.mul_lt_mul_of_pos_left (show 1 < m - 2 by omega) (Nat.succ_pos m)
    rwa [Nat.mul_one] at h
  have haux : (m + 1) * (m - 2) + (m + 1) * 2 = m ^ 2 + m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.add_mul, Nat.one_mul, Nat.pow_two]
  refine ⟨by omega, hd, (candidate_large (by omega) hd).mpr ⟨by omega, ?_⟩⟩
  have he : 1 ≡ m [MOD 2] := (Nat.odd_iff.mp ho).symm
  simpa only [Nat.one_mul] using he.mul_right' ((m + 1) * (m - 2))

/-- The order from the odd family is unique and cannot be a prime power. -/
theorem odd_family_not_power (hm : 5 ≤ m) (ho : Odd m) (hp : p.Prime) :
    ¬ Candidate (2 * m ^ 2 - 3 * m - 6) m (p ^ j) := by
  intro h
  obtain ⟨_, hd, hprod⟩ := odd_family hm ho
  have he := candidate_unique hprod h
  rw [he] at hd
  have hpar := even_of_large_prime (by omega) hp hd ((candidate_large (by omega) hd).mp h).2
  rw [Nat.even_iff] at hpar
  rw [Nat.odd_iff] at ho
  omega

/-!
Arithmetic lcms. D uses the interval lengths and T uses the same
lengths after removing Candidate. Identifying this T with the minimum
quasiperiod requires the single-edge missing-order theorem.
-/

instance (a m d : ℕ) : Decidable (Candidate a m d) := by
  unfold Candidate Congruence
  infer_instance

def D (a m : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (d ≤ a ∨ d ≤ m ∨ a + 2 ≤ d)) (a + m + 1)

def T (a m : ℕ) : ℕ :=
  One.foldLcm (fun d => decide ((d ≤ a ∨ d ≤ m ∨ a + 2 ≤ d) ∧ ¬Candidate a m d))
    (a + m + 1)

theorem T_pos (a m : ℕ) : 0 < T a m := One.fold_pos _ _

theorem D_dvd_iff {t : ℕ} (hm : 3 ≤ m) :
    D a m ∣ t ↔ ∀ d, Intervals.hasSize a 1 (m-1) d → d ∣ t := by
  simp only [D, One.fold_dvd_iff, decide_eq_true_eq, Intervals.sizes (b := 1) (by decide)]
  constructor
  · intro h d hs
    exact h d (by omega) (by omega) (by omega)
  · intro h d hd hle hs
    exact h d (by omega)

theorem T_dvd_iff {t : ℕ} (hm : 3 ≤ m) :
    T a m ∣ t ↔ ∀ d, Intervals.hasSize a 1 (m-1) d → ¬Candidate a m d → d ∣ t := by
  simp only [T, One.fold_dvd_iff, decide_eq_true_eq, Intervals.sizes (b := 1) (by decide)]
  constructor
  · intro h d hs hc
    exact h d (by omega) (by omega) ⟨by omega, hc⟩
  · rintro h d hd hle ⟨hs, hc⟩
    exact h d (by omega) hc

theorem T_dvd_D (a m : ℕ) : T a m ∣ D a m := by
  unfold D T
  apply One.fold_dvd_iff.mpr
  intro d hd hle h
  rw [decide_eq_true_eq] at h
  exact One.fold_dvd_iff.mp (Nat.dvd_refl _) d hd hle (decide_eq_true h.1)

theorem candidate_support (hm : 3 ≤ m) (h : Candidate a m d) :
    Intervals.hasSize a 1 (m-1) d := by
  rw [Intervals.sizes (by decide)]
  unfold Candidate at h
  omega

theorem power_loss_iff (hm : 3 ≤ m) (hp : p.Prime) (hj : 0 < j) :
    p^j ∣ D a m ∧ ¬ p^j ∣ T a m ↔ Candidate a m (p^j) := by
  constructor
  · rintro ⟨hD, hT⟩
    unfold D at hD
    obtain ⟨e, he, hle, hs, hdiv⟩ := One.power_fold (Nat.prime_def.mp hp) hj hD
    rw [decide_eq_true_eq] at hs
    have hc : Candidate a m e := by
      by_contra hn
      have hsize : Intervals.hasSize a 1 (m-1) e := by
        rw [Intervals.sizes (by decide)]
        omega
      exact hT (Nat.dvd_trans hdiv ((T_dvd_iff hm).mp (Nat.dvd_refl _) e hsize hn))
    have hbound := Nat.le_of_dvd he hdiv
    rcases Nat.lt_or_eq_of_le hbound with hlt | heq
    · have hsize : Intervals.hasSize a 1 (m-1) (p^j) := by
        have h₁ := hc.2.1
        have h₂ := Nat.pow_pos (n := j) hp.pos
        rw [Intervals.sizes (by decide)]
        omega
      exact False.elim (hT ((T_dvd_iff hm).mp (Nat.dvd_refl _) _ hsize
        (fun h => hlt.ne (candidate_unique h hc))))
    · exact heq.symm ▸ hc
  · intro h
    refine ⟨(D_dvd_iff hm).mp (Nat.dvd_refl _) _ (candidate_support hm h), ?_⟩
    intro hT
    unfold T at hT
    obtain ⟨e, he, hle, hs, hdiv⟩ := One.power_fold (Nat.prime_def.mp hp) hj hT
    rw [decide_eq_true_eq] at hs
    have h₁ := h.2.1
    have h₂ := Nat.le_of_dvd he hdiv
    have h₃ := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdiv (Nat.dvd_refl _)) (by omega)
    exact hs.2 (show p^j = e by omega ▸ h)

/-- An omitted prime power lowers the lcm by exactly its prime base. -/
theorem prime_ratio (hm : 3 ≤ m) (hp : p.Prime) (hj : 0 < j)
    (h : Candidate a m (p^j)) : D a m = p * T a m := by
  have hrec : D a m ∣ p * T a m := by
    apply (D_dvd_iff hm).mpr
    intro e hs
    by_cases hc : Candidate a m e
    · have he := candidate_unique hc h
      subst e
      cases j with
      | zero => omega
      | succ i =>
        have hlen := h.2.1
        have hpos := Nat.pow_pos (n := i) hp.pos
        have hlt : p^i < p^(i+1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self i)
        have hsize : Intervals.hasSize a 1 (m-1) (p^i) := by
          rw [Intervals.sizes (by decide)]
          omega
        rw [Nat.pow_succ']
        exact Nat.mul_dvd_mul_left _ ((T_dvd_iff hm).mp (Nat.dvd_refl _) _ hsize
          (fun hc' => hlt.ne (candidate_unique hc' h)))
    · exact Nat.dvd_trans ((T_dvd_iff hm).mp (Nat.dvd_refl _) e hs hc) (Nat.dvd_mul_left _ _)
  obtain ⟨hr, ht⟩ := (power_loss_iff hm hp hj).mpr h
  obtain ⟨q, hq⟩ := T_dvd_D a m
  rw [hq, Nat.mul_comm p, Nat.mul_dvd_mul_iff_left (T_pos _ _)] at hrec
  rcases hp.eq_one_or_self_of_dvd _ hrec with he | he
  · rw [hq, he, Nat.mul_one] at hr
    exact False.elim (ht hr)
  · rw [hq, he, Nat.mul_comm]

theorem equal_iff (hm : 3 ≤ m) :
    D a m = T a m ↔ ¬ ∃ p j, Nat.Prime p ∧ 0 < j ∧ Candidate a m (p^j) := by
  constructor
  · rintro he ⟨p, j, hp, hj, h⟩
    obtain ⟨hd, ht⟩ := (power_loss_iff hm hp hj).mpr h
    exact ht (he ▸ hd)
  · intro hn
    refine Nat.dvd_antisymm ?_ (T_dvd_D a m)
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p j hp hD
    cases j with
    | zero => simp
    | succ j =>
      by_contra ht
      exact hn ⟨p, j+1, hp, Nat.succ_pos _, (power_loss_iff hm hp (Nat.succ_pos _)).mp ⟨hD, ht⟩⟩

theorem linear_lcm (hm : 3 ≤ m) (ha : 5 * m + 5 ≤ a) : D a m = T a m := by
  apply (equal_iff hm).mpr
  rintro ⟨_, _, hp, _, h⟩
  exact stable hm ha hp h

theorem sharp_lcm (k : ℕ) (hk : 2 ≤ k) :
    D (5 * (3 ^ k - 1) + 4) (3 ^ k - 1) = 3 * T (5 * (3 ^ k - 1) + 4) (3 ^ k - 1) := by
  obtain ⟨hm, h⟩ := three_family k hk
  exact prime_ratio hm Nat.prime_three (Nat.succ_pos k) h

theorem odd_lcm (hm : 5 ≤ m) (ho : Odd m) :
    D (2 * m ^ 2 - 3 * m - 6) m = T (2 * m ^ 2 - 3 * m - 6) m := by
  apply (equal_iff (by omega)).mpr
  rintro ⟨_, _, hp, _, h⟩
  exact odd_family_not_power hm ho hp h

/-- A quadratic bound for every candidate, including composite orders. -/
theorem quadratic (hm : 3 ≤ m) (h : Candidate a m d) :
    a ≤ 2 * m ^ 2 - 3 * m - 6 := by
  have hprod : m + 1 ≤ (m + 1) * (m - 2) := by
    have hle := Nat.mul_le_mul_left (m+1) (show 1 ≤ m - 2 by omega)
    rwa [Nat.mul_one] at hle
  have hd : d ≤ (m + 1) * (m - 2) := by
    by_cases he : m + 1 < d
    · have hc := ((candidate_large hm he).mp h).2
      exact Nat.le_of_dvd (by omega)
        ((hc.dvd_iff (Nat.dvd_mul_left d 2)).mpr (Nat.dvd_mul_left d m))
    · omega
  have haux : (m + 1) * (m - 2) + (m + 1) * 2 = m ^ 2 + m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.add_mul, Nat.one_mul, Nat.pow_two]
  have hlen := h.2.1
  omega

end PathPeriods.Single
