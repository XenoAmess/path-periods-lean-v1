module

public import Mathlib.Data.Nat.Prime.Infinite
public import PathPeriods.Single

@[expose] public section

/-!
For a centred marking, a missing pole at order d can still leave d in
the period lcm via the order 2d. We keep the pole test and the actual
prime-power loss separate.
-/

namespace PathPeriods.CentreRatio

variable {A m t p e d : ℕ}

/-- Supported orders missing from the centred pole list. -/
def Missing (A m d : ℕ) : Prop :=
  (A < m ∧ d = m ∧ Even A) ∨
  (m+1 < A ∧ A+m+1 = 2*d) ∨
  (max A m = 2*min A m+2 ∧ d = min A m+1)

/-- Universal property of the lcm of the surviving orders. -/
def Period (A m t : ℕ) : Prop :=
  ∀ x : ℕ, t ∣ x ↔ ∀ d, 0 < d → d ≤ A+m → (m < A → d ≠ A) → ¬ Missing A m d → d ∣ x

theorem D_dvd_iff (ha : 1 ≤ A) :
    Single.D (A-1) m ∣ t ↔ ∀ d, 0 < d → d ≤ A+m → (m < A → d ≠ A) → d ∣ t := by
  simp only [Single.D, One.fold_dvd_iff, decide_eq_true_eq]
  constructor <;> intro h d hd hl hs <;> exact h d hd (by omega) (by omega)

theorem period_dvd_D (ha : 1 ≤ A) (ht : Period A m t) : t ∣ Single.D (A-1) m := by
  apply (ht _).mpr
  exact fun d hd hl hs _ => (D_dvd_iff ha).mp (dvd_refl _) d hd hl hs

theorem period_pos (ha : 1 ≤ A) (ht : Period A m t) : 0 < t :=
  Nat.pos_of_dvd_of_pos (period_dvd_D ha ht) (One.fold_pos _ _)

private theorem multiple (ht : Period A m t) (hp : p.Prime) (he : 0 < e) (h : p^e ∣ t) :
    ∃ k, 0 < k ∧ k ≤ A+m ∧ (m < A → k ≠ A) ∧ ¬ Missing A m k ∧ p^e ∣ k := by
  classical
  let f := fun k => decide ((m < A → k ≠ A) ∧ ¬ Missing A m k)
  have hdiv : t ∣ One.foldLcm f (A+m) := by
    apply (ht _).mpr
    intro k hk hl hs hn
    apply One.fold_dvd_iff.mp (dvd_refl (One.foldLcm f (A+m))) k hk hl
    exact decide_eq_true ⟨hs,hn⟩
  obtain ⟨k,hk,hl,hf,hk'⟩ := One.power_fold (Nat.prime_def.mp hp) he (h.trans hdiv)
  obtain ⟨hs,hn⟩ := of_decide_eq_true hf
  exact ⟨k,hk,hl,hs,hn,hk'⟩

/-- When the shorter arm is odd, the only possible cancellation is
at A+1 with m = 2(A+1). The pole of order m preserves that factor. -/
theorem odd_survival (hm : Even m) (ht : Period A m t) (ho : ¬ Even (min A m))
    (h : Missing A m d) : d ∣ t := by
  simp only [Missing, Nat.even_iff] at h hm ho
  have he : m = 2*d := by omega
  have hd : d ∣ m := he.symm ▸ dvd_mul_left d 2
  apply hd.trans
  apply (ht t).mp (dvd_refl _) m (by omega) (by omega) (by omega)
  simp only [Missing, Nat.even_iff]
  omega

private theorem no_multiple {k : ℕ} (h : Missing A m d) (hr : Even (min A m))
    (hk : 0 < k) (hl : k ≤ A+m) (hs : m < A → k ≠ A) (hn : ¬ Missing A m k)
    (hdiv : d ∣ k) : False := by
  replace hdiv : k = d ∨ k = 2*d := by
    have hlt : A+m < 3*d := by unfold Missing at h; omega
    by_cases he : k = d
    · exact .inl he
    have hd := Nat.le_of_dvd hk hdiv
    have heq := Nat.eq_of_dvd_of_lt_two_mul (show k-d ≠ 0 by omega)
      (Nat.dvd_sub hdiv (dvd_refl d)) (by omega)
    exact .inr (by omega)
  simp only [Missing, Nat.even_iff] at h hr hn
  omega

/-- A missing prime power lowers the lcm precisely for even shorter arm. -/
theorem power_loss_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (ht : Period A m t)
    (hp : p.Prime) (hj : 0 < e) :
    p^e ∣ Single.D (A-1) m ∧ ¬ p^e ∣ t ↔ Even (min A m) ∧ Missing A m (p^e) := by
  constructor
  · rintro ⟨hD,hT⟩
    unfold Single.D at hD
    obtain ⟨k,hk,hl,hs,hk'⟩ := One.power_fold (Nat.prime_def.mp hp) hj hD
    rw [decide_eq_true_eq] at hs
    have hle := Nat.le_of_dvd hk hk'
    have hs' : m < A → p^e ≠ A := by
      intro h heq
      have := Nat.eq_of_dvd_of_lt_two_mul hk.ne' hk' (by omega)
      omega
    have hmis : Missing A m (p^e) := by
      by_contra hn
      exact hT ((ht t).mp (dvd_refl _) _ (Nat.pow_pos hp.pos) (by omega) hs' hn)
    exact ⟨Classical.byContradiction fun ho => hT (odd_survival he ht ho hmis), hmis⟩
  · rintro ⟨hr,h⟩
    constructor
    · unfold Missing at h
      exact (D_dvd_iff ha).mp (dvd_refl _) _ (Nat.pow_pos hp.pos) (by omega) (by omega)
    · intro hT
      obtain ⟨k,hk,hl,hs,hn,hdiv⟩ := multiple ht hp hj hT
      exact no_multiple h hr hk hl hs hn hdiv

/-- If both the first and last rows apply, the larger order is twice
an odd number greater than one. It cannot be a prime power. -/
private theorem not_double (ha : 1 ≤ A) (hp : p.Prime) (hA : Even A) :
    p^e ≠ 2*(A+1) := by
  intro h
  have h₂ : 2 ∣ p^e := by rw [h]; exact Nat.dvd_mul_right _ _
  have hp₂ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow h₂)
  subst p
  have hdiv : A+1 ∣ 2^e := by rw [h]; exact Nat.dvd_mul_left _ _
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  rw [Nat.even_iff] at hA
  cases k with
  | zero => rw [pow_zero] at hk; omega
  | succ k => rw [Nat.pow_succ'] at hk; omega

theorem unique_power {q f : ℕ} (ha : 1 ≤ A) (he : Even m)
    (hp : p.Prime) (hq : q.Prime) (h : Missing A m (p^e)) (h' : Missing A m (q^f)) :
    p^e = q^f := by
  have h₁ := not_double (e := e) ha hp
  have h₂ := not_double (e := f) ha hq
  simp only [Missing, Nat.even_iff] at h h' he h₁ h₂
  omega

/-- A prime-power loss removes exactly one factor of its prime base. -/
theorem prime_ratio (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (ht : Period A m t)
    (hp : p.Prime) (hj : 0 < e) (hr : Even (min A m)) (h : Missing A m (p^e)) :
    Single.D (A-1) m / t = p := by
  obtain ⟨hD,hT⟩ := (power_loss_iff ha hm he ht hp hj).mpr ⟨hr,h⟩
  have hrestore : p^e ∣ p*t := by
    cases e with
    | zero => omega
    | succ i =>
      rw [Nat.pow_succ']
      apply Nat.mul_dvd_mul_left
      by_contra hn
      have hi : 0 < i := Nat.pos_of_ne_zero (by intro hu; subst i; simp at hn)
      have hd := (Nat.pow_dvd_pow p (Nat.le_succ i)).trans hD
      have hx := (power_loss_iff ha hm he ht hp hi).mp ⟨hd,hn⟩
      exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self i)).ne
        (unique_power ha he hp hp hx.2 h)
  have hrec : Single.D (A-1) m ∣ p*t := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q f hq hd
    by_cases hx : q^f ∣ t
    · exact hx.trans (Nat.dvd_mul_left _ _)
    have hf : 0 < f := Nat.pos_of_ne_zero (by intro hu; subst f; simp at hx)
    have hy := (power_loss_iff ha hm he ht hq hf).mp ⟨hd,hx⟩
    rw [unique_power ha he hq hp hy.2 h]
    exact hrestore
  obtain ⟨r,hr'⟩ := period_dvd_D ha ht
  rw [hr',Nat.mul_comm p,Nat.mul_dvd_mul_iff_left (period_pos ha ht)] at hrec
  rcases hp.eq_one_or_self_of_dvd _ hrec with hr₁ | hr₁
  · rw [hr',hr₁,Nat.mul_one] at hD
    exact (hT hD).elim
  · exact Nat.div_eq_of_eq_mul_left (period_pos ha ht) (by rw [hr',hr₁,Nat.mul_comm])

private theorem witness (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (ht : Period A m t)
    (hne : Single.D (A-1) m / t ≠ 1) :
    ∃ p : ℕ, Nat.Prime p ∧ Single.D (A-1) m / t = p ∧ Even (min A m) ∧
      ∃ e : ℕ, 0 < e ∧ Missing A m (p^e) := by
  have hn : ¬ Single.D (A-1) m ∣ t := by
    intro hd
    apply hne
    rw [Nat.dvd_antisymm hd (period_dvd_D ha ht), Nat.div_self (period_pos ha ht)]
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hn
  push Not at hn
  obtain ⟨p,e,hp,hD,hT⟩ := hn
  have hj : 0 < e := Nat.pos_of_ne_zero (by intro hu; subst e; simp at hT)
  obtain ⟨hr,h⟩ := (power_loss_iff ha hm he ht hp hj).mp ⟨hD,hT⟩
  exact ⟨p,hp,prime_ratio ha hm he ht hp hj hr h,hr,e,hj,h⟩

theorem dichotomy (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (ht : Period A m t) :
    Single.D (A-1) m / t = 1 ∨ Nat.Prime (Single.D (A-1) m / t) := by
  by_cases h : Single.D (A-1) m / t = 1
  · exact .inl h
  obtain ⟨p,hp,hp',_⟩ := witness ha hm he ht h
  exact .inr (hp'.symm ▸ hp)

theorem ratio_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (ht : Period A m t)
    (hp : p.Prime) :
    Single.D (A-1) m / t = p ↔ Even (min A m) ∧ ∃ e : ℕ, 0 < e ∧ Missing A m (p^e) := by
  constructor
  · intro h
    obtain ⟨q,_,heq,hl⟩ := witness ha hm he ht (by rw [h]; exact hp.ne_one)
    rwa [h.symm.trans heq]
  · rintro ⟨hr,e,hj,h⟩
    exact prime_ratio ha hm he ht hp hj hr h

theorem odd_ratio (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (ht : Period A m t)
    (ho : Odd (min A m)) : Single.D (A-1) m / t = 1 := by
  by_contra hn
  obtain ⟨_,_,_,hr,_⟩ := witness ha hm he ht hn
  rw [Nat.odd_iff] at ho
  rw [Nat.even_iff] at hr
  omega

variable {a : ℕ}

/-- At and above the threshold the half-order is the only possibility. -/
theorem long_missing (ha : 2*(m+1) ≤ a) :
    Missing (a+1) m d ↔ a+1+m+1 = 2*d := by
  unfold Missing
  omega

theorem long_parity (ha : 2*(m+1) ≤ a) :
    Missing (a+1) m d ↔ Odd (a+1+m) ∧ d = (a+1+m+1)/2 := by
  rw [long_missing ha, Nat.odd_iff]
  omega

theorem long_ratio_iff (hm : 1 ≤ m) (he : Even m) (ht : Period (a+1) m t)
    (ha : 2*(m+1) ≤ a) (hp : p.Prime) :
    Single.D a m / t = p ↔ ∃ e : ℕ, 0 < e ∧ a+1+m = 2*p^e-1 := by
  have hr : Even (min (a+1) m) := by rw [min_eq_right (by omega)]; exact he
  have h := ratio_iff (Nat.succ_pos a) hm he ht hp
  simp only [Nat.succ_sub_one, hr, true_and, long_missing ha] at h
  rw [h]
  exact exists_congr (fun e => by omega)

theorem long_one_iff (hm : 1 ≤ m) (he : Even m) (ht : Period (a+1) m t)
    (ha : 2*(m+1) ≤ a) :
    Single.D a m / t = 1 ↔
      ¬ ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ a+1+m = 2*p^e-1 := by
  constructor
  · rintro h ⟨p,e,hp,hj,hn⟩
    exact hp.ne_one (((long_ratio_iff hm he ht ha hp).mpr ⟨e,hj,hn⟩).symm.trans h)
  · intro hn
    rcases dichotomy (Nat.succ_pos a) hm he ht with h | hp
    · exact h
    obtain ⟨e,hj,heq⟩ := (long_ratio_iff hm he ht ha hp).mp rfl
    exact (hn ⟨_,e,hp,hj,heq⟩).elim

/-- One step below the threshold n is even, but the order m+1 disappears. -/
theorem sharp (he : Even m) :
    Even (2*m+1+1+m) ∧ (∀ d, Missing (2*m+1+1) m d ↔ d = m+1) := by
  simp only [Nat.even_iff, Missing] at he ⊢
  constructor
  · omega
  · intro d
    omega

theorem sharp_ratio_iff (hm : 1 ≤ m) (he : Even m) (ht : Period (2*m+1+1) m t)
    (hp : p.Prime) :
    Single.D (2*m+1) m / t = p ↔ ∃ e : ℕ, 0 < e ∧ p^e = m+1 := by
  have h := ratio_iff (by omega : 1 ≤ 2*m+1+1) hm he ht hp
  rw [min_eq_right (by omega), and_iff_right he] at h
  simpa only [Nat.add_sub_cancel, (sharp he).2] using h

/-- For fixed even m, choose n = 2p-1 with p larger than any given bound. -/
theorem unbounded (hm : 1 ≤ m) (he : Even m) (k : ℕ) :
    ∃ a : ℕ, 2*(m+1) ≤ a ∧ ∀ t, Period (a+1) m t → k < Single.D a m / t := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (2*m+k+3)
  let a := 2*p-m-2
  have ha : 2*(m+1) ≤ a := by unfold a; omega
  refine ⟨a,ha,?_⟩
  intro t ht
  have hlen : a+1+m = 2*p^1-1 := by rw [pow_one]; unfold a; omega
  rw [(long_ratio_iff hm he ht ha hprime).mpr ⟨1,Nat.zero_lt_one,hlen⟩]
  omega

theorem six_two (ht : Period 2 6 t) :
    (∀ d, Missing 2 6 d ↔ d = 3 ∨ d = 6) ∧ Single.D 1 6 / t = 3 := by
  constructor
  · intro d
    constructor
    · rintro (⟨_,h,_⟩|⟨ha,_⟩|⟨_,h⟩)
      · exact .inr h
      · omega
      · exact .inl h
    · rintro (rfl|rfl)
      · exact .inr (.inr ⟨by decide,rfl⟩)
      · exact .inl ⟨by decide,rfl,by decide⟩
  · exact (ratio_iff (by decide) (by decide) (by decide) ht Nat.prime_three).mpr
      ⟨by decide,1,by decide,.inr (.inr ⟨by decide,by decide⟩)⟩

theorem four_one (ht : Period 1 4 t) :
    (∀ d, Missing 1 4 d ↔ d = 2) ∧ 4 ∣ t ∧ Single.D 0 4 / t = 1 := by
  have h (d : ℕ) : Missing 1 4 d ↔ d = 2 := by
    simp only [Missing, Nat.even_iff]
    omega
  exact ⟨h,(ht t).mp (dvd_refl _) 4 (by decide) (by decide) (by decide)
    (by rw [h]; decide),odd_ratio (by decide) (by decide) (by decide) ht (by decide)⟩

end PathPeriods.CentreRatio
