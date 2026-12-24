module

public import Init

@[expose] public section

/-!
Arithmetic of the three-run family with middle and last runs of length one.
Here n counts vertices. D and T below are the lcms of the denominator and
pole orders in the stated product, independently of its derivation.
-/

namespace PathPeriods.One

/-- Denominator multiplicity in the unreduced product, for positive d. -/
def mult (n d : Nat) : Nat :=
  (n - 3) / d + 2 / d + (if d ∣ n - 1 then 1 else 0) + (if d ∣ n then 1 else 0)

def support (n d : Nat) : Prop :=
  d ≤ n - 3 ∨ d ≤ 2 ∨ d ∣ n - 1 ∨ d ∣ n

def pole (n d : Nat) : Prop :=
  (if d ∣ n + 1 then 1 else 0) < mult n d

def lost (n d : Nat) : Prop :=
  (4 ≤ d ∧ n + 1 = 2 * d) ∨ (n = 8 ∧ d = 3)

theorem support_iff {n d : Nat} (hd : 0 < d) :
    support n d ↔ 0 < mult n d := by
  have h (k : Nat) : 0 < k / d ↔ d ≤ k := by
    change 1 ≤ k / d ↔ d ≤ k
    rw [Nat.le_div_iff_mul_le hd, Nat.one_mul]
  have ha := h (n - 3)
  have hb := h 2
  unfold support mult
  rw [← ha, ← hb]
  have h₁ := Nat.zero_le ((n - 3) / d)
  have h₂ := Nat.zero_le (2 / d)
  split <;> split <;> omega

theorem pole_support {n d : Nat} (hd : 0 < d) (h : pole n d) : support n d := by
  apply (support_iff hd).mpr
  unfold pole at h
  omega

private theorem unique_multiple {m d : Nat} (h : d ∣ m) (h₁ : d ≤ m)
    (h₂ : m < 2 * d) : m = d := by
  have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub h (Nat.dvd_refl d)) (by omega)
  omega

private theorem large_order {n d : Nat} (hn : 4 ≤ n) (hd : 3 ≤ d) (h : d ∣ n + 1) :
    mult n d = (n - 3) / d := by
  have h₁ : ¬ d ∣ n - 1 := by
    intro ha
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub h ha)
    omega
  have h₂ : ¬ d ∣ n := by
    intro ha
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub h ha)
    omega
  simp [mult, h₁, h₂, Nat.div_eq_of_lt (show 2 < d by omega)]

/-- All cancellations, before taking lcms. The exceptional order 3 at n = 8
arises because the first product has exactly one multiple of 3 then. -/
theorem cancellation {n d : Nat} (hn : 4 ≤ n) (hd : 0 < d) :
    support n d ∧ ¬ pole n d ↔ lost n d := by
  rw [support_iff hd]
  unfold pole lost
  constructor
  · rintro ⟨ha, hb⟩
    by_cases h : d ∣ n + 1
    · rw [ite_eq_left h] at hb
      have he : mult n d = 1 := by omega
      have hd₃ : 3 ≤ d := by
        by_cases hc : d ≤ 2
        · have h₀ : d ≤ n - 3 := by
            by_cases he₂ : d = 2
            · subst d
              omega
            · omega
          have h₁ := Nat.div_pos h₀ hd
          have h₂ := Nat.div_pos hc hd
          unfold mult at he
          omega
        · omega
      rw [large_order hn hd₃ h] at he
      have h₁ := (Nat.le_div_iff_mul_le hd).mp (show 1 ≤ (n - 3) / d by omega)
      have h₂ := (Nat.div_lt_iff_lt_mul hd).mp (show (n - 3) / d < 2 by omega)
      by_cases he₃ : d = 3
      · subst d
        right
        omega
      · have hlo := Nat.le_of_dvd (show 0 < n + 1 - d by omega)
          (Nat.dvd_sub h (Nat.dvd_refl d))
        have hhi : n + 1 - d < 2 * d := by omega
        have h₃ := unique_multiple (Nat.dvd_sub h (Nat.dvd_refl d)) hlo hhi
        omega
    · rw [ite_eq_right h] at hb
      omega
  · intro hl
    have hd₃ : 3 ≤ d := by omega
    have h : d ∣ n + 1 := by
      rcases hl with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · rw [h]
        exact Nat.dvd_mul_left d 2
      · decide
    rw [large_order hn hd₃ h, ite_eq_left h]
    have h₁ := (Nat.le_div_iff_mul_le hd).mpr (show 1 * d ≤ n - 3 by omega)
    have h₂ := (Nat.div_lt_iff_lt_mul hd).mpr (show n - 3 < 2 * d by omega)
    omega

/-- Divisor definition of primality. No external number theory package is used. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ k, k ∣ p → k = 1 ∨ k = p

private theorem prime_factor {m : Nat} (hm : 1 < m) : ∃ p, Prime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∃ k, k ∣ m ∧ k ≠ 1 ∧ k ≠ m
    · obtain ⟨k, hk, h₁, h₂⟩ := h
      have hpos := Nat.pos_of_dvd_of_pos hk (by omega)
      have hle := Nat.le_of_dvd (by omega) hk
      obtain ⟨p, hp, hd⟩ := ih k (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hd hk⟩
    · refine ⟨m, ⟨hm, ?_⟩, Nat.dvd_refl m⟩
      intro k hk
      by_cases he : k = 1
      · exact .inl he
      · exact .inr (Classical.byContradiction fun hn => h ⟨k, hk, he, hn⟩)

private theorem only_prime {m p : Nat} (hm : 0 < m)
    (h : ∀ q, Prime q → q ∣ m → p = q) : ∃ k, m = p ^ k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases he : m = 1
    · exact ⟨0, by simp [he]⟩
    obtain ⟨q, hq, hd⟩ := prime_factor (show 1 < m by omega)
    have hdiv := Nat.div_pos (Nat.le_of_dvd hm hd) (Nat.lt_trans (by decide) hq.1)
    obtain ⟨k, hk⟩ := ih (m / q) (Nat.div_lt_self hm hq.1) hdiv
      (fun r hr hrq => h r hr (Nat.dvd_trans hrq (Nat.div_dvd_of_dvd hd)))
    refine ⟨k + 1, ?_⟩
    rw [Nat.pow_succ', ← hk, h q hq hd, Nat.mul_div_cancel' hd]

private theorem coprime_of_not_dvd {p m : Nat} (hp : Prime p) (h : ¬ p ∣ m) :
    Nat.Coprime p m := by
  rcases hp.2 _ (Nat.gcd_dvd_left p m) with he | he
  · exact he
  · exact False.elim (h (he ▸ Nat.gcd_dvd_right p m))

/-- A prime power in the lcm occurs in one of its arguments. -/
theorem power_lcm {p k a b : Nat} (hp : Prime p) (h : p ^ k ∣ a.lcm b) :
    p ^ k ∣ a ∨ p ^ k ∣ b := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    by_cases ha : p ∣ a
    · by_cases hb : p ∣ b
      · obtain ⟨x, rfl⟩ := ha
        obtain ⟨y, rfl⟩ := hb
        have hpos : 0 < p := Nat.lt_trans (by decide) hp.1
        rw [Nat.pow_succ', Nat.lcm_mul_left, Nat.mul_dvd_mul_iff_left hpos] at h
        rw [Nat.pow_succ', Nat.mul_dvd_mul_iff_left hpos, Nat.mul_dvd_mul_iff_left hpos]
        exact ih h
      · exact .inl (((coprime_of_not_dvd hp hb).pow_left _).dvd_of_dvd_mul_right
          (Nat.dvd_trans h (Nat.lcm_dvd_mul a b)))
    · exact .inr (((coprime_of_not_dvd hp ha).pow_left _).dvd_of_dvd_mul_left
        (Nat.dvd_trans h (Nat.lcm_dvd_mul a b)))

/-- Lcm of the selected positive orders up to the inclusive bound. -/
def foldLcm (f : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => if f (n + 1) then Nat.lcm (foldLcm f n) (n + 1) else foldLcm f n

theorem fold_pos (f : Nat → Bool) (n : Nat) : 0 < foldLcm f n := by
  induction n with
  | zero => simp [foldLcm]
  | succ n ih =>
    rw [foldLcm]
    split
    · exact Nat.lcm_pos ih (by omega)
    · exact ih

theorem fold_dvd_iff {f : Nat → Bool} {n m : Nat} :
    foldLcm f n ∣ m ↔ ∀ d, 0 < d → d ≤ n → f d → d ∣ m := by
  induction n with
  | zero =>
    constructor
    · intro _ d hd hle
      omega
    · simp [foldLcm]
  | succ n ih =>
    rw [foldLcm]
    split
    next he =>
      rw [Nat.lcm_dvd_iff, ih]
      constructor
      · rintro ⟨h, h'⟩ d hd hle hf
        by_cases hdn : d = n + 1
        · exact hdn ▸ h'
        · exact h d hd (by omega) hf
      · intro h
        exact ⟨fun d hd hle => h d hd (by omega), h (n + 1) (by omega) (by omega) he⟩
    next he =>
      rw [ih]
      constructor
      · intro h d hd hle hf
        by_cases hdn : d = n + 1
        · exact False.elim (he (hdn ▸ hf))
        · exact h d hd (by omega) hf
      · intro h d hd hle
        exact h d hd (by omega)

theorem power_fold {p k n : Nat} {f : Nat → Bool} (hp : Prime p) (hk : 0 < k)
    (h : p ^ k ∣ foldLcm f n) : ∃ d, 0 < d ∧ d ≤ n ∧ f d ∧ p ^ k ∣ d := by
  induction n with
  | zero =>
    rw [foldLcm, Nat.dvd_one] at h
    have := Nat.one_lt_pow (Nat.ne_of_gt hk) hp.1
    omega
  | succ n ih =>
    have prev (h' : p ^ k ∣ foldLcm f n) :
        ∃ d, 0 < d ∧ d ≤ n + 1 ∧ f d ∧ p ^ k ∣ d := by
      obtain ⟨d, hd, hle, hf, hdiv⟩ := ih h'
      exact ⟨d, hd, by omega, hf, hdiv⟩
    rw [foldLcm] at h
    split at h
    next he =>
      rcases power_lcm hp h with h₁ | h₂
      · exact prev h₁
      · exact ⟨n + 1, by omega, by omega, he, h₂⟩
    next => exact prev h

def D (n : Nat) := foldLcm (fun d => decide (0 < mult n d)) n

def T (n : Nat) :=
  foldLcm (fun d => decide ((if d ∣ n + 1 then 1 else 0) < mult n d)) n

theorem D_pos (n : Nat) : 0 < D n := fold_pos _ n

theorem T_pos (n : Nat) : 0 < T n := fold_pos _ n

theorem D_dvd_iff {n m : Nat} :
    D n ∣ m ↔ ∀ d, 0 < d → d ≤ n → support n d → d ∣ m := by
  unfold D
  rw [fold_dvd_iff]
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h d hd hle hs => h d hd hle ((support_iff hd).mp hs)
  · exact fun h d hd hle hm => h d hd hle ((support_iff hd).mpr hm)

theorem T_dvd_iff {n m : Nat} :
    T n ∣ m ↔ ∀ d, 0 < d → d ≤ n → pole n d → d ∣ m := by
  simp only [T, fold_dvd_iff, decide_eq_true_eq, pole]

theorem T_dvd_D (n : Nat) : T n ∣ D n :=
  T_dvd_iff.mpr fun d hd hle hp =>
    D_dvd_iff.mp (Nat.dvd_refl (D n)) d hd hle (pole_support hd hp)

theorem lost_unique {n d e : Nat} (h : lost n d) (h' : lost n e) : d = e := by
  unfold lost at *
  omega

/-- The support contains no larger multiple of a cancelled order.
For n = 8 the potential multiple 6 is already outside the support. -/
theorem lost_no_multiple {n d e : Nat} (hn : 4 ≤ n) (hl : lost n d)
    (he : 0 < e) (hle : e ≤ n) (hp : pole n e) : ¬ d ∣ e := by
  intro h
  have hde := Nat.le_of_dvd he h
  have hne : e ≠ d := by
    intro heq
    subst e
    exact ((cancellation hn he).mpr hl).2 hp
  have hlt : 2 * d ≤ e := by
    exact Nat.le_of_not_gt fun h' => hne (unique_multiple h hde h')
  rcases hl with ⟨_, _⟩ | ⟨rfl, rfl⟩
  · omega
  · have heq : e = 6 := by omega
    subst e
    have hs := pole_support he hp
    unfold support at hs
    omega

private theorem lost_below {n d e : Nat} (hn : 4 ≤ n) (hl : lost n d)
    (he : 0 < e) (h : e < d) : e ∣ T n := by
  have hlo : e ≤ n - 3 := by
    unfold lost at hl
    omega
  apply T_dvd_iff.mp (Nat.dvd_refl (T n)) e he (by omega)
  apply Classical.byContradiction
  intro hp
  have h' := (cancellation hn he).mp ⟨.inl hlo, hp⟩
  have := lost_unique hl h'
  omega

private theorem D_dvd_prime_mul {n d p : Nat} (hn : 4 ≤ n) (hl : lost n d)
    (hp : Prime p) (hd : p ∣ d) : D n ∣ p * T n := by
  apply D_dvd_iff.mpr
  intro e he hle hs
  by_cases h : pole n e
  · exact Nat.dvd_trans (T_dvd_iff.mp (Nat.dvd_refl (T n)) e he hle h)
      (Nat.dvd_mul_left _ _)
  · have h' := (cancellation hn he).mp ⟨hs, h⟩
    have heq := lost_unique hl h'
    subst e
    have hpos := Nat.div_pos (Nat.le_of_dvd he hd) (Nat.lt_trans (by decide) hp.1)
    have hdiv := lost_below hn hl hpos (Nat.div_lt_self he hp.1)
    exact Nat.mul_div_cancel' hd ▸ Nat.mul_dvd_mul_left p hdiv

private theorem exact_ratio {n d p : Nat} (hn : 4 ≤ n) (hl : lost n d)
    (hp : Prime p) (hd : p ∣ d) (hc : T n < D n) : D n = p * T n := by
  have h := D_dvd_prime_mul hn hl hp hd
  obtain ⟨k, hk⟩ := T_dvd_D n
  rw [hk, Nat.mul_comm p, Nat.mul_dvd_mul_iff_left (T_pos _)] at h
  rcases hp.2 _ h with he | he
  · simp [he] at hk
    omega
  · rw [hk, he, Nat.mul_comm]

/-- An omitted prime power reduces the lcm by precisely its prime base. -/
theorem prime_ratio {n p k : Nat} (hn : 4 ≤ n) (hp : Prime p) (hk : 0 < k)
    (hl : lost n (p ^ k)) : D n = p * T n := by
  have h₁ : 0 < p ^ k := Nat.pow_pos (Nat.lt_trans (by decide) hp.1)
  have h₂ : p ^ k ≤ n := by
    unfold lost at hl
    omega
  have hd : p ∣ p ^ k := by
    simpa using Nat.pow_dvd_pow p (show 1 ≤ k from hk)
  apply exact_ratio hn hl hp hd
  have hle := Nat.le_of_dvd (D_pos n) (T_dvd_D n)
  have hne : T n ≠ D n := by
    intro he
    have h := D_dvd_iff.mp (Nat.dvd_refl (D n)) _ h₁ h₂ ((cancellation hn h₁).mpr hl).1
    rw [← he] at h
    unfold T at h
    obtain ⟨e, he, hel, hf, hdiv⟩ := power_fold hp hk h
    rw [decide_eq_true_eq] at hf
    exact lost_no_multiple hn hl he hel hf hdiv
  omega

/-- The lcm D uses exactly the interval weights and the last two lengths. -/
theorem D_dvd_weights {n m : Nat} (hn : 4 ≤ n) :
    D n ∣ m ↔ (∀ d, 0 < d → d ≤ n - 3 ∨ d ≤ 2 → d ∣ m) ∧
      n - 1 ∣ m ∧ n ∣ m := by
  rw [D_dvd_iff]
  constructor
  · intro h
    refine ⟨?_, h (n - 1) (by omega) (by omega) (.inr (.inr (.inl (Nat.dvd_refl _)))),
      h n (by omega) (by omega) (.inr (.inr (.inr (Nat.dvd_refl _))))⟩
    intro d hd hs
    exact h d hd (by omega) (hs.elim Or.inl (fun h' => .inr (.inl h')))
  · rintro ⟨h, h₁, h₂⟩ d hd _ (hd₁ | hd₂ | hd₃ | hd₄)
    · exact h d hd (.inl hd₁)
    · exact h d hd (.inr hd₂)
    · exact Nat.dvd_trans hd₃ h₁
    · exact Nat.dvd_trans hd₄ h₂

/-- Any strict reduction forces cancellation of a prime power. -/
theorem collapse_iff {n : Nat} (hn : 4 ≤ n) :
    T n < D n ↔ ∃ p k, Prime p ∧ 0 < k ∧ lost n (p ^ k) := by
  constructor
  · intro hc
    have hex : ∃ d, lost n d := by
      apply Classical.byContradiction
      intro h
      have hdiv : D n ∣ T n := by
        apply D_dvd_iff.mpr
        intro d hd hle hs
        apply T_dvd_iff.mp (Nat.dvd_refl (T n)) d hd hle
        exact Classical.byContradiction fun hp => h ⟨d, (cancellation hn hd).mp ⟨hs, hp⟩⟩
      have := Nat.le_of_dvd (T_pos n) hdiv
      omega
    obtain ⟨d, hl⟩ := hex
    have hd : 1 < d := by
      unfold lost at hl
      omega
    obtain ⟨p, hp, hdiv⟩ := prime_factor hd
    have hrs := exact_ratio hn hl hp hdiv hc
    have hall (q : Nat) (hq : Prime q) (hqd : q ∣ d) : p = q := by
      have hqs := exact_ratio hn hl hq hqd hc
      exact Nat.eq_of_mul_eq_mul_right (T_pos n) (hrs.symm.trans hqs)
    obtain ⟨k, hk⟩ := only_prime (show 0 < d by omega) hall
    have hkpos : 0 < k := by
      cases k with
      | zero => simp at hk; omega
      | succ => omega
    exact ⟨p, k, hp, hkpos, hk ▸ hl⟩
  · rintro ⟨p, k, hp, hk, hl⟩
    rw [prime_ratio hn hp hk hl]
    simpa using Nat.mul_lt_mul_of_pos_right hp.1 (T_pos n)

/-- Euclid's argument using the lcm of the first B positive integers. -/
theorem larger_prime (B : Nat) : ∃ p, Prime p ∧ B < p := by
  let f : Nat → Bool := fun _ => true
  have hpos := fold_pos f B
  obtain ⟨p, hp, hdiv⟩ := prime_factor (show 1 < foldLcm f B + 1 by omega)
  refine ⟨p, hp, Nat.lt_of_not_ge ?_⟩
  intro hle
  have h := fold_dvd_iff.mp (Nat.dvd_refl (foldLcm f B)) p
    (Nat.lt_trans (by decide) hp.1) hle rfl
  have h₁ := Nat.dvd_one.mp ((Nat.dvd_add_right h).mp hdiv)
  have := hp.1
  omega

theorem prime_family {p : Nat} (hp : Prime p) (hle : 4 ≤ p) :
    D (2 * p - 1) = p * T (2 * p - 1) := by
  apply prime_ratio (k := 1) (by omega) hp (by decide)
  simp only [lost, Nat.pow_one]
  omega

/-- For each target bound there is a three-run length with larger ratio. -/
theorem unbounded (B : Nat) : ∃ n, 4 ≤ n ∧ B * T n < D n := by
  obtain ⟨p, hp, hle⟩ := larger_prime (B + 3)
  refine ⟨2 * p - 1, by omega, ?_⟩
  rw [prime_family hp (by omega)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (T_pos _)

end PathPeriods.One
