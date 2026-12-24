module

public import PathPeriods.MarkedBridge
public import PathPeriods.PathGeometry
public import PathPeriods.Quasi

@[expose] public section

/-!
Exact period for a single reversed edge with noncentral marks. The two
arms have A and m vertices. The shift B can include strict edges on
either arm. The counting identity is a hypothesis of the period results.
-/

noncomputable section

namespace PathPeriods.MarkedPeriod

open Polynomial Poles Quasi MarkedRoot SingleGaussian

variable {A m h B d t p e : ℕ} {ζ : ℂ} {F : PowerSeries ℂ}

private theorem degree_twice (n : ℕ) : 2 * (Q ℂ n).natDegree = n * (n + 1) := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    rw [degree_Q_step, Nat.mul_add, ih]
    ring

theorem degree_allowance (n : ℕ) :
    n * (n - 1) / 2 + n = (Q ℂ n).natDegree := by
  have h := degree_twice n
  have he : n * (n - 1) + 2 * n = n * (n + 1) := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel]; ring
  omega

theorem numerator_ne_zero (B : ℕ) (ha : 1 ≤ A) (hh : 2*h ≠ m) :
    (X : ℂ[X]) ^ B * H A m h ≠ 0 :=
  mul_ne_zero (pow_ne_zero B X_ne_zero) (nonzero ha hh)

/-- The largest shifts on the two arms still give a proper fraction. -/
theorem proper (ha : 1 ≤ A) (hh' : h ≤ m)
    (hB : B ≤ A*(A-1)/2 + m*(m-1)/2) :
    ((X : ℂ[X]) ^ B * H A m h).natDegree < (Q ℂ (A+m)).natDegree := by
  have h₀ : (H A m h).natDegree ≤ A * m := by
    apply le_trans (natDegree_sub_le _ _)
    rw [natDegree_G,natDegree_X_pow,Nat.mul_comm h A]
    exact max_le le_rfl (Nat.mul_le_mul_left A hh')
  refine Nat.lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_X_pow, degree_Q_add, ← degree_allowance, ← degree_allowance]
  omega

/-- A monomial shift cannot affect multiplicity at a root of unity. -/
theorem shifted (B : ℕ) (ha : 1 ≤ A) (hh : 2*h ≠ m)
    (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ (X ^ B * H A m h) = rootMultiplicity ζ (H A m h) := by
  have hn : ¬ IsRoot (X ^ B : ℂ[X]) ζ := by
    rw [IsRoot.def, eval_X_pow]
    exact pow_ne_zero _ (hζ.ne_zero hd.ne')
  rw [rootMultiplicity_mul (numerator_ne_zero B ha hh), rootMultiplicity_eq_zero hn, zero_add]

theorem poles (B : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ (Q ℂ (A+m)) - rootMultiplicity ζ (X ^ B * H A m h) =
      (A+m)/d - zeros A m h d := by
  rw [shifted B ha hh hd hζ]
  exact MarkedRoot.poles ha hm hh hd hζ

open scoped Classical in
/-- Lcm of all pole orders of roots of unity, expressed arithmetically. -/
def T (A m h : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (2*d ≤ A+m ∨ ¬ Endpoint A m h d)) (A+m)

theorem T_pos (A m h : ℕ) : 0 < T A m h := One.fold_pos _ _

theorem T_dvd_iff :
    T A m h ∣ t ↔ ∀ d, 0 < d → d ≤ A+m → (2*d ≤ A+m ∨ ¬ Endpoint A m h d) → d ∣ t := by
  simp only [T, One.fold_dvd_iff, decide_eq_true_eq]

private theorem as_den (hn : 0 < d) :
    den ℂ (d-1) 0 d 0 = Q ℂ d := by
  cases d with
  | zero => omega
  | succ d =>
    rw [Q_step d]
    simp [den, tail, Q]

theorem period_full_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m) (hh' : h ≤ m)
    (hB : B ≤ A*(A-1)/2 + m*(m-1)/2)
    (hF : F * (Q ℂ (A+m) : PowerSeries ℂ) = ((X ^ B * H A m h : ℂ[X]) : PowerSeries ℂ)) :
    HasPeriod (seq F) t ↔ 0 < t ∧ T A m h ∣ t := by
  have h₀ := numerator_ne_zero B ha hh
  have hn : 0 < A+m := by omega
  have test (ht : 0 < t) :
      HasPeriod (seq F) t ↔
        ∀ (d : ℕ) (ζ : ℂ), 0 < d → d ≤ A+m → IsPrimitiveRoot ζ d →
          rootMultiplicity ζ (X ^ B * H A m h) < rootMultiplicity ζ (Q ℂ (A+m)) → d ∣ t := by
    have hc := exists_clearing_iff (a := A+m-1) (m := 0) (n := A+m) (c := 0)
      (by omega) (by omega) hn ht h₀
    rw [as_den hn] at hc
    exact (hasPeriod_iff_clears hF ht h₀ (Q_ne_zero _) (proper ha hh' hB)).trans hc
  rw [T_dvd_iff]
  constructor
  · intro ht
    refine ⟨ht.1,?_⟩
    intro d hd hl hp
    have hζ := Complex.isPrimitiveRoot_exp d hd.ne'
    apply (test ht.1).mp ht d _ hd hl hζ
    rw [shifted B ha hh hd hζ, MarkedRoot.pole_iff ha hm hh hd hζ, and_iff_right hl]
    exact hp
  · rintro ⟨ht,hlcm⟩
    apply (test ht).mpr
    intro d ζ hd hl hζ hp
    rw [shifted B ha hh hd hζ, MarkedRoot.pole_iff ha hm hh hd hζ, and_iff_right hl] at hp
    exact hlcm d hd hl hp

theorem least_period_full (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m) (hh' : h ≤ m)
    (hB : B ≤ A*(A-1)/2 + m*(m-1)/2)
    (hF : F * (Q ℂ (A+m) : PowerSeries ℂ) = ((X ^ B * H A m h : ℂ[X]) : PowerSeries ℂ)) :
    HasPeriod (seq F) (T A m h) ∧ ∀ t, HasPeriod (seq F) t → T A m h ≤ t := by
  refine ⟨(period_full_iff ha hm hh hh' hB hF).mpr ⟨T_pos _ _ _, dvd_refl _⟩, ?_⟩
  exact fun _ ht => Nat.le_of_dvd ht.1 ((period_full_iff ha hm hh hh' hB hF).mp ht).2

/-- Specialization when only the suffix contributes to the shift. -/
theorem period_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m) (hh' : h ≤ m)
    (hB : B ≤ m*(m-1)/2)
    (hF : F * (Q ℂ (A+m) : PowerSeries ℂ) = ((X ^ B * H A m h : ℂ[X]) : PowerSeries ℂ)) :
    HasPeriod (seq F) t ↔ 0 < t ∧ T A m h ∣ t :=
  period_full_iff ha hm hh hh' (Nat.le_trans hB (Nat.le_add_left _ _)) hF

theorem least_period (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m) (hh' : h ≤ m)
    (hB : B ≤ m*(m-1)/2)
    (hF : F * (Q ℂ (A+m) : PowerSeries ℂ) = ((X ^ B * H A m h : ℂ[X]) : PowerSeries ℂ)) :
    HasPeriod (seq F) (T A m h) ∧ ∀ t, HasPeriod (seq F) t → T A m h ≤ t :=
  least_period_full ha hm hh hh' (Nat.le_trans hB (Nat.le_add_left _ _)) hF

/-- The vertex denominator, including the short arms m = 1 and m = 2. -/
theorem D_dvd_iff (ha : 1 ≤ A) (hm : 1 ≤ m) :
    Single.D (A-1) m ∣ t ↔ ∀ d, Intervals.hasSize (A-1) 1 (m-1) d → d ∣ t := by
  simp only [Single.D, One.fold_dvd_iff, decide_eq_true_eq, Intervals.sizes (b := 1) (by decide)]
  constructor
  · intro hl d hs
    exact hl d (by omega) (by omega) (by omega)
  · intro hl d hd hle hs
    exact hl d (by omega)

theorem clears (ha : 1 ≤ A) (hm : 1 ≤ m) :
    (∀ x : PathGeometry.V (A-1) 1 (m-1) → ℝ,
      Geometry.Vertex (PathGeometry.edge (A-1) 1 (m-1)) x → Geometry.Clears t x) ↔
    Single.D (A-1) m ∣ t :=
  PathGeometry.clears_iff.trans (D_dvd_iff ha hm).symm

theorem T_dvd_D (ha : 1 ≤ A) (hm : 1 ≤ m) : T A m h ∣ Single.D (A-1) m := by
  apply T_dvd_iff.mpr
  intro d hd hl htest
  apply (D_dvd_iff ha hm).mp (dvd_refl _)
  by_cases hu : A+m < 2*d
  · rw [size_large ha hm hl hu]
    intro he
    exact (htest.resolve_left (by omega)) (.inr (.inr ⟨by omega,he⟩))
  rw [Intervals.sizes (by decide)]
  omega

/-- Missing supported orders for the shifted numerator. This detects
individual orders and does not require a prime-power hypothesis. -/
theorem missing_iff (B : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    (Intervals.hasSize (A-1) 1 (m-1) d ∧
      rootMultiplicity ζ (Q ℂ (A+m)) ≤ rootMultiplicity ζ (X ^ B * H A m h)) ↔
    Intervals.hasSize (A-1) 1 (m-1) d ∧ A+m < 2*d ∧ Endpoint A m h d := by
  rw [shifted B ha hh hd hζ, ← not_lt, MarkedRoot.pole_iff ha hm hh hd hζ]
  apply and_congr_right
  intro hs
  have hb := (Intervals.sizes (by decide)).mp hs
  rw [and_iff_right (by omega : d ≤ A+m), not_or, not_not, not_le]

private theorem upper_multiple {k : ℕ} (hu : A+m < 2*d) (hdiv : d ∣ k)
    (hk : 0 < k) (hl : k ≤ A+m) : d = k := by
  have h₁ := Nat.le_of_dvd hk hdiv
  have h₂ := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdiv (dvd_refl d)) (by omega)
  omega

/-- For a prime power in the upper half, a multiple in either lcm must
be the order itself. Below that half every order already gives a pole. -/
theorem power_loss_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hp : p.Prime) (he : 0 < e) :
    p ^ e ∣ Single.D (A-1) m ∧ ¬ p ^ e ∣ T A m h ↔
    Intervals.hasSize (A-1) 1 (m-1) (p ^ e) ∧
      A+m < 2*p ^ e ∧ Endpoint A m h (p ^ e) := by
  classical
  have hd : 0 < p ^ e := Nat.pow_pos hp.pos
  constructor
  · rintro ⟨hD,hT⟩
    unfold Single.D at hD
    obtain ⟨k,hk,hle,hsize,hdiv⟩ := One.power_fold (Nat.prime_def.mp hp) he hD
    rw [decide_eq_true_eq] at hsize
    have hb : p ^ e ≤ A+m := (Nat.le_of_dvd hk hdiv).trans (by omega)
    have hx : ¬ (2*p ^ e ≤ A+m ∨ ¬ Endpoint A m h (p ^ e)) :=
      fun ht => hT (T_dvd_iff.mp (dvd_refl _) (p ^ e) hd hb ht)
    rw [not_or, not_le, not_not] at hx
    have hk' := upper_multiple hx.1 hdiv hk (by omega)
    refine ⟨?_,hx⟩
    rw [Intervals.sizes (by decide)]
    omega
  · rintro ⟨hs,hu,hend⟩
    refine ⟨(D_dvd_iff ha hm).mp (dvd_refl _) _ hs,?_⟩
    intro hT
    unfold T at hT
    obtain ⟨k,hk,hle,hpole,hdiv⟩ := One.power_fold (Nat.prime_def.mp hp) he hT
    rw [decide_eq_true_eq, ← upper_multiple hu hdiv hk hle] at hpole
    exact (hpole.resolve_left (by omega)) hend

/-- Expanding support removes the geometric omission d = A. The
remaining alternatives may coincide. -/
theorem power_loss_cases (ha : 1 ≤ A) (hm : 1 ≤ m) (hp : p.Prime) (he : 0 < e) :
    p ^ e ∣ Single.D (A-1) m ∧ ¬ p ^ e ∣ T A m h ↔
    (A < m ∧ p ^ e = m ∧ p ^ e ∣ h*A) ∨
    (p ^ e ≠ A ∧ A+m+1 = 2*p ^ e ∧ Phase (m % p ^ e) (p ^ e) (h*A)) := by
  rw [power_loss_iff ha hm hp he]
  have hd : 0 < p ^ e := Nat.pow_pos hp.pos
  constructor
  · rintro ⟨hs,hu,hend⟩
    have hb := (Intervals.sizes (by decide)).mp hs
    have hne := (size_large ha hm (by omega) hu).mp hs
    rcases hend with h₁|⟨hlen,hph⟩|⟨_,heq⟩
    · exact .inl h₁
    · exact .inr ⟨hne,by omega,hph⟩
    · exact False.elim (hne heq)
  · rintro (⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩)
    · refine ⟨?_,by omega,.inl ⟨h₁,h₂,h₃⟩⟩
      exact (size_large ha hm (by omega) (by omega)).mpr (by omega)
    · exact ⟨(size_large ha hm (by omega) (by omega)).mpr h₁,by omega,
        .inr (.inl ⟨by omega,h₃⟩)⟩

/-- Identify loss from the period lcm with loss at a single primitive
root. All proper multiples are already outside the denominator range. -/
theorem power_loss_lost_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hp : p.Prime) (he : 0 < e) (hζ : IsPrimitiveRoot ζ (p ^ e)) :
    p ^ e ∣ Single.D (A-1) m ∧ ¬ p ^ e ∣ T A m h ↔
      MarkedBridge.Lost A m h (p ^ e) ζ := by
  have hd : 0 < p ^ e := Nat.pow_pos hp.pos
  rw [power_loss_iff ha hm hp he, ← missing_iff 0 ha hm hh hd hζ, shifted 0 ha hh hd hζ]
  rfl

theorem loss_unique {q f : ℕ} (ha : 1 ≤ A) (hm : 1 ≤ m)
    (hh : 2*h ≠ m) (hh' : h ≤ m)
    (hp : p.Prime) (he : 0 < e) (hq : q.Prime) (hf : 0 < f)
    (h₁ : p ^ e ∣ Single.D (A-1) m ∧ ¬ p ^ e ∣ T A m h)
    (h₂ : q ^ f ∣ Single.D (A-1) m ∧ ¬ q ^ f ∣ T A m h) :
    p = q ∧ e = f := by
  have hζ := Complex.isPrimitiveRoot_exp (p ^ e) (Nat.pow_pos hp.pos).ne'
  have hξ := Complex.isPrimitiveRoot_exp (q ^ f) (Nat.pow_pos hq.pos).ne'
  exact MarkedBridge.unique_power ha hm hh' hh hp hq hζ hξ
    ((power_loss_lost_iff ha hm hh hp he hζ).mp h₁)
    ((power_loss_lost_iff ha hm hh hq hf hξ).mp h₂)

/-- One lost prime power lowers the denominator by precisely its base. -/
theorem prime_ratio (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m) (hh' : h ≤ m)
    (hp : p.Prime) (he : 0 < e)
    (hl : p ^ e ∣ Single.D (A-1) m ∧ ¬ p ^ e ∣ T A m h) :
    Single.D (A-1) m = p * T A m h := by
  have hrec : Single.D (A-1) m ∣ p * T A m h := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q f hq hD
    by_cases ht : q ^ f ∣ T A m h
    · exact ht.trans (Nat.dvd_mul_left _ _)
    cases f with
    | zero => simp
    | succ f =>
      obtain ⟨hpq,_⟩ := loss_unique ha hm hh hh' hp he hq (Nat.succ_pos f) hl ⟨hD,ht⟩
      subst q
      have hprev : p ^ f ∣ T A m h := by
        by_contra hne
        have hf : 0 < f := Nat.pos_of_ne_zero (by intro h; subst f; simp at hne)
        have hd := (Nat.pow_dvd_pow p (Nat.le_succ f)).trans hD
        have hu := loss_unique ha hm hh hh' hp hf hp (Nat.succ_pos f) ⟨hd,hne⟩ ⟨hD,ht⟩
        omega
      rw [Nat.pow_succ']
      exact Nat.mul_dvd_mul_left p hprev
  obtain ⟨c,hc⟩ := T_dvd_D (h := h) ha hm
  rw [hc,Nat.mul_comm p,Nat.mul_dvd_mul_iff_left (T_pos _ _ _)] at hrec
  rcases hp.eq_one_or_self_of_dvd _ hrec with h₁|h₁
  · have hD := hl.1
    rw [hc,h₁,Nat.mul_one] at hD
    exact False.elim (hl.2 hD)
  · rw [hc,h₁,Nat.mul_comm]

theorem equal_iff (ha : 1 ≤ A) (hm : 1 ≤ m) :
    Single.D (A-1) m = T A m h ↔
      ¬ ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ Intervals.hasSize (A-1) 1 (m-1) (p ^ e) ∧
        A+m < 2*p ^ e ∧ Endpoint A m h (p ^ e) := by
  constructor
  · rintro heq ⟨p,e,hp,he,hend⟩
    obtain ⟨hD,hT⟩ := (power_loss_iff ha hm hp he).mpr hend
    exact hT (heq ▸ hD)
  · intro hn
    refine Nat.dvd_antisymm ?_ (T_dvd_D ha hm)
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hD
    cases e with
    | zero => simp
    | succ e =>
      by_contra hT
      exact hn ⟨p,e+1,hp,Nat.succ_pos e,(power_loss_iff ha hm hp (Nat.succ_pos e)).mp ⟨hD,hT⟩⟩

/-- For every off-centre marking, the denominator equals the period
or a prime times the period. -/
theorem dichotomy (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m) (hh' : h ≤ m) :
    Single.D (A-1) m = T A m h ∨
      ∃ p : ℕ, Nat.Prime p ∧ Single.D (A-1) m = p * T A m h := by
  by_cases heq : Single.D (A-1) m = T A m h
  · exact .inl heq
  obtain ⟨p,e,hp,he,hend⟩ := not_not.mp (mt (equal_iff ha hm).mpr heq)
  exact .inr ⟨p,hp,prime_ratio ha hm hh hh' hp he ((power_loss_iff ha hm hp he).mpr hend)⟩

end PathPeriods.MarkedPeriod
