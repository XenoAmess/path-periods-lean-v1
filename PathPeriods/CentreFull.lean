module

public import PathPeriods.CentreOrder
public import PathPeriods.CentreMissing
public import PathPeriods.MarkedFull

@[expose] public section

noncomputable section

namespace PathPeriods.CentreFull

open Polynomial Poles Quasi MarkedRoot SingleGaussian CentreRatio CentreMissing

variable {A m h B d t p e : ℕ} {ζ : ℂ} {F : PowerSeries ℂ}

theorem multiplicity (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h=m)
    (hd : 0 < d) (hl : d ≤ A+m) (hz : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ (H A m h) = CentreMissing.zeros A m d := by
  unfold CentreMissing.zeros
  split
  · next hc =>
    have hroot := (CentreEnds.root_iff ha hm hh hc.1 hl hz).mpr hc.2
    have hg : G A m = G (max A m) (min A m) := by
      rcases le_total A m with he|he
      · rw [max_eq_right he,min_eq_left he,symmetry]
      · rw [max_eq_left he,min_eq_right he]
    have hk : 2*(h*A) = max A m * min A m := by
      rw [← Nat.mul_assoc,hh]
      rcases le_total A m with he|he
      · rw [max_eq_right he,min_eq_left he]
      · rw [max_eq_left he,min_eq_right he,Nat.mul_comm]
    rw [root_iff_eval,hg] at hroot
    rw [H,hg]
    exact CentreOrder.at_root (by omega) (by omega) hc.1 hc.2.1 hk hz hroot
      (by rw [show max A m + min A m = A+m by omega]; exact hc.2.2.1)
  · next hc =>
    apply rootMultiplicity_eq_zero
    by_cases h2 : 2 ≤ d
    · exact fun hroot => hc ⟨h2,(CentreEnds.root_iff ha hm hh h2 hl hz).mp hroot⟩
    · have h1 : ζ = 1 := by simpa [show d = 1 by omega] using hz.pow_eq_one
      rw [h1]
      exact at_one ha hm

theorem numerator_ne_zero (B : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ m) :
    (X : ℂ[X]) ^ B * H A m h ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero B X_ne_zero) ?_
  intro e
  exact at_one ha hm (h := h) (by rw [e]; simp)

theorem pole_iff (B : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h=m)
    (hd : 0 < d) (hl : d ≤ A+m) (hz : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ (X^B * H A m h) < rootMultiplicity ζ (Q ℂ (A+m)) ↔
      (m < A → d ≠ A) ∧ ¬ Missing A m d := by
  have hn : ¬ IsRoot (X ^ B : ℂ[X]) ζ := by
    rw [IsRoot.def, eval_X_pow]
    exact pow_ne_zero _ (hz.ne_zero hd.ne')
  rw [rootMultiplicity_mul (numerator_ne_zero B ha hm),rootMultiplicity_eq_zero hn,
    zero_add, multiplicity ha hm hh hd hl hz,Q_mult hd hz]
  exact CentreMissing.pole_iff ha hm (even_iff_two_dvd.mpr ⟨h,hh.symm⟩) hd hl

open scoped Classical in
def T (A m : ℕ) : ℕ :=
  One.foldLcm (fun d => decide ((m < A → d ≠ A) ∧ ¬ Missing A m d)) (A+m)

theorem period (A m : ℕ) : Period A m (T A m) := by
  simp only [Period,T,One.fold_dvd_iff,decide_eq_true_eq,and_imp,implies_true]

private theorem as_den (hn : 0 < d) :
    den ℂ (d-1) 0 d 0 = Q ℂ d := by
  cases d with
  | zero => omega
  | succ d =>
    rw [Q_step d]
    simp [den, tail, Q]

theorem period_full_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h = m)
    (hB : B ≤ A*(A-1)/2 + m*(m-1)/2)
    (hF : F * (Q ℂ (A+m) : PowerSeries ℂ) = ((X ^ B * H A m h : ℂ[X]) : PowerSeries ℂ)) :
    HasPeriod (seq F) t ↔ 0 < t ∧ T A m ∣ t := by
  have h₀ := numerator_ne_zero (h := h) B ha hm
  have hn : 0 < A+m := by omega
  have test (ht : 0 < t) :
      HasPeriod (seq F) t ↔
        ∀ (d : ℕ) (ζ : ℂ), 0 < d → d ≤ A+m → IsPrimitiveRoot ζ d →
          rootMultiplicity ζ (X ^ B * H A m h) < rootMultiplicity ζ (Q ℂ (A+m)) → d ∣ t := by
    have hc := exists_clearing_iff (a := A+m-1) (m := 0) (n := A+m) (c := 0)
      (by omega) (by omega) hn ht h₀
    rw [as_den hn] at hc
    exact (hasPeriod_iff_clears hF ht h₀ (Q_ne_zero _) (MarkedPeriod.proper ha (show h ≤ m by omega) hB)).trans hc
  rw [period A m t]
  constructor
  · intro ht
    refine ⟨ht.1,?_⟩
    intro d hd hl hs hp
    have hζ := Complex.isPrimitiveRoot_exp d hd.ne'
    apply (test ht.1).mp ht d _ hd hl hζ
    exact (pole_iff B ha hm hh hd hl hζ).mpr ⟨hs,hp⟩
  · rintro ⟨ht,hlcm⟩
    apply (test ht).mpr
    intro d ζ hd hl hζ hp
    rw [pole_iff B ha hm hh hd hl hζ] at hp
    exact hlcm d hd hl hp.1 hp.2

open MarkedCount MarkedFull

theorem from_labels {u v : List Bool} {b : Bool} (hh : 2*MarkedCount.h b v = v.length+1) :
    HasPeriod (counts u b v) t ↔ 0 < t ∧ T (u.length+1) (v.length+1) ∣ t := by
  rw [sequence_eq]
  exact period_full_iff (Nat.succ_pos _) (Nat.succ_pos _) hh
    (Nat.add_le_add (B_le u) (B_le v)) (series u b v)

theorem least {u v : List Bool} {b : Bool} (hh : 2*MarkedCount.h b v = v.length+1) :
    let s := T (u.length+1) (v.length+1)
    HasPeriod (counts u b v) s ∧ ∀ t, HasPeriod (counts u b v) t → s ≤ t := by
  dsimp only
  refine ⟨(from_labels hh).mpr ⟨period_pos (Nat.succ_pos _) (period _ _),dvd_refl _⟩,?_⟩
  intro t ht
  have h := (from_labels hh).mp ht
  exact Nat.le_of_dvd h.1 h.2

theorem classification {u v : List Bool} {b : Bool} (hh : 2*MarkedCount.h b v = v.length+1) :
    let s := T (u.length+1) (v.length+1)
    let D := Single.D u.length (v.length+1)
    HasPeriod (counts u b v) s ∧ (∀ t, HasPeriod (counts u b v) t → s ≤ t) ∧
      (D/s = 1 ∨ Nat.Prime (D/s)) ∧ (∀ p, Nat.Prime p →
        (D/s = p ↔ Even (min (u.length+1) (v.length+1)) ∧
          ∃ e : ℕ, 0 < e ∧ Missing (u.length+1) (v.length+1) (p^e))) := by
  have hm : Even (v.length+1) := even_iff_two_dvd.mpr ⟨_,hh.symm⟩
  have ht := period (u.length+1) (v.length+1)
  exact ⟨(least (u := u) hh).1,(least (u := u) hh).2,
    dichotomy (Nat.succ_pos _) (Nat.succ_pos _) hm ht,
    fun _ hp => ratio_iff (Nat.succ_pos _) (Nat.succ_pos _) hm ht hp⟩

theorem unbounded (hm : 1 ≤ m) (he : Even m) (k : ℕ) :
    ∃ a : ℕ, 2*(m+1) ≤ a ∧ k < Single.D a m / T (a+1) m := by
  obtain ⟨a,ha,hp⟩ := CentreRatio.unbounded hm he k
  exact ⟨a,ha,hp _ (period _ _)⟩

theorem examples :
    (∀ d, Missing 2 6 d ↔ d = 3 ∨ d = 6) ∧ Single.D 1 6 / T 2 6 = 3 ∧
    (∀ d, Missing 1 4 d ↔ d = 2) ∧ 4 ∣ T 1 4 ∧ Single.D 0 4 / T 1 4 = 1 :=
  ⟨(six_two (period _ _)).1,(six_two (period _ _)).2,four_one (period _ _)⟩

end PathPeriods.CentreFull
