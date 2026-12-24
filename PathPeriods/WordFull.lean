module

public import PathPeriods.WordTest
public import PathPeriods.WordSeries
public import PathPeriods.WordExpansion
public import PathPeriods.WordMoments
public import PathPeriods.WordGeometry
public import PathPeriods.WordVector
public import PathPeriods.IdealRegular

@[expose] public section
noncomputable section

namespace PathPeriods.WordFull

open Polynomial Poles Quasi Word
open scoped Classical

def signs (a : ℕ) (w : W) := (prepend a w).map Prod.fst

def hit (a : ℕ) (w : W) (d : ℕ) : Prop :=
  ∃ k < min (WordMoments.order a w d) (WordMoments.HZ w (a+w.length+1)).support.card,
    0 < IntegerTest.energy (WordMoments.HZ w (a+w.length+1)).support
      (WordMoments.HZ w (a+w.length+1)).coeff id d k

def T (a : ℕ) (w : W) := One.foldLcm (fun d => decide (hit a w d)) (a+w.length+1)

theorem T_pos (a : ℕ) (w : W) : 0 < T a w := One.fold_pos _ _

theorem H_ne (a : ℕ) (w : W) : WordCut.H w (a+w.length+1) ≠ 0 := by
  have hne := mul_ne_zero (WordSeries.nonzero a w) (WordMoments.den_ne_zero a w)
  rw [WordExpansion.expand] at hne
  exact left_ne_zero_of_mul hne

theorem pole_iff {a : ℕ} {w : W} {d : ℕ} {z : ℂ} (hd : 0 < d)
    (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (P a w) < rootMultiplicity z (Q ℂ (a+w.length+1)) ↔ hit a w d := by
  have he := WordTest.same_pole (WordExpansion.expand a w)
    (WordSeries.nonzero a w) (WordMoments.den_ne_zero a w) z
  have ht : rootMultiplicity z (P a w) < rootMultiplicity z (Q ℂ (a+w.length+1)) ↔
      rootMultiplicity z (WordCut.H w (a+w.length+1)) < rootMultiplicity z (WordCut.den a w) := by omega
  rw [ht,WordMoments.den_mult a w hd hz]
  have hn := H_ne a w
  rw [WordMoments.integer] at hn ⊢
  exact WordTest.pole_test _ _ _ hd hz hn _

theorem period_iff (a : ℕ) (w : W) (t : ℕ) :
    HasPeriod (seq (F a w)) t ↔ 0 < t ∧ T a w ∣ t := by
  have main (ht : 0 < t) := WordTest.period_iff (Nat.succ_pos _) ht
    (WordSeries.nonzero a w) (WordSeries.series a w) (WordPoly.proper a w)
  simp only [T,One.fold_dvd_iff,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro d hd hu hh
    have hz := Complex.isPrimitiveRoot_exp d hd.ne'
    exact (main h.1).mp h d _ hd hu hz ((pole_iff hd hz).mpr hh)
  · rintro ⟨ht,h⟩
    apply (main ht).mpr
    intro d z hd hu hz hp
    exact h d hd hu ((pole_iff hd hz).mp hp)

theorem supported {a : ℕ} {w : W} {d : ℕ} (hd : 0 < d) (h : hit a w d) :
    ∃ j, Word.size (signs a w) j ∧ d ∣ j := by
  by_contra hn
  let z := Complex.exp (2 * Real.pi * Complex.I / d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hs : IdealCount.Reg z (F a w) := by
    have hv : F a w = F 0 (prepend a w) := by simp [F,prepend]
    rw [hv,WordVector.series]
    apply IdealRegular.regular _ (by intro i j _ _; simp) hd hz
    intro J hne hi hc hdiv
    exact hn ⟨J.card,(WordGeometry.size_iff _ _).mpr ⟨J,hne,hi,hc,rfl⟩,hdiv⟩
  exact ((pole_iff hd hz).mpr h).not_ge
    (WordTest.no_pole hs (WordSeries.series a w) (WordSeries.nonzero a w))

theorem T_dvd_D (a : ℕ) (w : W) : T a w ∣ D (signs a w) := by
  simp only [T,One.fold_dvd_iff,decide_eq_true_eq]
  intro d hd _ hh
  obtain ⟨j,hj,hdiv⟩ := supported hd hh
  exact dvd_trans hdiv (WordGeometry.size_dvd_D hj)

/-- A maximal prime power must disappear at every candidate multiple. -/
def Lost (a : ℕ) (w : W) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
    ∀ d, 0 < d → d ≤ a+w.length+1 → p^(D (signs a w)).factorization p ∣ d →
      ¬ hit a w d

theorem collapse_iff (a : ℕ) (w : W) : T a w < D (signs a w) ↔ Lost a w := by
  have ht := T_pos a w
  have hd := WordGeometry.D_pos (signs a w)
  constructor
  · intro h
    have hnd : ¬ D (signs a w) ∣ T a w := fun he => h.not_ge (Nat.le_of_dvd ht he)
    rw [← Nat.factorization_prime_le_iff_dvd hd.ne' ht.ne'] at hnd
    push Not at hnd
    obtain ⟨p,hp,he⟩ := hnd
    refine ⟨p,hp,by omega,?_⟩
    intro d hl hu hm hw
    have hdiv : d ∣ T a w := One.fold_dvd_iff.mp (dvd_refl (T a w)) d hl hu
      (decide_eq_true hw)
    exact he.not_ge ((hp.pow_dvd_iff_le_factorization ht.ne').mp (dvd_trans hm hdiv))
  · rintro ⟨p,hp,hk,hw⟩
    refine lt_of_le_of_ne (Nat.le_of_dvd hd (T_dvd_D a w)) ?_
    intro he
    have hpow : p ^ (D (signs a w)).factorization p ∣ T a w := he.symm ▸ Nat.ordProj_dvd _ _
    have hp' : One.Prime p := ⟨hp.one_lt,hp.eq_one_or_self_of_dvd⟩
    obtain ⟨d,hl,hu,hh,hm⟩ := One.power_fold hp' hk hpow
    exact hw d hl hu hm (of_decide_eq_true hh)

/-- The same input fixes the closed slice and all marked counts. -/
def Solves (s : List Bool) (f : ℕ → ℂ) (a : ℕ) (w : W) : Prop :=
  (0 < D s ∧ ∀ d, Reverse.ClearsAll s d ↔ D s ∣ d) ∧
  (∀ t, HasPeriod f t ↔ 0 < t ∧ T a w ∣ t) ∧
  HasPeriod f (T a w) ∧ (∀ t, HasPeriod f t → T a w ≤ t) ∧
  T a w ∣ D s ∧ ((∃ t, HasPeriod f t ∧ t < D s) ↔ Lost a w)

theorem marked (a : ℕ) (w : W) : Solves (signs a w) (seq (F a w)) a w := by
  have h := (period_iff a w _).mpr ⟨T_pos a w,dvd_refl _⟩
  have hl (t : ℕ) (ht : HasPeriod (seq (F a w)) t) : T a w ≤ t :=
    Nat.le_of_dvd ht.1 ((period_iff a w t).mp ht).2
  refine ⟨⟨WordGeometry.D_pos _,WordGeometry.clears _⟩,period_iff a w,h,hl,T_dvd_D a w,?_⟩
  rw [← collapse_iff a w]
  exact ⟨fun ⟨t,ht,he⟩ => lt_of_le_of_lt (hl t ht) he,fun he => ⟨_,h,he⟩⟩

theorem weak (s : List Bool) : Solves s (Reverse.counts s) 0 (Word.weak s) := by
  have h := marked 0 (Word.weak s)
  rw [WordVector.weak,show signs 0 (Word.weak s) = s by
    simp [signs,prepend,Word.weak,Function.comp_def]] at h
  exact h

end PathPeriods.WordFull
