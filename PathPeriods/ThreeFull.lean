module

public import PathPeriods.ThreeSeries
public import PathPeriods.Reverse

@[expose] public section

namespace PathPeriods.ThreeFull

open Polynomial hiding factor
open Fibres ThreeSeries ThreeNumerator Quasi Poles

noncomputable section

/-- The period uses integer moments of the collected, specialized numerator. -/
def T (a b c : ℕ) : ℕ :=
  IntegerTest.period (HZ a b c).support (HZ a b c).coeff id a (b+c) (a+(b+c)+1) c

def D (a b c : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (d ≤ max a (b+c) ∨ a+b+1 ≤ d)) (a+b+c+1)

theorem D_pos (a b c : ℕ) : 0 < D a b c := One.fold_pos _ _
theorem T_pos (a b c : ℕ) : 0 < T a b c := One.fold_pos _ _

theorem D_dvd_iff {a b c t : ℕ} (hb : 1 ≤ b) :
    D a b c ∣ t ↔ ∀ k, Intervals.hasSize a b c k → k ∣ t := by
  simp only [D, One.fold_dvd_iff, decide_eq_true_eq, Intervals.sizes hb]
  constructor
  · intro h k hk
    exact h k (by omega) (by omega) (by omega)
  · intro h k hl hu he
    exact h k (by omega)

theorem clears {a b c t : ℕ} (hb : 1 ≤ b) :
    Reverse.ClearsAll (word a b c) t ↔ D a b c ∣ t :=
  (Reverse.transport_clears (Reverse.wordIndex a b c) (Reverse.word_edge a b c) t).symm.trans
    (PathGeometry.clears_iff.trans (D_dvd_iff hb).symm)

theorem period_iff (a b c t : ℕ) :
    HasPeriod (Reverse.counts (word a b c)) t ↔ 0 < t ∧ T a b c ∣ t := by
  have hseq : Reverse.counts (word a b c) = seq (F a b c) :=
    funext fun i => (ThreeSeries.coeff a b c i).symm
  rw [hseq]
  have hp := ThreeSeries.nonzero a b c
  have hg := ThreeNumerator.proper a b c
  have hF := ThreeSeries.series a b c
  rw [integer] at hp hg hF
  have main (ht : 0 < t) := IntegerTest.period_iff (HZ a b c).support (HZ a b c).coeff id
    (a := a) (m := b+c) (n := a+(b+c)+1) (c := c) (by omega) (by omega) (by omega) ht hp hg hF
  exact ⟨fun h => ⟨h.1,(main h.1).mp h⟩, fun h => (main h.1).mpr h.2⟩

theorem pole_iff {a b c d u : ℕ} (hd : 0 < d) (hu : 0 < u) {z : ℂ}
    (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c) = u ↔
    ∃ k < min (IntegerTest.order a (b+c) (a+(b+c)+1) c d) (HZ a b c).support.card,
      IntegerTest.order a (b+c) (a+(b+c)+1) c d = k + u ∧
      (∀ i < k, ¬ 0 < IntegerTest.energy (HZ a b c).support (HZ a b c).coeff id d i) ∧
      0 < IntegerTest.energy (HZ a b c).support (HZ a b c).coeff id d k := by
  have hp := ThreeSeries.nonzero a b c
  rw [integer] at hp ⊢
  exact IntegerTest.pole_iff _ _ _ hd hu (by omega) hz hp

theorem T_dvd_D {a b c : ℕ} (hb : 1 ≤ b) : T a b c ∣ D a b c := by
  simp only [T, IntegerTest.period, One.fold_dvd_iff, decide_eq_true_eq]
  rintro d hd hl ⟨k,hk,_⟩
  have he := (lt_min_iff.mp hk).1
  unfold IntegerTest.order at he
  have hs := (D_dvd_iff hb).mp (dvd_refl (D a b c))
  by_cases h : d ≤ max a (b+c)
  · exact hs d ((Intervals.sizes hb).mpr (.inl ⟨hd,h⟩))
  rw [Nat.div_eq_of_lt (show a < d by omega),
    Nat.div_eq_of_lt (show b+c < d by omega)] at he
  have hj := (Nat.div_lt_iff_lt_mul hd).mp
    (show (a+(b+c)+1-(c+1))/d < (a+(b+c)+1)/d by omega)
  have hu := Nat.div_mul_le_self (a+(b+c)+1) d
  exact dvd_trans (dvd_mul_left d ((a+(b+c)+1)/d))
    (hs _ ((Intervals.sizes hb).mpr (.inr ⟨by omega,by omega⟩)))

/-- A maximal prime power must disappear at every candidate multiple. -/
def Lost (a b c : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 0 < (D a b c).factorization p ∧
    ∀ d, 0 < d → d ≤ a+(b+c)+1 → p^(D a b c).factorization p ∣ d →
      ¬ IntegerTest.witness (HZ a b c).support (HZ a b c).coeff id a (b+c) (a+(b+c)+1) c d

theorem collapse_iff {a b c : ℕ} (hb : 1 ≤ b) : T a b c < D a b c ↔ Lost a b c := by
  have ht := T_pos a b c
  have hd := D_pos a b c
  constructor
  · intro h
    have hnd : ¬ D a b c ∣ T a b c := fun he => h.not_ge (Nat.le_of_dvd ht he)
    rw [← Nat.factorization_prime_le_iff_dvd hd.ne' ht.ne'] at hnd
    push Not at hnd
    obtain ⟨p,hp,he⟩ := hnd
    refine ⟨p,hp,by omega,?_⟩
    intro d hl hu hm hw
    have hdiv : d ∣ T a b c := One.fold_dvd_iff.mp (dvd_refl (T a b c)) d hl hu
      (decide_eq_true hw)
    exact he.not_ge ((hp.pow_dvd_iff_le_factorization ht.ne').mp (dvd_trans hm hdiv))
  · rintro ⟨p,hp,hk,hw⟩
    refine lt_of_le_of_ne (Nat.le_of_dvd hd (T_dvd_D hb)) ?_
    intro he
    have hpow : p ^ (D a b c).factorization p ∣ T a b c := he.symm ▸ Nat.ordProj_dvd _ _
    have hp' : One.Prime p := ⟨hp.one_lt,hp.eq_one_or_self_of_dvd⟩
    obtain ⟨d,hl,hu,hh,hm⟩ := One.power_fold hp' hk hpow
    exact hw d hl hu hm (of_decide_eq_true hh)

/-- One statement binds the geometric denominator, least period of the actual
slice counts and the integer test to the same input orientation. -/
def Solves (ss : List Bool) (a b c : ℕ) : Prop :=
  (0 < D a b c ∧ ∀ d, Reverse.ClearsAll ss d ↔ D a b c ∣ d) ∧
  (∀ t, HasPeriod (Reverse.counts ss) t ↔ 0 < t ∧ T a b c ∣ t) ∧
  HasPeriod (Reverse.counts ss) (T a b c) ∧
  (∀ t, HasPeriod (Reverse.counts ss) t → T a b c ≤ t) ∧
  T a b c ∣ D a b c ∧
  ((∃ t, HasPeriod (Reverse.counts ss) t ∧ t < D a b c) ↔ Lost a b c)

theorem direct (a b c : ℕ) (hb : 1 ≤ b) : Solves (word a b c) a b c := by
  have h := (period_iff a b c _).mpr ⟨T_pos a b c,dvd_refl _⟩
  have hl (t : ℕ) (ht : HasPeriod (Reverse.counts (word a b c)) t) : T a b c ≤ t :=
    Nat.le_of_dvd ht.1 ((period_iff a b c t).mp ht).2
  refine ⟨⟨D_pos _ _ _,fun _ => clears hb⟩, period_iff a b c, h, hl, T_dvd_D hb, ?_⟩
  rw [← collapse_iff hb]
  exact ⟨fun ⟨t,ht,he⟩ => lt_of_le_of_lt (hl t ht) he, fun he => ⟨_,h,he⟩⟩

theorem dual (a b c : ℕ) (hb : 1 ≤ b) : Solves (Reverse.dual (word a b c)) c b a := by
  have h := direct c b a hb
  unfold Solves at h ⊢
  rw [Reverse.dual_counts]
  exact ⟨⟨D_pos _ _ _,fun d => (Reverse.dual_sizes_iff a b c d).trans (D_dvd_iff hb).symm⟩,h.2⟩

end
end PathPeriods.ThreeFull
