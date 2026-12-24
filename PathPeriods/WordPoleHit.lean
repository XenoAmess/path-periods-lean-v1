module

public import PathPeriods.WordFull

@[expose] public section

namespace PathPeriods.WordPoleHit

open Polynomial

/-- A nonvanishing cut numerator retains the pole from the initial chain
or from a complementary cut of size d. -/
theorem hit (w : Word.W) (a d : ℕ) (hd : 0 < d) (z : ℂ) (hz : IsPrimitiveRoot z d)
    (hn : (WordCut.H w (a+w.length+1)).eval z ≠ 0)
    (hs : d ≤ a ∨ ∃ j ∈ Word.cuts w, d+j = a+w.length+1) :
    WordFull.hit a w d := by
  have ho : 0 < WordMoments.order a w d := by
    unfold WordMoments.order
    rcases hs with ha | ⟨j,hj,he⟩
    · exact Nat.add_pos_left (Nat.add_pos_left (Nat.div_pos ha hd) _) _
    · apply Nat.add_pos_right
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
        ⟨hj, by rw [← he, Nat.add_sub_cancel]⟩⟩
  have hp := WordFull.H_ne a w
  have hm : rootMultiplicity z (WordCut.H w (a+w.length+1)) < WordMoments.order a w d := by
    rw [rootMultiplicity_eq_zero (show ¬ IsRoot _ z from hn)]
    exact ho
  rw [WordMoments.integer] at hp hm
  exact (WordTest.pole_test _ _ _ hd hz hp _).mp hm

/-- The period equals the geometric denominator once it contains every
positive prime power dividing an admissible size. -/
theorem eq_of_powers (a : ℕ) (w : Word.W)
    (h : ∀ p i : ℕ, Nat.Prime p → 0 < i →
      (∃ j, Word.size (WordFull.signs a w) j ∧ p^i ∣ j) → p^i ∣ WordFull.T a w) :
    WordFull.T a w = Word.D (WordFull.signs a w) := by
  refine Nat.dvd_antisymm (WordFull.T_dvd_D a w) ((WordGeometry.D_dvd_iff _ _).mpr ?_)
  intro j hj
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p i hp hi
  cases i with
  | zero => simp
  | succ i => exact h p _ hp (Nat.succ_pos i) ⟨j, hj, hi⟩

end PathPeriods.WordPoleHit
