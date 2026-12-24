module

public import PathPeriods.WordFull
public import PathPeriods.CyclotomicDivision
public import PathPeriods.ThreeFull

@[expose] public section
noncomputable section

namespace PathPeriods.PathDivision
open Word WordMoments Polynomial Poles

/-- Rational image of the signed cut recurrence, before denominator cancellation. -/
def numerator (a : ℕ) (w : W) := (WordPoly.PZ a w).map (Int.castRingHom ℚ)

theorem image (a : ℕ) (w : W) :
    (numerator a w).map (algebraMap ℚ ℂ) = P a w := by
  rw [numerator, map_map, ← WordPoly.map_PZ]
  congr 1

theorem stops (a : ℕ) (w : W) {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : IsPrimitiveRoot z d) (k : ℕ) :
    CyclotomicDivision.stops d (numerator a w) k ↔ rootMultiplicity z (P a w) = k := by
  rw [CyclotomicDivision.iff_mult hd hz _ (by rw [image]; exact WordSeries.nonzero a w), image]

/-- For each positive order the division process stops exactly once. -/
theorem unique (a : ℕ) (w : W) {d : ℕ} (hd : 0 < d) :
    ∃! k, CyclotomicDivision.stops d (numerator a w) k := by
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  refine ⟨_, (stops a w hd hz _).mpr rfl, ?_⟩
  exact fun k h => ((stops a w hd hz k).mp h).symm

/-- Compare the independent numerator with the first surviving moment, with
truncated subtraction accounting also for orders that disappear completely. -/
theorem multiplicity (a : ℕ) (w : W) {d u r : ℕ} (hd : 0 < d) (hu : 0 < u)
    (hr : CyclotomicDivision.stops d (numerator a w) r) :
    (a+w.length+1)/d - r = u ↔
      ∃ k < min (order a w d) (HZ w (a+w.length+1)).support.card, order a w d = k + u ∧
        (∀ i < k, ¬ 0 < IntegerTest.energy (HZ w (a+w.length+1)).support
          (HZ w (a+w.length+1)).coeff id d i) ∧
        0 < IntegerTest.energy (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k := by
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  have h := WordTest.same_pole (WordExpansion.expand a w)
    (WordSeries.nonzero a w) (den_ne_zero a w) (Complex.exp (2 * Real.pi * Complex.I / d))
  rw [← WordMoments.pole_iff a w hd hu hz (WordFull.H_ne a w), ← h, Q_mult hd hz,
    (stops a w hd hz _).mp hr]

theorem paths : (∑ i ∈ Finset.range 10, Fintype.card (Fin i → Bool)) = 1023 := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  decide +kernel

end PathPeriods.PathDivision
