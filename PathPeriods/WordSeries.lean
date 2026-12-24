module

public import PathPeriods.WordCount
public import PathPeriods.WordPoly
public import PathPeriods.WordVector

@[expose] public section

noncomputable section

namespace PathPeriods.WordSeries

open Polynomial Word Poles SingleGaussian

/-- With the joining edge removed, the two denominators combine by
the Gaussian polynomial for the two block sizes. -/
private theorem free (a : ℕ) (w : W)
    (hw : F 0 w * (Q ℂ (w.length+1) : PowerSeries ℂ) = (P 0 w : PowerSeries ℂ)) :
    F a [] * F 0 w * (Q ℂ (a+1+(w.length+1)) : PowerSeries ℂ) =
      ((G (a+1) (w.length+1) * P 0 w : ℂ[X]) : PowerSeries ℂ) := by
  rw [← product, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul]
  trans (G (a+1) (w.length+1) : PowerSeries ℂ) *
    (F a [] * (Q ℂ (a+1) : PowerSeries ℂ)) * (F 0 w * (Q ℂ (w.length+1) : PowerSeries ℂ))
  · ac_rfl
  · rw [WordCount.nil, hw, mul_one]

/-- Clear the generating series for every marked path, including an
arbitrary weak initial chain, starting at coefficient zero. -/
theorem series (a : ℕ) (w : W) :
    F a w * (Q ℂ (a+w.length+1) : PowerSeries ℂ) = (P a w : PowerSeries ℂ) := by
  induction w generalizing a with
  | nil => rw [P, Polynomial.coe_one]; exact WordCount.nil a
  | cons e w ih =>
    rw [List.length_cons, show a+(w.length+1)+1 = a+1+(w.length+1) by omega]
    have hp (b : Bool) :
        F a ((true,b)::w) * (Q ℂ (a+1+(w.length+1)) : PowerSeries ℂ) =
          ((X^((a+1)*b.toNat) * P (a+1) w : ℂ[X]) : PowerSeries ℂ) := by
      rw [WordCount.plus, mul_assoc, ← Nat.add_assoc, ih, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_X]
    obtain ⟨s,b⟩ := e
    cases s with
    | true => rw [P]; exact hp b
    | false =>
      have hw := ih 0
      rw [Nat.zero_add] at hw
      rw [eq_sub_of_add_eq (WordCount.split a b w), sub_mul, free a w hw, hp,
        P, Polynomial.coe_sub]

theorem nonzero (a : ℕ) (w : W) : P a w ≠ 0 := by
  intro h
  have he := series a w
  rw [h, Polynomial.coe_zero] at he
  exact mul_ne_zero (WordPoly.nonzero a w)
    (fun hz => Q_ne_zero _ (Polynomial.coe_eq_zero_iff.mp hz)) he

/-- For weak edges this clears the original sequence of path counts. -/
theorem weak_series (s : List Bool) :
    PowerSeries.mk (Reverse.counts s) * (Q ℂ (s.length+1) : PowerSeries ℂ) =
      (P 0 (weak s) : PowerSeries ℂ) := by
  have he : PowerSeries.mk (Reverse.counts s) = F 0 (weak s) := by
    apply PowerSeries.ext
    intro N
    rw [PowerSeries.coeff_mk, ← WordVector.weak]
    rfl
  rw [he]
  simpa only [Nat.zero_add, weak, List.length_map] using series 0 (weak s)

end PathPeriods.WordSeries
