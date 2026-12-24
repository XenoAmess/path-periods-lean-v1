module

public import PathPeriods.WordSecond
public import PathPeriods.WordAbove
public import PathPeriods.CentreFull

@[expose] public section
noncomputable section

namespace PathPeriods.WordSecondPole

open Word WordFull WordSub Polynomial

private theorem plus (a : ℕ) (u : List Bool) :
    P a (block true u) = X^(a * mass u + WordSecond.weight u) := by
  induction u generalizing a with
  | nil => simp [block, P, mass, WordSecond.weight]
  | cons b u ih =>
    change P a ((true,b)::block true u) = _
    rw [P, ih, ← pow_add, WordSecond.weight,
      show mass (b::u) = b.toNat + mass u by simp [mass]]
    congr 1
    ring

/-- The positive tail contributes a monomial to the centred numerator. -/
theorem numerator (a : ℕ) (b : Bool) (u : List Bool) :
    P a ((false,b)::block true u) =
      X^WordSecond.weight u * MarkedRoot.H (a+1) (u.length+1) ((!b).toNat + mass u) := by
  rw [P, block_length, plus, plus, Nat.zero_mul, Nat.zero_add, MarkedRoot.H, mul_sub,
    mul_comm (SingleGaussian.G _ _), ← pow_add, ← pow_add]
  congr 2
  ring

/-- Among supported orders, only the half-order can be lost in the second family. -/
theorem criterion (w : Word.W) (hw : InSecond w) (a d : ℕ) (ha : 2*(w.length+1) ≤ a)
    (hd : 0 < d) (hs : ∃ j, Word.size (signs a w) j ∧ d ∣ j) :
    hit a w d ↔ a+w.length+2 ≠ 2*d := by
  obtain ⟨b,u,rfl,hh⟩ := hw
  have hb : d ≤ a+1+(u.length+1) ∧ d ≠ a+1 := by
    by_cases h : a < d
    · obtain ⟨j,hj,he⟩ := WordAbove.above _ a d (by omega) h hs
      rw [cuts] at hj
      have hl := WordCut.le hj
      simp only [List.length_cons, block_length] at he hl
      omega
    · omega
  simp only [List.length_cons, block_length] at ha ⊢
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  rw [← WordFull.pole_iff hd hz, numerator, List.length_cons, block_length,
    show a+(u.length+1)+1 = a+1+(u.length+1) by omega,
    CentreFull.pole_iff _ (Nat.succ_pos _) (Nat.succ_pos _) hh hd hb.1 hz,
    CentreRatio.long_missing ha, and_iff_right (fun _ => hb.2)]
  omega

end PathPeriods.WordSecondPole
