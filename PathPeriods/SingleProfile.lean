module

public import PathPeriods.SingleFull
public import PathPeriods.SingleConjugate
public import PathPeriods.SingleResidue
public import PathPeriods.Lucas

@[expose] public section

open Polynomial
noncomputable section

namespace PathPeriods.SingleProfile

open Poles SingleGaussian

variable {a A d m : ℕ} {z : ℂ}

/-- The two residue endpoints. A is the size of the left chain. -/
def Drop (A m d : ℕ) : Prop :=
  (m/d = 0 ∨ m/d = (A+m)/d) ∧ 0 < m%d ∧
  ((A+m)%d = m%d ∨ ((A+m)%d = d-1 ∧ Single.Congruence (m%d) d))

theorem reduce_pow (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d)
    (hr : m%d ≤ (A+m)%d) : z^A = z^((A+m)%d - m%d) := by
  have h (k : ℕ) : z^k = z^(k%d) := by
    calc
      _ = z^(k%d + d*(k/d)) := congrArg (z^·) (Nat.mod_add_div k d).symm
      _ = _ := by rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  apply mul_right_cancel₀ (pow_ne_zero m (hz.ne_zero (by omega)))
  rw [← pow_add, h (A+m), h m, ← pow_add, Nat.sub_add_cancel hr]

theorem root_iff (hA : 0 < A) (hm : 0 < m) (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d) :
    (G A m).eval z = z^A ↔ Drop A m d := by
  obtain ⟨w, hw, hc⟩ := SingleChord.exists_root hd
  rw [SingleConjugate.eval_iff A m hd hz hw, Lucas.eval_G hd hw, Drop]
  have hl := Nat.mod_lt (A+m) (by omega : 0 < d)
  have hu : m/d ≤ (A+m)/d := Nat.div_le_div_right (show m ≤ A+m by omega)
  by_cases hr : m%d ≤ (A+m)%d
  · rw [ite_eq_left hr, reduce_pow hd hw hr, SingleResidue.residue_iff hd hr hl hu hw hc]
    constructor
    · rintro ⟨he,heq|⟨hr',hl',hh⟩⟩
      · refine ⟨he,?_,.inl heq⟩
        have he₁ := Nat.mod_add_div m d
        have he₂ := Nat.mod_add_div (A+m) d
        rcases he with hu|hu
        · rw [hu, Nat.mul_zero] at he₁
          omega
        · rw [hu] at he₁
          omega
      · exact ⟨he,hr',.inr ⟨hl',hh⟩⟩
    · rintro ⟨he,hpos,heq|ht⟩
      · exact ⟨he,.inl heq⟩
      · exact ⟨he,.inr ⟨hpos,ht⟩⟩
  · rw [ite_eq_right hr]
    have := Nat.mod_lt m (by omega : 0 < d)
    exact iff_of_false (Ne.symm (pow_ne_zero A (hw.ne_zero (by omega)))) (by
      rintro ⟨_,_,he|⟨he,_⟩⟩ <;> omega)

open scoped Classical in
/-- The reduced pole multiplicity, including order one and d > A+m. -/
def mult (A m d : ℕ) : ℕ :=
  if Drop A m d then (A+m)/d - 1 else (A+m)/d

theorem at_order_one (A m : ℕ) : mult A m 1 = A+m := by
  unfold mult
  rw [ite_eq_right (by intro h; have hp := h.2.1; omega), Nat.div_one]

theorem poles (hm : 3 ≤ m) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (Q ℂ (a+m+1)) -
      rootMultiplicity z (G (a+1) m - X^(a+1)) = mult (a+1) m d := by
  have hs := SingleRoot.single_edge (reciprocal (a+1) m) (real_eval (a+1) m)
    (Nat.succ_pos a) hm hd hz
  have he := rootMultiplicity_pos (x := z) (SingleClear.numerator_ne_zero a hm)
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero] at he
  rw [Q_mult hd hz, show a+m+1 = a+1+m by omega]
  by_cases heq : d = 1
  · subst d
    have hz' : z = 1 := by simpa using hz.pow_eq_one
    rw [hz', one_pow] at he
    have hn := mt he.mp (at_one_ne_one (Nat.succ_pos a) (by omega : 0 < m))
    rw [hz', at_order_one, Nat.div_one]
    omega
  rw [root_iff (Nat.succ_pos a) (by omega) (by omega) hz] at he
  unfold mult
  split
  · next h =>
      have hp := he.mpr h
      rw [show rootMultiplicity z (G (a+1) m - X^(a+1)) = 1 by omega]
  · next h =>
      have hn := mt he.mp h
      rw [show rootMultiplicity z (G (a+1) m - X^(a+1)) = 0 by omega, Nat.sub_zero]

/-- The multiplicity formula for a rational presentation of the actual counting series. -/
theorem series_poles (a : ℕ) (hm : 3 ≤ m) :
    SingleCount.path a m * (Q ℂ (a+m+1) : PowerSeries ℂ) =
      ((G (a+1) m - X^(a+1) : ℂ[X]) : PowerSeries ℂ) ∧
    ∀ (d : ℕ), 0 < d → ∀ z : ℂ, IsPrimitiveRoot z d →
      rootMultiplicity z (Q ℂ (a+m+1)) -
        rootMultiplicity z (G (a+1) m - X^(a+1)) = mult (a+1) m d :=
  ⟨SingleFull.series a (by omega), fun _ hd _ hz => poles hm hd hz⟩

end PathPeriods.SingleProfile
