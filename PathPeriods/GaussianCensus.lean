module

public import PathPeriods.CyclotomicDivision

@[expose] public section

namespace PathPeriods.GaussianCensus
open SingleGaussian Polynomial MarkedRoot

variable {M r d K : ℕ} {z : ℂ}

def order (M r K d : ℕ) : ℕ :=
  if 2*K = M*r ∧ d = r+1 ∧ M%d = 0 ∧ K%d = 0 then 2
  else if r < d ∧ ((M+r)%d = r ∧ K%d = 0 ∨
      (M+r)%d = d-1 ∧ (r*(r+1)+2*K)%(2*d) = (r*d)%(2*d)) then 1
  else 0

theorem nonzero (hr : 0 < r) (hm : r ≤ M) (K : ℕ) : G M r - X^K ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  apply at_one_ne_one (hr.trans_le hm) hr
  simp [he]

private theorem small (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d) (hr : r < d) :
    (G M r).eval z = z^K ↔ r ≤ (M+r)%d ∧ Ends ((M+r)%d) r d K := by
  obtain ⟨w,hw,hc⟩ := SingleChord.exists_root hd
  have hp : 0 < d := by omega
  rw [SingleConjugate.eval_pow_iff M r K hp hz hw, Lucas.eval_G hd hw,
    Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, Nat.choose_zero_right, Nat.cast_one, one_mul]
  by_cases hs : r ≤ (M+r)%d
  · rw [ite_eq_left hs, and_iff_right hs]
    exact ends_iff hd hs (Nat.mod_lt _ hp) hw hc K
  · rw [ite_eq_right hs, iff_false_intro hs, false_and, iff_false]
    exact (pow_ne_zero _ (hw.ne_zero hp.ne')).symm

theorem zero_test (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) (hz : IsPrimitiveRoot z d) (K : ℕ) :
    IsRoot (G M r - X^K) z ↔ r < d ∧ ((M+r)%d = r ∧ K%d = 0 ∨
      (M+r)%d = d-1 ∧ (r*(r+1)+2*K)%(2*d) = (r*d)%(2*d)) := by
  rw [IsRoot.def,eval_sub,eval_X_pow,sub_eq_zero]
  by_cases ht : r < d
  · rw [and_iff_right ht,small (by omega) hz ht,Ends,Phase,Nat.ModEq,
      Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨_,⟨he|he,h⟩|h⟩
      · exact .inl ⟨he,h⟩
      · omega
      · exact .inr h
    · rintro (⟨he,h⟩|⟨he,h⟩)
      · exact ⟨he.ge,.inl ⟨.inl he,h⟩⟩
      · exact ⟨by omega,.inr ⟨he,h⟩⟩
  · rw [iff_false_intro ht,false_and,iff_false]
    intro he
    by_cases hd' : 2 ≤ d
    · have := CentreEnds.short_of_eval hd' hz he
      omega
    · have hz' : z = 1 := by simpa [show d = 1 by omega] using hz.pow_eq_one
      rw [hz',one_pow] at he
      exact at_one_ne_one (hr.trans_le hm) hr he

theorem exact_order (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) (hz : IsPrimitiveRoot z d) (K : ℕ) :
    rootMultiplicity z (G M r - X^K) = order M r K d := by
  obtain ⟨hb,he⟩ := CentreOrder.gaussian hr hm hd hz K
  simp only [Nat.dvd_iff_mod_eq_zero] at he
  have hp := (rootMultiplicity_pos (x:=z) (nonzero hr hm K)).trans (zero_test hr hm hd hz K)
  unfold order
  split
  · exact he.mpr ‹_›
  · next hn =>
    have hn' := mt he.mp hn
    split
    · next h => have := hp.mpr h; omega
    · next h => have := mt hp.mp h; omega

theorem division (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) (K : ℕ)
    (p : ℚ[X]) (hp : p.map (algebraMap ℚ ℂ) = G M r - X^K) (n : ℕ) :
    CyclotomicDivision.stops d p n ↔ order M r K d = n := by
  rw [CyclotomicDivision.iff_mult hd (Complex.isPrimitiveRoot_exp d hd.ne')
    p (ne_of_eq_of_ne hp (nonzero hr hm K)),hp,
    exact_order hr hm hd (Complex.isPrimitiveRoot_exp d hd.ne') K]

end PathPeriods.GaussianCensus
