module

public import PathPeriods.MarkedRoot

@[expose] public section

namespace PathPeriods.CentreEnds

open Polynomial SingleGaussian MarkedRoot

variable {A m h d M r k n : ℕ} {z : ℂ}

/-- A nontrivial Lucas binomial precludes a zero, independently of k. -/
theorem short_of_eval (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d)
    (he : (G A m).eval z = z^k) : min A m < d := by
  obtain ⟨w,hw,hc⟩ := SingleChord.exists_root hd
  have hd' : 0 < d := by omega
  rw [SingleConjugate.eval_pow_iff A m k hd' hz hw, Lucas.eval_G hd hw] at he
  by_cases hle : m%d ≤ (A+m)%d
  · rw [ite_eq_left hle] at he
    have hu := ((residue_iff hd hle (Nat.mod_lt _ hd')
      (Nat.div_le_div_right (by omega)) hw hc k).mp he).1
    by_contra hn
    have ha := Nat.div_pos (show d ≤ A by omega) hd'
    have hm := Nat.div_pos (show d ≤ m by omega) hd'
    have ht : A/d + m/d ≤ (A+m)/d := Nat.div_add_div_le_add_div
    omega
  · rw [ite_eq_right hle] at he
    exact (pow_ne_zero _ (hw.ne_zero hd'.ne') he.symm).elim

/-- Keep the exponent independent of the orientation of the rectangle. -/
private theorem short_eval (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d) (hr : r < d) :
    (G M r).eval z = z^k ↔ r ≤ (M+r)%d ∧ Ends ((M+r)%d) r d k := by
  obtain ⟨w,hw,hc⟩ := SingleChord.exists_root hd
  have hp : 0 < d := by omega
  rw [SingleConjugate.eval_pow_iff M r k hp hz hw, Lucas.eval_G hd hw,
    Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, Nat.choose_zero_right, Nat.cast_one, one_mul]
  by_cases hs : r ≤ (M+r)%d
  · rw [ite_eq_left hs, and_iff_right hs]
    exact ends_iff hd hs (Nat.mod_lt _ hp) hw hc k
  · rw [ite_eq_right hs, iff_false_intro hs, false_and, iff_false]
    exact (pow_ne_zero _ (hw.ne_zero hp.ne')).symm

private theorem last_iff (hd : 0 < d) : n%d = d-1 ↔ d ∣ n+1 := by
  have hs := Nat.mod_lt n hd
  rw [← ((Nat.mod_modEq n d).add_right 1).dvd_iff (dvd_refl d)]
  constructor
  · intro he
    rw [show n%d+1 = d by omega]
  · intro he
    have hl := Nat.le_of_dvd (show 0 < n%d+1 by omega) he
    omega

/-- At the residue r the value of G is one. Doubling the exponent
retains the parity constraint when the order is even. -/
private theorem first_parity (hd : 0 < d) (hk : 2*k = M*r) (he : (M+r)%d = r) :
    d ∣ k ↔ Even ((M+r)/d*r) := by
  have hq : (M+r)/d*d = M := by
    have ht := Nat.div_add_mod' (M+r) d
    omega
  have heq : 2*k = d*((M+r)/d*r) := by
    rw [hk, ← Nat.mul_assoc, Nat.mul_comm d, hq]
  rw [← Nat.mul_dvd_mul_iff_left (show 0 < 2 by decide), heq, Nat.mul_comm 2 d,
    Nat.mul_dvd_mul_iff_left hd, even_iff_two_dvd]

/-- At the last residue the signed phase differs from r*d by W*r*d.
The same parity test therefore works even if the two endpoints coincide. -/
private theorem last_parity (hd : 0 < d) (hk : 2*k = M*r) (he : (M+r)%d = d-1) :
    Phase r d k ↔ Even ((M+r)/d*r) := by
  have hq : M+r+1 = (M+r)/d*d+d := by
    have ht := Nat.div_add_mod' (M+r) d
    omega
  have heq : r*(r+1) + 2*k = r*d + d*((M+r)/d*r) := by
    calc
      _ = r*(M+r+1) := by rw [hk]; ring
      _ = _ := by rw [hq]; ring
  rw [Phase, heq, Nat.add_modEq_left_iff, Nat.mul_comm 2 d,
    Nat.mul_dvd_mul_iff_left hd, even_iff_two_dvd]

theorem central_eval (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d)
    (hr : 1 ≤ r) (hs : r < d) (hk : 2*k = M*r) :
    (G M r).eval z = z^k ↔
      (d ∣ M ∨ d ∣ M+r+1) ∧ Even ((M+r)/d*r) := by
  have hp : 0 < d := by omega
  have hf : (M+r)%d = r ↔ d ∣ M := by
    rw [← Nat.add_modEq_right_iff (b := r), Nat.ModEq, Nat.mod_eq_of_lt hs]
  rw [short_eval hd hz hs, Ends]
  constructor
  · rintro ⟨_,⟨he|he,hdiv⟩|⟨he,hphase⟩⟩
    · exact ⟨.inl (hf.mp he), (first_parity hp hk he).mp hdiv⟩
    · omega
    · exact ⟨.inr ((last_iff hp).mp he), (last_parity hp hk he).mp hphase⟩
  · rintro ⟨hdiv|hdiv,hpar⟩
    · have he := hf.mpr hdiv
      exact ⟨he.ge, .inl ⟨.inl he, (first_parity hp hk he).mpr hpar⟩⟩
    · have he := (last_iff hp).mpr hdiv
      exact ⟨by omega, .inr ⟨he, (last_parity hp hk he).mpr hpar⟩⟩

/-- For a central mark and an order in the denominator range, either
endpoint requires the same parity of the block count times the short side. -/
theorem root_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h = m)
    (hd : 2 ≤ d) (_hl : d ≤ A+m) (hz : IsPrimitiveRoot z d) :
    IsRoot (H A m h) z ↔ min A m < d ∧
      (d ∣ max A m ∨ d ∣ A+m+1) ∧ Even ((A+m)/d * min A m) := by
  by_cases hs : min A m < d
  · have hg : G A m = G (max A m) (min A m) := by
      rcases le_total A m with he|he
      · rw [max_eq_right he, min_eq_left he, symmetry]
      · rw [max_eq_left he, min_eq_right he]
    have hk : 2*(h*A) = max A m * min A m := by
      rw [← Nat.mul_assoc, hh]
      rcases le_total A m with he|he
      · rw [max_eq_right he, min_eq_left he]
      · rw [max_eq_left he, min_eq_right he, Nat.mul_comm]
    rw [and_iff_right hs, root_iff_eval, hg,
      central_eval hd hz (by omega) hs hk, show max A m + min A m = A+m by omega]
  · exact iff_of_false (fun e => hs (short_of_eval hd hz (root_iff_eval.mp e))) (fun e => hs e.1)

end PathPeriods.CentreEnds
