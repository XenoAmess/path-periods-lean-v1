module

public import PathPeriods.CentreCot
public import PathPeriods.CentreSum
public import PathPeriods.CentreEnds

@[expose] public section

noncomputable section

namespace PathPeriods.CentreOrder

open Polynomial SingleGaussian CentreLog

variable {M r K d A m h : ℕ} {z : ℂ}

theorem positive_curve (hm : 0 < M) (hr : 0 < r) (hl : r < d)
    (hz : IsPrimitiveRoot z d) (he : d ∣ M) : 0 < (curve M r z).re := by
  rw [curve, Complex.re_sum]
  apply Finset.sum_pos _ (Finset.nonempty_range_iff.mpr hr.ne')
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hn := CentreSum.pow_ne hz (i := j+1) (by omega) (by omega)
  have hnorm : ‖z^(j+1)‖ = 1 := by rw [norm_pow,hz.norm'_eq_one (by omega),one_pow]
  have hpos : 0 < (g (z^(j+1))).re := CentreCot.re_pos hnorm hn
  have heq : z^(M+j+1) = z^(j+1) := by
    rw [Nat.add_assoc,pow_add,(hz.pow_eq_one_iff_dvd _).mpr he,one_mul]
  rw [heq,← sub_mul]
  have hp : 0 < (((M+j+1:ℕ):ℝ)^2 - ((j+1:ℕ):ℝ)^2) := by
    have hlt : ((j+1:ℕ):ℝ) < ((M+j+1:ℕ):ℝ) := by exact_mod_cast (by omega : j+1 < M+j+1)
    exact sub_pos.mpr (pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide))
  have hf := mul_pos hp hpos
  simpa only [Complex.mul_re, Complex.sub_re, Complex.sub_im, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, sub_self, zero_mul,
    sub_zero] using hf

theorem at_root (hm : 0 < M) (hr : 0 < r) (hd : 2 ≤ d) (hl : r < d)
    (hk : 2*K = M*r) (hz : IsPrimitiveRoot z d)
    (he : (G M r).eval z = z^K) (hen : d ∣ M ∨ d ∣ M+r+1) :
    rootMultiplicity z (G M r - X^K) = if r+1 = d then 2 else 1 := by
  let w := Complex.exp (2 * Real.pi * Complex.I / d)
  have hw : IsPrimitiveRoot w d := Complex.isPrimitiveRoot_exp d (by omega)
  rw [SingleConjugate.mult_eq M r K (by omega : 0 < d) hz hw]
  have hew := (SingleConjugate.eval_pow_iff M r K (by omega : 0 < d) hz hw).mp he
  have hc : (∑ j ∈ Finset.range r, CentreSum.C (w^(j+1))) = 0 ↔ r+1=d :=
    CentreCot.sum_eq_zero_iff hd hr hl
  split
  · next h =>
    have hdm : d ∣ M := by
      rcases hen with h'|h'
      · exact h'
      rw [Nat.add_assoc,h] at h'
      exact (Nat.dvd_add_iff_left (dvd_refl d)).mpr h'
    have hv := CentreSum.left hk hl hw hdm
    rw [hc.mpr h,mul_zero] at hv
    have hp := positive_curve hm hr hl hw hdm
    exact CentreLog.double hl hw hew (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
      (sub_eq_zero.mp hv)) (fun e => by rw [e,Complex.zero_re] at hp; exact lt_irrefl _ hp)
  · next h =>
    apply CentreLog.simple hl hw hew
    intro heq
    have hne := mt hc.mp h
    rcases hen with hdm|hdn
    · have hv := CentreSum.left hk hl hw hdm
      rw [heq,sub_self] at hv
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hne hv.symm
    · have hv := CentreSum.right hk hl hw hdn
      rw [heq,sub_self] at hv
      exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hne hv.symm

theorem eval_one_of_dvd (hz : IsPrimitiveRoot z d) (hr : r < d) (hM : d ∣ M) :
    (G M r).eval z = 1 := by
  obtain ⟨s,rfl⟩ := hM
  induction s with
  | zero => simp [G_zero_left]
  | succ s ih => rw [Nat.mul_succ,eval_shift hz hr,ih]

/-- All roots of unity, without a degree or denominator restriction on d
or any marking assumption on the monomial exponent K. -/
theorem gaussian (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (K : ℕ) :
    rootMultiplicity z (G M r - X^K) ≤ 2 ∧
    (rootMultiplicity z (G M r - X^K) = 2 ↔
      2*K = M*r ∧ d = r+1 ∧ d ∣ M ∧ d ∣ K) := by
  by_cases hk : 2*K = M*r
  · by_cases he : (G M r).eval z = z^K
    · have hd' : 2 ≤ d := by
        by_contra hn
        have hz' : z = 1 := by simpa [show d = 1 by omega] using hz.pow_eq_one
        rw [hz',one_pow] at he
        exact at_one_ne_one (by omega) hr he
      have hrd : r < d := by
        have hv := CentreEnds.short_of_eval hd' hz he
        omega
      have hend := ((CentreEnds.central_eval hd' hz hr hrd hk).mp he).1
      rw [at_root (by omega) hr hd' hrd hk hz he hend]
      split
      · next h =>
        have hM : d ∣ M := by
          rcases hend with h'|h'
          · exact h'
          rw [Nat.add_assoc,h] at h'
          exact (Nat.dvd_add_iff_left (dvd_refl d)).mpr h'
        rw [eval_one_of_dvd hz hrd hM] at he
        exact ⟨le_rfl,iff_of_true rfl ⟨hk,h.symm,hM,(hz.pow_eq_one_iff_dvd _).mp he.symm⟩⟩
      · next h => exact ⟨by decide,iff_of_false (by decide) fun hn => h hn.2.1.symm⟩
    · have hn : ¬ IsRoot (G M r - X^K) z := by
        simpa only [IsRoot.def,eval_sub,eval_X_pow,sub_eq_zero] using he
      rw [rootMultiplicity_eq_zero hn]
      refine ⟨by decide,iff_of_false (by decide) ?_⟩
      rintro ⟨_,h,hM,hK⟩
      exact he ((eval_one_of_dvd hz (by omega) hM).trans
        ((hz.pow_eq_one_iff_dvd K).mpr hK).symm)
  · have hs := SingleRoot.simple_of_reciprocal (reciprocal M r) (real_eval M r)
      hk (hz.norm'_eq_one hd.ne')
    exact ⟨by omega, iff_of_false (by omega) fun h => hk h.1⟩

end PathPeriods.CentreOrder
