module

public import PathPeriods.WordStable

@[expose] public section
noncomputable section

namespace PathPeriods.WordAllOrders

open Polynomial Word WordArray WordFull WordSub WordStable

/-- The original array counts terms before equal exponents are collected. -/
def h (w : W) := (cells (shifted w)).card

theorem sparse (w : W) (a : ℕ) {z : ℂ} (hz : z ≠ 0) :
    rootMultiplicity z (WordCut.H w (a+w.length+1)) < h w := by
  have hp := H_ne a w
  rw [as_numerator] at hp ⊢
  exact Cutoff.bound _ (fun i => (weight (shifted w) i : ℂ)) (exponent a) hz hp

theorem small (w : W) (a d : ℕ) (hd : 0 < d) (ha : h w * d ≤ a) :
    WordFull.hit a w d := by
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  have hm := sparse w a (hz.ne_zero hd.ne')
  have ho : h w ≤ WordMoments.order a w d := by
    have := (Nat.le_div_iff_mul_le hd).mpr ha
    exact this.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hp := H_ne a w
  have ht := lt_of_lt_of_le hm ho
  rw [WordMoments.integer] at hp ht
  exact (WordTest.pole_test _ _ _ hd hz hp _).mp ht

theorem large (b : Bool) (v : W) (n d : ℕ)
    (hn : v.length+1 < n) (hd : 3*(v.length+1)^2 < d)
    (hφ : 2*(v.length+1)^2 < d.totient)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)))
    (hf : Far ((false,b)::v) n) :
    ∃ z : ℂ, IsPrimitiveRoot z d ∧ (WordCut.H ((false,b)::v) n).eval z ≠ 0 := by
  have hp : 0 < d := by omega
  let z := Complex.exp (2*Real.pi*Complex.I/d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hp.ne'
  have he : z^n = z^(n%d) := by
    conv_lhs => rw [← Nat.mod_add_div n d, pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  by_cases ht : n%d ≤ v.length+1
  · exact ⟨z,hz,WordShort.positive b v n _ d z hn ht hz he (by nlinarith)⟩
  by_cases hu : n%d+(v.length+1) < d
  · exact hf d hd (lt_of_not_ge ht) hu
  have hr := Nat.mod_lt n hp
  have hne : z^(n+(d-n%d)) = 1 := by
    rw [pow_add,he,← pow_add,Nat.add_sub_of_le hr.le,hz.pow_eq_one]
  have hs : d-n%d ≤ v.length+1 := by omega
  exact ⟨z,hz,WordStable.negative b v n _ d z hn (by omega) (by nlinarith) hz hne
    (by nlinarith [Nat.mul_le_mul_left (v.length+1) hs]) hw⟩

theorem cutoff (m d : ℕ) (hd : 8*m^4 < d) : 3*m^2 < d ∧ 2*m^2 < d.totient := by
  constructor
  · have hm : m^2 ≤ m^4 := by
      cases m with
      | zero => simp
      | succ m => exact Nat.pow_le_pow_right (by omega) (by decide)
    omega
  by_contra! h
  have hs := Nat.pow_le_pow_left h 2
  nlinarith [WordCyclo.totient_square d]

/-- The remaining analytic premise is the same as for period stability. -/
theorem retain (b : Bool) (v : W) (a d : ℕ)
    (ha : 8*h ((false,b)::v)*(v.length+1)^4 ≤ a)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)))
    (hf : Far ((false,b)::v) (a+(v.length+1)+1))
    (hs : ∃ j, Word.size (signs a ((false,b)::v)) j ∧ d ∣ j) :
    WordFull.hit a ((false,b)::v) d := by
  have hd := (WordValuation.supported_bounds hs).1
  by_cases hsmall : d ≤ 8*(v.length+1)^4
  · exact small _ a d hd ((Nat.mul_le_mul_left _ hsmall).trans (by
      rwa [← Nat.mul_assoc, Nat.mul_comm _ 8]))
  have hh : 1 ≤ h ((false,b)::v) :=
    Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (sparse _ 0 (one_ne_zero (α := ℂ))))
  have hm : ((false,b)::v).length+1 < a := by
    rw [List.length_cons]
    have hx : v.length+1 ≤ (v.length+1)^4 := Nat.le_self_pow (by decide) _
    have hu := Nat.mul_le_mul_right ((v.length+1)^4) (Nat.mul_le_mul_left 8 hh)
    omega
  obtain ⟨h1,h2⟩ := cutoff _ _ (lt_of_not_ge hsmall)
  obtain ⟨z,hz,hne⟩ := large b v (a+(v.length+1)+1) d (by omega) h1 h2 hw hf
  apply WordPoleHit.hit _ a d hd z hz hne
  exact or_iff_not_imp_left.mpr fun hu => WordAbove.above _ a d hm (by omega) hs

end PathPeriods.WordAllOrders
