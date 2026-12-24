module

public import PathPeriods.BlockTerm

@[expose] public section

namespace PathPeriods.BlockFull

open Polynomial hiding factor
open Fibres SingleGaussian Poles ThreeNumerator BlockTerm BlockIndex ThreeFull

noncomputable section

variable {a b c d : ℕ} {z : ℂ}

def P (a b c : ℕ) (z : ℂ) :=
  rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c)

def branch (m c d L : ℕ) : Prop :=
  (L ≤ c%d ∧ d ∣ c*L) ∨ (c%d < L ∧ m/d = 2*(c/d) ∧ d ∣ 2*(c*L) ∧ ¬ d ∣ c*L)

theorem neg_iff (hz : IsPrimitiveRoot z d) (k : ℕ) :
    (z^k)⁻¹ = -1 ↔ d ∣ 2*k ∧ ¬ d ∣ k := by
  have h : (z^k)⁻¹ = -1 ↔ z^k = -1 := by rw [inv_eq_iff_eq_inv]; simp
  rw [h, ← hz.pow_eq_one_iff_dvd, ← hz.pow_eq_one_iff_dvd, Nat.mul_comm 2 k, pow_mul,
    sq_eq_one_iff]
  constructor
  · intro he
    exact ⟨Or.inr he, he ▸ (by norm_num : (-1:ℂ) ≠ 1)⟩
  · exact fun ⟨he,hn⟩ => he.resolve_left hn

theorem blocks (hb : 1 ≤ b) (hd : a+1 < d) (hm : d ∣ b+c) (hz : IsPrimitiveRoot z d) :
    P a b c z ≤ (b+c)/d ∧
      (P a b c z < (b+c)/d ↔ branch (b+c) c d (a+1)) := by
  have hd' : 0 < d := by omega
  have hc : c < b+c := by omega
  have hu : c/d < (b+c)/d := (Nat.div_lt_iff_lt_mul hd').mpr (by rwa [Nat.div_mul_cancel hm])
  have hn : ‖(z^(c*(a+1)))⁻¹‖ = 1 := by
    rw [norm_inv, norm_pow, hz.norm'_eq_one hd'.ne', one_pow, inv_one]
  let f (i : ℕ) := scale z c (a+1) * term (b+c) c d (a+1) ((z^(c*(a+1)))⁻¹) i
  have hh (i : ℕ) (hi : i ≤ c) := summand hz hd hb hm hi
  refine ⟨BlockClear.pole_le hd' hz hm (by omega) hd f hh, ?_⟩
  rw [P, BlockClear.drop_iff hd' hz hm (by omega) hd f hh]
  unfold f
  rw [← Finset.mul_sum, sum_term hd' hd hm hc, mul_eq_zero,
    or_iff_right (scale_ne hz (by omega) hd c), BlockSum.vanish hu hn, neg_iff hz,
    inv_eq_one, hz.pow_eq_one_iff_dvd]
  rfl

/-- The case a+1 = d has one more full block and a forced pole. -/
theorem boundary (h : a+1 = d) (hm : d ∣ b+c) (hz : IsPrimitiveRoot z d) :
    P a b c z = (b+c)/d+1 := by
  have ht : d ∣ a+(b+c)+1 := by rw [show a+(b+c)+1 = d+(b+c) by omega]; exact dvd_add (dvd_refl _) hm
  have he := (ThreeForced.forced a b c (by omega) hz).mpr (by rw [Nat.mod_eq_zero_of_dvd ht]; omega)
  rw [Nat.div_eq_of_lt (show a < d by omega), Nat.zero_add] at he
  exact he

theorem top (hb : 1 ≤ b) (hd : a < b+c) (hz : IsPrimitiveRoot z (b+c)) :
    P a b c z = 0 ↔ a+1 ≤ c ∧ b+c ∣ c*(a+1) := by
  by_cases h : a+1 = b+c
  · have ht := boundary (a := a) (b := b) (c := c) h (dvd_refl _) hz
    rw [ht]
    simp [show ¬a+1 ≤ c by omega]
  have hlt : a+1 < b+c := by omega
  have he := (blocks hb hlt (dvd_refl _) hz).2
  rw [branch, Nat.mod_eq_of_lt (show c < b+c by omega), Nat.div_eq_of_lt (show c < b+c by omega),
    Nat.div_self (show 0 < b+c by omega)] at he
  omega

theorem contributes {t : ℕ} (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (ht : d ≤ a+(b+c)+1) (h : P a b c z ≠ 0) (hdiv : T a b c ∣ t) : d ∣ t := by
  have hp := ThreeSeries.nonzero a b c
  rw [P, integer] at h
  rw [integer] at hp
  have hw := (IntegerTest.regular_iff _ _ _ hd (by omega : c < a+(b+c)+1) hz hp
    (a := a) (m := b+c)).not.mp h
  exact One.fold_dvd_iff.mp hdiv d hd ht (decide_eq_true (not_not.mp hw))

theorem top_loss {p e : ℕ} (hb : 1 ≤ b) (hL : a+1 ≤ c) (hh : b+c ∣ c*(a+1))
    (hp : Nat.Prime p) (he : 0 < e) (hpow : b+c = p^e) :
    ¬ b+c ∣ T a b c ∧ T a b c < D a b c := by
  have h0 : 0 < b+c := by omega
  have hh' : b+c ∣ D a b c := (D_dvd_iff hb).mp (dvd_refl _)
    (b+c) ((Intervals.sizes hb).mpr (.inl ⟨h0,le_max_right _ _⟩))
  have hn : ¬ b+c ∣ T a b c := by
    intro h
    rw [hpow] at h
    obtain ⟨k,hk,hu,hw,hdiv⟩ := One.power_fold (Nat.prime_def.mp hp) he h
    rw [← hpow] at hdiv
    have hk' : k = b+c := by
      obtain ⟨w,hw'⟩ := hdiv
      have : w = 1 := by
        by_contra hw1
        by_cases hw0 : w = 0
        · simp [hw0] at hw'
          omega
        have hl := Nat.mul_le_mul_left (b+c) (show 2 ≤ w by omega)
        omega
      rw [hw', this, Nat.mul_one]
    subst k
    have hz := Complex.isPrimitiveRoot_exp (b+c) h0.ne'
    have hz' := (top hb (show a < b+c by omega) hz).mpr ⟨hL,hh⟩
    have hP := ThreeSeries.nonzero a b c
    rw [P,integer] at hz'
    rw [integer] at hP
    exact (IntegerTest.regular_iff _ _ _ h0 (by omega : c < a+(b+c)+1) hz hP
      (a := a) (m := b+c)).mp hz' (of_decide_eq_true hw)
  exact ⟨hn, lt_of_le_of_ne (Nat.le_of_dvd (D_pos a b c) (T_dvd_D hb))
    (fun e => hn (e.symm ▸ hh'))⟩

/-- The second branch can lower multiplicity while a higher order
still contributes the entire divisor to the least period. -/
theorem family {r : ℕ} (hr : 2 ≤ r) (hz : IsPrimitiveRoot z (2*r)) {w : ℂ}
    (hw : IsPrimitiveRoot w (4*r)) :
    P (r-1) (2*r-1) (2*r+1) z < 2 ∧ P (r-1) (2*r-1) (2*r+1) w = 1 ∧
    4*r ∣ T (r-1) (2*r-1) (2*r+1) := by
  let a := r-1
  let b := 2*r-1
  let c := 2*r+1
  have hd : 0 < 2*r := by omega
  have hL : a+1 = r := by unfold a; omega
  have hm : b+c = 4*r := by unfold b c; omega
  have hb : 1 ≤ b := by unfold b; omega
  have h1 : 2*r ∣ b+c := by rw [hm]; exact ⟨2,by omega⟩
  have hn : ¬ 2*r ∣ c*(a+1) := by
    rw [hL]
    intro h
    have hx := Nat.dvd_of_mul_dvd_mul_right (show 0 < r by omega) h
    unfold c at hx
    omega
  have he := (blocks hb (show a+1 < 2*r by omega) h1 hz).2
  have h2 : (b+c)/(2*r) = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [h2] at he
  have hp : P a b c z < 2 := by
    apply he.mpr
    have h3 : c/(2*r) = 1 := Nat.div_eq_of_lt_le (by unfold c; omega) (by unfold c; omega)
    have h4 : c%(2*r) = 1 := by
      have ht := Nat.div_add_mod' c (2*r)
      rw [h3, Nat.one_mul] at ht
      exact Nat.add_left_cancel ht
    refine Or.inr ⟨by omega, by omega, ?_, hn⟩
    rw [hL]
    exact ⟨c,by ring⟩
  have hw' : IsPrimitiveRoot w (b+c) := by rwa [hm]
  have hlt : a+1 < b+c := by omega
  have h5 := (blocks hb hlt (dvd_refl _) hw').1
  rw [Nat.div_self (show 0 < b+c by omega)] at h5
  have h6 : P a b c w ≠ 0 := fun h =>
    hn (dvd_trans h1 ((top hb (by omega : a < b+c) hw').mp h).2)
  exact ⟨hp,by change P a b c w = 1; omega,
    contributes (by omega : 0 < 4*r) hw (by omega) h6 (dvd_refl _)⟩

end
end PathPeriods.BlockFull
