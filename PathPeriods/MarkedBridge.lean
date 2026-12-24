module

public import PathPeriods.MarkedRoot
public import PathPeriods.MarkedPower

@[expose] public section

/-!
For the marked one-minus numerator, translate the last residue endpoint
to the congruence of MarkedPower. The uniqueness argument for prime
powers uses reciprocity and applies also to short arms.
-/

namespace PathPeriods.MarkedBridge

open Polynomial MarkedRoot

variable {A m h d f p q i j : ℕ} {z w : ℂ}

/-- In the endpoint equation, adding 2h(m+1) cancels 2hA modulo 2d. -/
theorem phase_iff_test (he : A + m + 1 = 2*d) :
    Phase m d (h*A) ↔ MarkedPower.Test m h d := by
  have hc : m*(m+1) + 2*(h*A) + (m+1)*(2*h) ≡ (m+1)*m [MOD 2*d] := by
    rw [Nat.add_assoc, show 2*(h*A) + (m+1)*(2*h) = (2*h)*(2*d) by rw [← he]; ring,
      Nat.add_mul_modulus_modEq_iff, Nat.mul_comm m]
  constructor
  · intro hp
    exact hc.symm.trans (hp.add_right _)
  · intro ht
    exact Nat.ModEq.add_right_cancel' _ (hc.trans ht)

/-- For A = a+1 and a ≥ m+1, the endpoint is automatically supported.
This equivalence includes central marks. -/
theorem long_iff (ha : m+2 ≤ A) (hm : 1 ≤ m) (hl : d ≤ A+m) (hu : A+m < 2*d)
    (hz : IsPrimitiveRoot z d) :
    Intervals.hasSize (A-1) 1 (m-1) d ∧ IsRoot (H A m h) z ↔
      A+m+1 = 2*d ∧ MarkedPower.Test m h d := by
  rw [supported_iff (by omega) hm hl hu hz, Nat.mod_eq_of_lt (show m < d by omega)]
  constructor
  · rintro (⟨hA, _⟩ | ⟨_, hn, hphase⟩)
    · omega
    · have he : A+m+1 = 2*d := by omega
      exact ⟨he, (phase_iff_test he).mp hphase⟩
  · rintro ⟨he, ht⟩
    exact Or.inr ⟨by omega, by omega, (phase_iff_test he).mpr ht⟩

/-- A geometrically supported order with no remaining pole at z. -/
def Lost (A m h d : ℕ) (z : ℂ) : Prop :=
  Intervals.hasSize (A-1) 1 (m-1) d ∧
    rootMultiplicity z (Poles.Q ℂ (A+m)) ≤ rootMultiplicity z (H A m h)

/-- Off centre, the denominator has exactly one factor at a lost order. -/
theorem lost_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hne : 2*h ≠ m)
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    Lost A m h d z ↔ d ≤ A+m ∧ A+m < 2*d ∧
      Intervals.hasSize (A-1) 1 (m-1) d ∧ IsRoot (H A m h) z := by
  rw [Lost, Poles.Q_mult hd hz, ← simple_iff ha hne hd hz]
  have hs := simple ha hne hd hz
  have h₂ := Nat.le_div_iff_mul_le (x := 2) (y := A+m) hd
  have h₁ := Nat.le_div_iff_mul_le (x := 1) (y := A+m) hd
  rw [Nat.one_mul] at h₁
  rw [Intervals.sizes (by decide)]
  omega

/-- A criterion for loss at every positive order on a long arm. -/
theorem lost_long_iff (ha : m+2 ≤ A) (hm : 1 ≤ m) (hne : 2*h ≠ m)
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    Lost A m h d z ↔ A+m+1 = 2*d ∧ MarkedPower.Test m h d := by
  rw [lost_iff (by omega) hm hne hd hz]
  constructor
  · rintro ⟨hl, hu, hr⟩
    exact (long_iff ha hm hl hu hz).mp hr
  · rintro ⟨he, ht⟩
    exact ⟨by omega, by omega, (long_iff ha hm (by omega) (by omega) hz).mpr ⟨he, ht⟩⟩

/-- Prime-power loss is equivalent to the parity, length and divisibility
conditions. Exponent zero is harmless because the length test excludes it. -/
theorem lost_power_iff (ha : m+2 ≤ A) (hm : 1 ≤ m) (hh : h ≤ m) (hne : 2*h ≠ m)
    (hp : Nat.Prime p) (hz : IsPrimitiveRoot z (p^i)) :
    Lost A m h (p^i) z ↔ Even m ∧ A+m+1 = 2*p^i ∧ Odd p ∧
      p^i ∣ (m+1) * MarkedPower.offset m h := by
  rw [lost_long_iff ha hm hne (Nat.pow_pos hp.pos) hz]
  constructor
  · rintro ⟨he, ht⟩
    obtain ⟨hem, ho, _⟩ := MarkedPower.marked hh hne hp (by omega) ht
    exact ⟨hem, he, ho, (MarkedPower.test_even hem).mp ht⟩
  · rintro ⟨hem, he, _, hd⟩
    exact ⟨he, (MarkedPower.test_even hem).mpr hd⟩

/-- The sharp quadratic bound, with the equality criterion, for actual
loss of a supported prime-power pole of H / Q. -/
theorem sharp (ha : m+2 ≤ A) (hm : 1 ≤ m) (hh : h ≤ m) (hne : 2*h ≠ m)
    (hp : Nat.Prime p) (hz : IsPrimitiveRoot z (p^i)) (hl : Lost A m h (p^i) z) :
    Even m ∧ Odd p ∧ 3*p^i ≤ (m+1)^2 ∧
      (3*p^i = (m+1)^2 ↔
        (∃ s : ℕ, 2 ≤ s ∧ m+1 = 3^s) ∧ 3 * MarkedPower.offset m h = m+1 ∧
          p^i = (m+1)^2 / 3) := by
  obtain ⟨he, ht⟩ := (lost_long_iff ha hm hne (Nat.pow_pos hp.pos) hz).mp hl
  exact MarkedPower.marked hh hne hp (by omega) ht

/-- Both choices of the mark in the equality family give a supported loss
at every primitive root of the stated order. -/
theorem attained (s : ℕ) (hs : 2 ≤ s) :
    let m := 3^s - 1
    let y := 3^(s-1)
    let d := 3^(2*s-1)
    let A := 2*d - (m+1)
    m+2 ≤ A ∧ A+m+1 = 2*d ∧ 3*d = (m+1)^2 ∧
      ∀ h : ℕ, h = m/2 - y ∨ h = m/2 + y →
        h ≤ m ∧ 2*h ≠ m ∧ MarkedPower.offset m h = y ∧
        ∀ z : ℂ, IsPrimitiveRoot z d → Lost A m h d z := by
  obtain ⟨_, hd, he, ht⟩ := MarkedPower.marked_construction s hs
  have hx : 3^1 ≤ 3^s := Nat.pow_le_pow_right (by decide) (by omega)
  dsimp only
  refine ⟨by omega, by omega, he, ?_⟩
  intro h hh
  obtain ⟨hh', hne, hy, hc⟩ := ht h hh
  refine ⟨hh', hne, hy, ?_⟩
  intro z hz
  exact (lost_long_iff (by omega) (by omega) hne (by omega) hz).mpr ⟨by omega, hc⟩

/-- The magnitude of the signed integer (m-2h)A. -/
def delta (A m h : ℕ) : ℕ := (m - 2*h + (2*h - m))*A

/-- Reciprocity forces every primitive root of the numerator to have order
dividing |(m-2h)A|. There is no hypothesis on the lengths or the mark. -/
theorem root_dvd_delta (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d)
    (hr : IsRoot (H A m h) z) : d ∣ delta A m h := by
  have hz' := hz.ne_zero (by omega)
  have hv := root_iff_eval.mp hr
  have hi := (SingleConjugate.eval_pow_iff A m (h*A) (by omega) hz hz.inv).mp hv
  have hr' := SingleGaussian.reciprocal A m hz'
  rw [hv, hi, inv_pow] at hr'
  have hc : m*A ≡ 2*h*A [MOD d] := by
    apply (SingleEndpoint.root_pow_iff hd hz _ _).mp
    rw [Nat.mul_comm m, Nat.mul_assoc, two_mul, pow_add]
    exact ((eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hz')).mp hr').symm
  rw [delta, Nat.add_mul, Nat.sub_mul, Nat.sub_mul]
  exact Nat.dvd_add hc.symm.dvd' hc.dvd'

/-- Even without support or distinctness assumptions, two orders above
half the total size have product greater than the nonzero |(m-2h)A|. -/
theorem not_coprime (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : h ≤ m) (hne : 2*h ≠ m)
    (hd : A+m < 2*d) (hf : A+m < 2*f) (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w f)
    (hr : IsRoot (H A m h) z) (hs : IsRoot (H A m h) w) : ¬ Nat.Coprime d f := by
  intro hc
  have hdiv := hc.mul_dvd_of_dvd_of_dvd (root_dvd_delta (by omega) hz hr)
    (root_dvd_delta (by omega) hw hs)
  have hpos : 0 < delta A m h := Nat.mul_pos (by omega) ha
  have hle : delta A m h ≤ m*A := Nat.mul_le_mul_right A (by omega)
  have hdf := (Nat.le_of_dvd hpos hdiv).trans hle
  have hlt := Nat.mul_lt_mul_of_lt_of_lt hd hf
  rw [show 2*d*(2*f) = 4*(d*f) by ring] at hlt
  have hsq := four_mul_le_sq_add m A
  rw [Nat.mul_assoc, Nat.add_comm m A, pow_two] at hsq
  omega

/-- For any arm length, at most one supported prime power loses its pole
off centre. Common prime bases force comparable powers, and two distinct
comparable orders cannot both lie in the upper half. -/
theorem unique_power (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : h ≤ m) (hne : 2*h ≠ m)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hz : IsPrimitiveRoot z (p^i))
    (hw : IsPrimitiveRoot w (q^j)) (hl : Lost A m h (p^i) z) (hk : Lost A m h (q^j) w) :
    p = q ∧ i = j := by
  obtain ⟨hli, hui, _, hr⟩ := (lost_iff ha hm hne (Nat.pow_pos hp.pos) hz).mp hl
  obtain ⟨hlj, huj, _, hs⟩ := (lost_iff ha hm hne (Nat.pow_pos hq.pos) hw).mp hk
  have he : p = q := by
    by_contra hn
    exact not_coprime ha hm hh hne hui huj hz hw hr hs
      (((Nat.coprime_primes hp hq).mpr hn).pow i j)
  subst q
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · have heq := Nat.eq_of_dvd_of_lt_two_mul (Nat.pow_pos hp.pos).ne'
      (Nat.pow_dvd_pow p hij.le) (by omega)
    exact ((Nat.pow_lt_pow_right hp.one_lt hij).ne heq.symm).elim
  · exact hij
  · have heq := Nat.eq_of_dvd_of_lt_two_mul (Nat.pow_pos hp.pos).ne'
      (Nat.pow_dvd_pow p hij.le) (by omega)
    exact ((Nat.pow_lt_pow_right hp.one_lt hij).ne heq.symm).elim

end PathPeriods.MarkedBridge
