module

public import PathPeriods.SingleChord

@[expose] public section

namespace PathPeriods.CentreCot

open Real
open scoped ComplexConjugate

noncomputable section

/-- The Cayley transform occurring in the first centred coefficient. -/
def c (x : ℂ) : ℂ := (x + 1) / (x - 1)

private theorem c_neg {x y : ℂ} (h : x * y = 1) : c x = -c y := by
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one h
  rw [c, c, ← mul_div_mul_left (y + 1) (y - 1) hx, mul_add, mul_sub, h, mul_one,
    ← neg_sub x 1, div_neg, neg_neg, add_comm]

/-- Reverse a terminal segment of the nontrivial powers. -/
private theorem tail {z : ℂ} {d a b : ℕ} (hz : z ^ d = 1) (hab : a + b + 1 = d) :
    (∑ j ∈ Finset.range b, c (z ^ (a + j + 1))) =
      -∑ j ∈ Finset.range b, c (z ^ (j + 1)) := by
  rw [← Finset.sum_range_reflect, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  apply c_neg
  rw [← pow_add, show a + (b - 1 - j) + 1 + (j + 1) = d by omega, hz]

private theorem im_neg {x : ℂ} (hx : 0 < x.im) : (c x).im < 0 := by
  have hne : x ≠ 1 := by
    rintro rfl
    exact lt_irrefl _ hx
  rw [c, Complex.div_im, ← sub_div, Complex.add_im, Complex.add_re,
    Complex.sub_re, Complex.sub_im, Complex.one_im, Complex.one_re]
  apply div_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne))
  linarith

private theorem upper {d i : ℕ} (hi : 0 < i) (hid : i + i < d) :
    0 < (Complex.exp (2 * π * Complex.I / d) ^ i).im := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg : (i : ℂ) * (2 * π * Complex.I / d) =
      (((i : ℝ) * (2 * π / d) : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    simp only [div_eq_mul_inv]
    ring
  rw [← Complex.exp_natCast_mul, harg, Complex.exp_ofReal_mul_I_im]
  apply sin_pos_of_pos_of_lt_pi
  · exact mul_pos (Nat.cast_pos.mpr hi) (div_pos two_pi_pos hd)
  · have h := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ) |>.mpr hid) pi_pos
    rw [Nat.cast_add] at h
    rw [← mul_div_assoc, div_lt_iff₀ hd]
    linarith

private theorem short_ne {d r : ℕ} (hr : 0 < r) (hrd : r + r < d) :
    (∑ j ∈ Finset.range r, c (Complex.exp (2 * π * Complex.I / d) ^ (j + 1))) ≠ 0 := by
  suffices h : (∑ j ∈ Finset.range r,
      c (Complex.exp (2 * π * Complex.I / d) ^ (j + 1))).im < 0 by
    intro he
    rw [he, Complex.zero_im] at h
    exact lt_irrefl _ h
  rw [Complex.im_sum]
  refine Finset.sum_neg ?_ (Finset.nonempty_range_iff.mpr hr.ne')
  intro j hj
  rw [Finset.mem_range] at hj
  exact im_neg (upper (by omega) (by omega))

/-- Among nonempty prefixes only the entire nontrivial orbit cancels. -/
theorem sum_eq_zero_iff {d r : ℕ} (hd : 2 ≤ d) (hr : 0 < r) (hrd : r < d) :
    (∑ j ∈ Finset.range r, c (Complex.exp (2 * π * Complex.I / d) ^ (j + 1))) = 0 ↔
      r + 1 = d := by
  let z := Complex.exp (2 * π * Complex.I / d)
  have hz : z ^ d = 1 := (Complex.isPrimitiveRoot_exp d (by omega)).pow_eq_one
  have full : (∑ j ∈ Finset.range (d - 1), c (z ^ (j + 1))) = 0 := by
    apply CharZero.eq_neg_self_iff.mp
    simpa only [zero_add] using tail (a := 0) (b := d - 1) hz (by omega)
  constructor
  · intro he
    by_contra h
    by_cases hs : r + r < d
    · exact short_ne hr hs he
    let b := d - 1 - r
    have hb : r + b + 1 = d := by unfold b; omega
    rw [show d - 1 = r + b by omega, Finset.sum_range_add, tail hz hb] at full
    change (∑ j ∈ Finset.range r, c (z ^ (j + 1))) = 0 at he
    rw [he, zero_add, neg_eq_zero] at full
    exact short_ne (d := d) (r := b) (by omega) (by omega) full
  · intro h
    rw [show r = d - 1 by omega]
    exact full

/-- On the punctured unit circle this term equals the inverse squared chord length. -/
theorem re_pos {x : ℂ} (hx : ‖x‖ = 1) (hne : x ≠ 1) :
    0 < (-x / (x - 1) ^ 2).re := by
  have hm : x * conj x = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx, one_pow, Complex.ofReal_one]
  have hp := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have he : -x / (x - 1) ^ 2 = ((1 / Complex.normSq (x - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one,
      div_eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne)) (Complex.ofReal_ne_zero.mpr hp.ne'),
      ← Complex.mul_conj, map_sub, map_one, one_mul, mul_left_comm, neg_mul, mul_sub, hm,
      mul_one, neg_sub, sq]
  rw [he, Complex.ofReal_re]
  exact one_div_pos.mpr hp

end

end PathPeriods.CentreCot
