module

public import PathPeriods.WordCut

@[expose] public section

noncomputable section

namespace PathPeriods.WordMoments

open Polynomial hiding factor
open Word Poles

/-- The signed suffix over the integers, including the strictness shifts. -/
def BZ : W → ℕ → ℤ[X]
  | [], _ => 1
  | (true,b)::w, j =>
      if j = w.length+1 then WordPoly.PZ 0 w
      else -(X^((w.length+1-j)*(!b).toNat) * BZ w j)
  | (false,b)::w, j => X^((w.length+1-j)*b.toNat) * BZ w j

theorem map_BZ (w : W) (j : ℕ) : (BZ w j).map (Int.castRingHom ℂ) = WordCut.B w j := by
  induction w with
  | nil => simp [BZ, WordCut.B]
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    cases s <;> simp only [BZ, WordCut.B, apply_ite (Polynomial.map (Int.castRingHom ℂ)),
      Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_X,
      WordPoly.map_PZ, ih]

/-- Clear all complementary cuts except the chosen cut in each summand. -/
def HZ (w : W) (n : ℕ) : ℤ[X] :=
  ∑ j ∈ cuts w, ThreeNumerator.GZ (w.length-j) j * BZ w j *
    ∏ i ∈ (cuts w).erase j, (1 - X^(n-i))

theorem map_HZ (w : W) (n : ℕ) : (HZ w n).map (Int.castRingHom ℂ) = WordCut.H w n := by
  simp only [HZ, WordCut.H, WordCut.A, WordCut.R, factor, Polynomial.map_sum,
    Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, ThreeNumerator.map_GZ, map_BZ]

theorem integer (w : W) (n : ℕ) :
    WordCut.H w n = IntegerTest.numerator (HZ w n).support (HZ w n).coeff id := by
  rw [← map_HZ]
  conv_lhs => rw [as_sum_support_C_mul_X_pow (HZ w n)]
  simp only [IntegerTest.numerator, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, id_eq]
  rfl

/-- Each complementary cut contributes a simple zero just when its exponent
is divisible by the order of the primitive root. -/
def order (a : ℕ) (w : W) (d : ℕ) :=
  a/d + w.length/d + ((cuts w).filter (fun j => d ∣ a+w.length+1-j)).card

private theorem cut_pos (a : ℕ) {w : W} {j : ℕ} (hj : j ∈ cuts w) :
    0 < a+w.length+1-j := by
  have := WordCut.le hj
  omega

private theorem R_ne_zero (a : ℕ) (w : W) : WordCut.R (a+w.length+1) (cuts w) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hj => factor_ne_zero (cut_pos a hj)

theorem den_ne_zero (a : ℕ) (w : W) : WordCut.den a w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Q_ne_zero a) (Q_ne_zero w.length)) (R_ne_zero a w)

theorem den_mult (a : ℕ) (w : W) {d : ℕ} {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (WordCut.den a w) = order a w d := by
  classical
  rw [WordCut.den, rootMultiplicity_mul (den_ne_zero a w),
    rootMultiplicity_mul (mul_ne_zero (Q_ne_zero a) (Q_ne_zero w.length)),
    Q_mult hd hz, Q_mult hd hz, order, Nat.add_right_inj]
  rw [WordCut.R, ← count_roots, roots_prod _ _ (R_ne_zero a w), Multiset.count_bind]
  simp only [count_roots]
  change (∑ j ∈ cuts w, rootMultiplicity z (factor ℂ (a+w.length+1-j))) = _
  refine (Finset.sum_congr rfl fun _ hj => factor_mult hd hz (cut_pos a hj)).trans ?_
  simp

/-- The first positive integer energy measures the exact drop from the
denominator order. The support size bounds the search even for sparse inputs. -/
theorem pole_iff (a : ℕ) (w : W) {d u : ℕ} {z : ℂ} (hd : 0 < d) (hu : 0 < u)
    (hz : IsPrimitiveRoot z d) (hp : WordCut.H w (a+w.length+1) ≠ 0) :
    rootMultiplicity z (WordCut.den a w) - rootMultiplicity z (WordCut.H w (a+w.length+1)) = u ↔
      ∃ k < min (order a w d) (HZ w (a+w.length+1)).support.card, order a w d = k + u ∧
        (∀ i < k, ¬ 0 < IntegerTest.energy (HZ w (a+w.length+1)).support
          (HZ w (a+w.length+1)).coeff id d i) ∧
        0 < IntegerTest.energy (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k := by
  rw [integer] at hp
  rw [den_mult a w hd hz, integer]
  constructor
  · intro h
    have hcut : rootMultiplicity z (IntegerTest.numerator (HZ w (a+w.length+1)).support
        (HZ w (a+w.length+1)).coeff id) < (HZ w (a+w.length+1)).support.card :=
      Cutoff.bound (HZ w (a+w.length+1)).support
        (fun i => ((HZ w (a+w.length+1)).coeff i : ℂ)) id (hz.ne_zero hd.ne') hp
    exact ⟨_, lt_min (by omega) hcut, by omega, (IntegerTest.first _ _ _ hd hz hp _).mp rfl⟩
  · rintro ⟨k,_,hk,h⟩
    rw [(IntegerTest.first _ _ _ hd hz hp k).mpr h, hk]
    omega

end PathPeriods.WordMoments
