module
public import PathPeriods.WordSpan
@[expose] public section
noncomputable section
namespace PathPeriods.WordNegative
open Polynomial hiding factor
open Word WordCut SingleGaussian Poles

private theorem blocks (m u j : ℕ) (hj : j ≤ m) :
    (∏ i ∈ (Finset.range (m+1)).erase j, factor ℂ (u+1+i)) =
      (G u j * Q ℂ j) * (G (u+1+j) (m-j) * Q ℂ (m-j)) := by
  apply mul_left_cancel₀ (factor_ne_zero (K := ℂ) (show 0 < u+1+j by omega))
  rw [Finset.mul_prod_erase _ (fun i => factor ℂ (u+1+i)) (Finset.mem_range.mpr (by omega)),
    show m+1 = j+(m-j+1) by omega, Finset.prod_range_add,
    Finset.prod_range_succ' (fun i => factor ℂ (u+1+(j+i))), block_product, block_product]
  simp only [Nat.add_zero]
  have e₁ (i : ℕ) : u+1+i = u+i+1 := by omega
  have e₂ (i : ℕ) : u+1+(j+(i+1)) = u+1+j+i+1 := by omega
  rw [Finset.prod_congr (s₂ := Finset.range j) rfl
    (show ∀ i ∈ Finset.range j, factor ℂ (u+1+i) = factor ℂ (u+i+1)
      from fun i _ => congrArg _ (e₁ i))]
  simp only [e₂]
  ac_rfl

/-- Gaussians on the two sides of the cut. -/
def red (w : W) (u : ℕ) : ℤ[X] :=
  ∑ j ∈ cuts w, X^j * WordMoments.BZ w j * ThreeNumerator.GZ u j *
    ThreeNumerator.GZ (u+1+j) (w.length-j)

private theorem image_red (w : W) (u : ℕ) :
    (red w u).map (Int.castRingHom ℂ) =
      ∑ j ∈ cuts w, X^j * B w j * G u j * G (u+1+j) (w.length-j) := by
  simp only [red, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    WordMoments.map_BZ, ThreeNumerator.map_GZ]

theorem degree (w : W) (u : ℕ) :
    2*(red w u).natDegree ≤ w.length*(w.length+1)+2*w.length*(u+1) := by
  rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective, image_red]
  rw [Nat.mul_comm 2 _, ← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have he := WordSpan.coeff_bound w hj
  rw [A, natDegree_mul (G_ne_zero _ _) (WordNonneg.B_ne_zero _ _), natDegree_G] at he
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),
      natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (WordNonneg.B_ne_zero _ _)) (G_ne_zero _ _)) (G_ne_zero _ _),
      natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (WordNonneg.B_ne_zero _ _))
        (G_ne_zero _ _),
      natDegree_mul (pow_ne_zero _ X_ne_zero) (WordNonneg.B_ne_zero _ _),
      natDegree_X_pow, natDegree_G, natDegree_G]
  have ht := congrArg (fun k : ℕ => k*(u+1)) (Nat.sub_add_cancel (WordCut.le hj))
  nlinarith

def extra (w : W) (u : ℕ) : ℂ[X] :=
  ∏ i ∈ Finset.range (w.length+1) \ cuts w, (X^(u+1+i) - 1)

private theorem extend (w : W) (u : ℕ) {j : ℕ} (hj : j ∈ cuts w) :
    extra w u * (∏ i ∈ (cuts w).erase j, (X^(u+1+i) - 1)) =
      (-1)^w.length * ((G u j * Q ℂ j) * (G (u+1+j) (w.length-j) * Q ℂ (w.length-j))) := by
  have hsub : cuts w ⊆ Finset.range (w.length+1) :=
    fun _ hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (WordCut.le hi))
  have eq : (Finset.range (w.length+1)).erase j \ (cuts w).erase j =
      Finset.range (w.length+1) \ cuts w := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    grind
  rw [extra, ← eq, Finset.prod_sdiff (Finset.erase_subset_erase j hsub)]
  have hf (i : ℕ) : (X^(u+1+i) - 1 : ℂ[X]) = (-1) * factor ℂ (u+1+i) := by
    unfold factor
    ring
  simp only [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (hsub hj),
    Finset.card_range, Nat.add_sub_cancel, blocks _ _ _ (WordCut.le hj)]

theorem identity (w : W) (u : ℕ) :
    extra w u * (WordSub.neg (u+1) w).eval 1 =
      ((-1)^w.length * X^(u+1) * Q ℂ w.length) * (red w u).map (Int.castRingHom ℂ) := by
  rw [WordSub.neg_eval, image_red, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_left_comm, extend w u hj, A, pow_add]
  have hq := product (w.length-j) j
  rw [Nat.sub_add_cancel (WordCut.le hj)] at hq
  rw [← hq]
  ac_rfl

theorem extra_ne {z : ℂ} {d : ℕ} (hz : IsPrimitiveRoot z d) (w : W) (u : ℕ)
    (h : u+1+w.length < d) : (extra w u).eval z ≠ 0 := by
  rw [extra, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  have := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  rw [eval_sub, eval_X_pow, eval_one]
  exact sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega))

theorem nonzero (w : W) (u : ℕ) (hn : (WordSub.neg (u+1) w).eval 1 ≠ 0) :
    red w u ≠ 0 := by
  have he : extra w u ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [← neg_sub]
    exact neg_ne_zero.mpr (factor_ne_zero (K := ℂ) (j := u+1+i) (by omega))
  have hp := mul_ne_zero he hn
  intro h
  rw [identity, h, Polynomial.map_zero, mul_zero] at hp
  exact hp rfl

end PathPeriods.WordNegative
