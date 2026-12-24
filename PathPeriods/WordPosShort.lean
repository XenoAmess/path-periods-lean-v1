module

public import PathPeriods.WordMoments
public import PathPeriods.WordSpan

@[expose] public section
noncomputable section

namespace PathPeriods.WordPosShort

open Polynomial Word WordCut

/-- After removing the smaller power in each binomial, its degree costs
at most the distance between the two exponents. -/
private def gap (t i : ℕ) := max (i-t) (t-i)

private theorem range_bound (m t : ℕ) (ht : t ≤ m) :
    ∑ i ∈ Finset.range (m+1), gap t i ≤ ∑ i ∈ Finset.range (m+1), i := by
  induction t generalizing m with
  | zero => simp [gap]
  | succ t ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Finset.sum_range_succ' (gap (t+1)), Finset.sum_range_succ (fun i => i)]
      refine Nat.add_le_add ?_ ?_
      · simpa only [gap, Nat.succ_sub_succ_eq_sub] using ih m (by omega)
      · unfold gap
        omega

private theorem cuts_bound (w : W) (t : ℕ) (ht : t ≤ w.length) :
    2 * ∑ i ∈ cuts w, gap t i ≤ w.length*(w.length+1) := by
  have hs : cuts w ⊆ Finset.range (w.length+1) :=
    fun _ hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (WordCut.le hi))
  have h := (Finset.sum_le_sum_of_subset_of_nonneg (f := gap t) hs
    (fun _ _ _ => Nat.zero_le _)).trans (range_bound _ t ht)
  refine le_trans (Nat.mul_le_mul_left 2 h) ?_
  rw [Nat.mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm]

/-- The same monomial can be removed in all summands, including the
distinguished index where the binomial is replaced by a single power. -/
private def short (w : W) (t : ℕ) : ℤ[X] :=
  ∑ j ∈ cuts w, ThreeNumerator.GZ (w.length-j) j * WordMoments.BZ w j * X^(j-t) *
    ∏ i ∈ (cuts w).erase j, (X^(i-t) - X^(t-i))

private theorem map_short (w : W) (t : ℕ) :
    (short w t).map (Int.castRingHom ℂ) =
      ∑ j ∈ cuts w, A w j * X^(j-t) *
        ∏ i ∈ (cuts w).erase j, (X^(i-t) - X^(t-i)) := by
  simp only [short, A, Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, ThreeNumerator.map_GZ,
    WordMoments.map_BZ]

private theorem clear (w : W) (t : ℕ) :
    WordSub.pos t w = X^(∑ i ∈ cuts w, min i t) * (short w t).map (Int.castRingHom ℂ) := by
  rw [WordSub.pos, map_short, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hprod :
      (∏ i ∈ (cuts w).erase j, (X^i - X^t : ℂ[X])) =
        (∏ i ∈ (cuts w).erase j, X^(min i t)) *
        ∏ i ∈ (cuts w).erase j, (X^(i-t) - X^(t-i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_sub, ← pow_add, ← pow_add, show min i t + (i-t) = i by omega,
      show min i t + (t-i) = t by omega]
  have hjpow : (X : ℂ[X])^j = X^(min j t) * X^(j-t) := by
    rw [← pow_add, show min j t + (j-t) = j by omega]
  rw [hprod, hjpow, ← Finset.mul_prod_erase (cuts w) (fun i => (X : ℂ[X])^(min i t)) hj]
  ac_rfl

private theorem binomials (s : Finset ℕ) (t : ℕ) :
    (∏ i ∈ s, (X^(i-t) - X^(t-i) : ℂ[X])).natDegree ≤ ∑ i ∈ s, gap t i := by
  refine le_trans (natDegree_prod_le _ _) (Finset.sum_le_sum fun i _ => ?_)
  refine le_trans (natDegree_sub_le _ _) ?_
  rw [natDegree_X_pow, natDegree_X_pow, gap]

private theorem degree_short (w : W) (t : ℕ) (ht : t ≤ w.length) :
    (short w t).natDegree ≤ w.length*(w.length+1) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [← natDegree_map_eq_of_injective hinj, map_short]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine le_trans natDegree_mul_le ?_
  refine le_trans (Nat.add_le_add natDegree_mul_le (binomials _ _)) ?_
  rw [natDegree_X_pow, Nat.add_assoc]
  have hjgap : j-t ≤ gap t j := le_max_left _ _
  have hh := cuts_bound w t ht
  rw [← Finset.add_sum_erase _ (gap t) hj] at hh
  have ha := WordSpan.coeff_bound w hj
  omega

/-- For offsets in the full range of the word, an integer polynomial of
degree at most m(m+1) has the same nonzero roots as the cleared evaluation. -/
theorem reduce (w : Word.W) (t : ℕ) (ht : t ≤ w.length) :
    ∃ f : ℤ[X], f.natDegree ≤ w.length*(w.length+1) ∧
      ∀ z : ℂ, z ≠ 0 → ((WordSub.pos t w).eval z = 0 ↔ (f.map (Int.castRingHom ℂ)).eval z = 0) := by
  refine ⟨short w t, degree_short w t ht, fun z hz => ?_⟩
  rw [clear, eval_mul, eval_X_pow, mul_eq_zero, or_iff_right (pow_ne_zero _ hz)]

end PathPeriods.WordPosShort
