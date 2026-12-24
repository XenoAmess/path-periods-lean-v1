module

public import PathPeriods.Word

@[expose] public section

noncomputable section

namespace PathPeriods.WordPoly

open Polynomial Word Poles SingleGaussian

/-- Besides the final factor of the denominator, all degrees contributed
by the unmarked initial chain remain available. -/
theorem degree_bound (a : ℕ) (w : W) :
    (P a w).natDegree + (Q ℂ a).natDegree ≤ (Q ℂ (a+w.length)).natDegree := by
  induction w generalizing a with
  | nil => simp [P]
  | cons e w ih =>
    rw [List.length_cons, show a+(w.length+1) = a+1+w.length by omega]
    have shift (b : Bool) :
        ((X : ℂ[X])^((a+1)*b.toNat) * P (a+1) w).natDegree + (Q ℂ a).natDegree ≤
          (Q ℂ (a+1+w.length)).natDegree := by
      refine le_trans (Nat.add_le_add_right natDegree_mul_le _) ?_
      rw [natDegree_X_pow]
      have hi := ih (a+1)
      rw [degree_Q_step a] at hi
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one] <;> omega
    obtain ⟨s,b⟩ := e
    cases s with
    | true => rw [P]; exact shift b
    | false =>
      rw [P]
      refine le_trans (Nat.add_le_add_right (natDegree_sub_le _ _) _) ?_
      rw [← max_add_add_right]
      refine max_le ?_ (shift (!b))
      refine le_trans (Nat.add_le_add_right natDegree_mul_le _) ?_
      rw [natDegree_G, Nat.mul_succ, degree_Q_add, degree_Q_step a]
      have hi := ih 0
      rw [Nat.zero_add] at hi
      omega

theorem proper (a : ℕ) (w : W) :
    (P a w).natDegree < (Q ℂ (a+w.length+1)).natDegree := by
  rw [degree_Q_step]
  have := degree_bound a w
  omega

/-- The complementary-edge recursion over the integers. -/
def PZ : ℕ → W → ℤ[X]
  | _, [] => 1
  | a, (true,b)::w => X^((a+1)*b.toNat) * PZ (a+1) w
  | a, (false,b)::w => ThreeNumerator.GZ (a+1) (w.length+1) * PZ 0 w -
      X^((a+1)*(!b).toNat) * PZ (a+1) w

theorem map_PZ (a : ℕ) (w : W) : (PZ a w).map (Int.castRingHom ℂ) = P a w := by
  induction w generalizing a with
  | nil => simp [PZ, P]
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    cases s <;> simp only [PZ, P, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, ThreeNumerator.map_GZ, ih]

theorem integer (a : ℕ) (w : W) :
    P a w = IntegerTest.numerator (PZ a w).support (PZ a w).coeff id := by
  rw [← map_PZ]
  conv_lhs => rw [as_sum_support_C_mul_X_pow (PZ a w)]
  simp only [IntegerTest.numerator, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, id_eq]
  rfl

/-- Starting at height at least the number of edges, unit steps in
the indicated directions satisfy even the strict inequalities. -/
theorem exists_fits (w : W) (x : ℕ) (hx : w.length ≤ x) :
    ∃ ys : List ℕ, ys.length = w.length ∧ Fits w (x :: ys) := by
  induction w generalizing x with
  | nil => exact ⟨[], rfl, trivial⟩
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    rw [List.length_cons] at hx
    let y := if s then x-1 else x+1
    have hy : w.length ≤ y := by unfold y; split <;> omega
    obtain ⟨ys,hl,hf⟩ := ih y hy
    refine ⟨y::ys, congrArg Nat.succ hl, ?_⟩
    rw [Fits]
    refine ⟨?_,hf⟩
    cases s <;> cases b <;> simp [y]
    omega

theorem exists_labels (a : ℕ) (w : W) :
    ∃ N xs, xs ∈ labels (prepend a w) N := by
  classical
  let v := prepend a w
  obtain ⟨ys,hl,hf⟩ := exists_fits v v.length le_rfl
  refine ⟨(v.length :: ys).sum, v.length :: ys, ?_⟩
  rw [labels, Finset.mem_filter, Count.mem_box]
  exact ⟨⟨congrArg Nat.succ hl, fun _ h => List.le_sum_of_mem h⟩,hf,rfl⟩

theorem nonzero (a : ℕ) (w : W) : F a w ≠ 0 := by
  obtain ⟨N,xs,hxs⟩ := exists_labels a w
  intro h
  have hc := congrArg (PowerSeries.coeff N) h
  rw [F, PowerSeries.coeff_mk, map_zero] at hc
  exact (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨xs,hxs⟩).ne') hc

/-- Strictness only affects monomial shifts, which disappear at one. -/
theorem eval_one (a : ℕ) (w : W) :
    (P a w).eval 1 = (P a (weak (w.map Prod.fst))).eval 1 := by
  induction w generalizing a with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    have hlen : (weak (w.map Prod.fst)).length = w.length := by simp [weak]
    rw [List.map_cons, show weak (s :: w.map Prod.fst) =
      (s,false) :: weak (w.map Prod.fst) from rfl]
    cases s <;> simp only [P, eval_sub, eval_mul, eval_X_pow, one_pow, hlen, ih]

end PathPeriods.WordPoly
