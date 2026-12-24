module

public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
The integer recurrence obtained at q = 1 in the negative substitution.
False denotes a minus sign. The functions E and g count extensions and
weight the successive lengths, respectively.
-/

namespace PathPeriods.StrictLimit

def R (E : List Bool → ℕ) : List Bool → ℕ
  | [] => 1
  | false :: v => E v + R E v
  | true :: v => R E v

def D (E : List Bool → ℕ) (g : ℕ → ℕ) : List Bool → ℤ
  | [] => 1
  | false :: v => (↑(g (v.length + 1) * E v) : ℤ) + D E g v
  | true :: v => -D E g v

variable {E : List Bool → ℕ} {g : ℕ → ℕ} {s : ℕ}

theorem R_pos (E : List Bool → ℕ) (v : List Bool) : 0 < R E v := by
  induction v with
  | nil => exact Nat.zero_lt_one
  | cons b v ih => cases b <;> rw [R] <;> omega

/-- Triangle inequality with the largest coefficient in the word. -/
theorem abs_bound (E : List Bool → ℕ) (hg : ∀ i, 0 < g i)
    (hmono : ∀ i, g i ≤ g (i + 1)) (v : List Bool) :
    (D E g v).natAbs ≤ g v.length * R E v := by
  induction v with
  | nil => simpa [D, R] using (show 1 ≤ g 0 from hg 0)
  | cons b v ih =>
    have h := ih.trans (Nat.mul_le_mul_right (R E v) (hmono v.length))
    cases b with
    | true => simpa only [D, R, List.length_cons, Int.natAbs_neg] using h
    | false =>
      rw [D, R, List.length_cons, Nat.mul_add]
      apply Nat.le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_natCast]
      exact Nat.add_le_add_left h _

/-- In a negative-positive pair the leading summand covers the entire tail. -/
theorem tail_bound (hE : ∀ u, 0 < E u)
    (hins : ∀ u, R E u + E u - 1 ≤ E (true :: u))
    (hg : ∀ i, 0 < g i) (hmono : ∀ i, g i ≤ g (i + 1)) (u : List Bool) :
    (D E g u).natAbs ≤ g (u.length + 2) * E (true :: u) := by
  apply Nat.le_trans (abs_bound E hg hmono u)
  have h := hins u
  have hp := hE u
  exact Nat.mul_le_mul ((hmono _).trans (hmono _)) (by omega)

/-- Every word starting in a minus has nonnegative value. -/
theorem neg_nonneg (hE : ∀ u, 0 < E u)
    (hins : ∀ u, R E u + E u - 1 ≤ E (true :: u))
    (hg : ∀ i, 0 < g i) (hmono : ∀ i, g i ≤ g (i + 1)) (v : List Bool) :
    0 ≤ D E g (false :: v) := by
  induction v with
  | nil => rw [D, D]; omega
  | cons b u ih =>
    cases b with
    | false => rw [D]; omega
    | true =>
      have h := tail_bound hE hins hg hmono u
      rw [D, D, List.length_cons, show u.length + 1 + 1 = u.length + 2 by rfl]
      omega

/-- Equality forces a constant-sign tail (possibly empty) and s = 1. -/
theorem necessary (hs : 1 ≤ s) (hE : ∀ u, 0 < E u)
    (hmix : ∀ u, false ∈ u → true ∈ u → 2 ≤ E u)
    (hins : ∀ u, R E u + E u - 1 ≤ E (true :: u))
    (hg : ∀ i, 0 < g i) (hmono : ∀ i, g i ≤ g (i + 1))
    (hstrict : 1 < s → ∀ i, g i < g (i + 1))
    {v : List Bool} (hzero : D E g (false :: v) = 0) :
    s = 1 ∧ ∃ u, v = true :: u ∧ (false ∉ u ∨ true ∉ u) := by
  have hp := Nat.mul_pos (hg (v.length + 1)) (hE v)
  rw [D] at hzero
  cases v with
  | nil => rw [D] at hzero; omega
  | cons b u =>
    cases b with
    | false =>
      have hn := neg_nonneg hE hins hg hmono u
      omega
    | true =>
      rw [D, List.length_cons, show u.length + 1 + 1 = u.length + 2 by rfl] at hzero
      have ha := abs_bound E hg hmono u
      have hle : g (u.length + 2) * E (true :: u) ≤ g u.length * R E u := by omega
      have hei := hins u
      have heu := hE u
      have hr : R E u ≤ E (true :: u) := by omega
      constructor
      · by_contra h
        have hlt := Nat.lt_of_lt_of_le (hstrict (by omega) u.length) (hmono (u.length + 1))
        have h₁ := Nat.mul_lt_mul_of_pos_right hlt (R_pos E u)
        have h₂ := Nat.mul_le_mul_left (g (u.length + 2)) hr
        exact Nat.not_lt_of_ge hle (Nat.lt_of_lt_of_le h₁ h₂)
      · refine ⟨u, rfl, ?_⟩
        by_cases hf : false ∈ u
        · right
          intro ht
          have hm := hmix u hf ht
          have hlt : R E u < E (true :: u) := by omega
          have h₁ := Nat.mul_lt_mul_of_pos_left hlt (hg u.length)
          have h₂ := Nat.mul_le_mul_right (E (true :: u))
            ((hmono u.length).trans (hmono (u.length + 1)))
          exact Nat.not_lt_of_ge hle (Nat.lt_of_lt_of_le h₁ h₂)
        · exact Or.inl hf

/-- Ordinary binomial weights from the specialization of Gaussian polynomials. -/
def weight (s i : ℕ) : ℕ := (s + i - 1).choose (s - 1)

theorem weight_pos (s i : ℕ) : 0 < weight s i := Nat.choose_pos (by omega)

theorem weight_mono (s i : ℕ) : weight s i ≤ weight s (i + 1) :=
  Nat.choose_le_choose _ (by omega)

theorem weight_strict (hs : 1 < s) (i : ℕ) : weight s i < weight s (i + 1) := by
  unfold weight
  rw [show s + (i + 1) - 1 = (s + i - 1).succ by omega,
    show s - 1 = (s - 2).succ by omega, Nat.choose_succ_succ]
  exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

theorem necessary_choose (hs : 1 ≤ s) (hE : ∀ u, 0 < E u)
    (hmix : ∀ u, false ∈ u → true ∈ u → 2 ≤ E u)
    (hins : ∀ u, R E u + E u - 1 ≤ E (true :: u))
    {v : List Bool} (hzero : D E (weight s) (false :: v) = 0) :
    s = 1 ∧ ∃ u, v = true :: u ∧ (false ∉ u ∨ true ∉ u) :=
  necessary hs hE hmix hins (weight_pos s) (weight_mono s) weight_strict hzero

end PathPeriods.StrictLimit
