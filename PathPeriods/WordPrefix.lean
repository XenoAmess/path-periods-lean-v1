module

public import PathPeriods.WordLattice

@[expose] public section
noncomputable section

namespace PathPeriods.WordPrefix

open Polynomial Word WordFull WordSub
open scoped Classical

/-- Each prefix edge contributes its one-based position if it is strict. -/
def cost : ℕ → List Bool → ℕ
  | _, [] => 0
  | a, b::u => (a+1)*b.toNat + cost (a+1) u

theorem series (a : ℕ) (u : List Bool) (w : W) :
    F a (block true u ++ w) = PowerSeries.X ^ cost a u * F (a+u.length) w := by
  induction u generalizing a with
  | nil => simp [block,cost]
  | cons b u ih =>
    rw [show block true (b::u) ++ w = (true,b)::(block true u ++ w) from rfl,
      WordCount.plus, ih, cost, pow_add, mul_assoc, List.length_cons,
      show a + (u.length+1) = a+1+u.length by omega]

theorem numerator (a : ℕ) (u : List Bool) (w : W) :
    P a (block true u ++ w) = X ^ cost a u * P (a+u.length) w := by
  induction u generalizing a with
  | nil => simp [block,cost]
  | cons b u ih =>
    rw [show block true (b::u) ++ w = (true,b)::(block true u ++ w) from rfl,
      P, ih, cost, pow_add, mul_assoc, List.length_cons,
      show a + (u.length+1) = a+1+u.length by omega]

theorem zeros (a : ℕ) (u : List Bool) (w : W) {z : ℂ} (hz : z ≠ 0) :
    rootMultiplicity z (P a (block true u ++ w)) = rootMultiplicity z (P (a+u.length) w) := by
  have hn := WordSeries.nonzero a (block true u ++ w)
  rw [numerator] at hn ⊢
  have h : ¬ IsRoot (X ^ cost a u : ℂ[X]) z := by
    rw [IsRoot,eval_pow,eval_X]
    exact pow_ne_zero _ hz
  rw [rootMultiplicity_mul hn, rootMultiplicity_eq_zero h, zero_add]

theorem sign_word (a : ℕ) (u : List Bool) (w : W) :
    signs a (block true u ++ w) = signs (a+u.length) w := by
  induction u generalizing a with
  | nil => simp [block]
  | cons b u ih =>
    rw [List.length_cons,show a+(u.length+1) = a+1+u.length by omega, ← ih]
    simp [signs, prepend, List.replicate_succ', block]

theorem orders (a : ℕ) (u : List Bool) (w : W) {d : ℕ} (hd : 0 < d) :
    hit a (block true u ++ w) d ↔ hit (a+u.length) w d := by
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  rw [← WordFull.pole_iff hd hz, ← WordFull.pole_iff hd hz,
    zeros a u w (hz.ne_zero hd.ne'), List.length_append, block_length, ← Nat.add_assoc]

theorem least (a : ℕ) (u : List Bool) (w : W) :
    T a (block true u ++ w) = T (a+u.length) w := by
  have h (t : ℕ) : T a (block true u ++ w) ∣ t ↔ T (a+u.length) w ∣ t := by
    simp only [T, One.fold_dvd_iff, decide_eq_true_eq, List.length_append,
      block_length, ← Nat.add_assoc]
    exact ⟨fun f d hd hu hh => f d hd hu ((orders a u w hd).mpr hh),
           fun f d hd hu hh => f d hd hu ((orders a u w hd).mp hh)⟩
  exact Nat.dvd_antisymm ((h _).mpr (dvd_refl _)) ((h _).mp (dvd_refl _))

theorem lattice (u : List Bool) (w : W) (t : ℕ) :
    Quasi.HasPeriod (fun N => (WordLattice.count 0 (block true u ++ w) N : ℂ)) t ↔
      0 < t ∧ T u.length w ∣ t := by
  rw [WordLattice.period,least,zero_add]

end PathPeriods.WordPrefix
