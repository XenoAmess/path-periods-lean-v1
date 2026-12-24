module

public import PathPeriods.Moments
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
A nonzero root has multiplicity strictly smaller than the number of
summands in any monomial presentation. Subtracting a scalar multiple
of the polynomial from its Euler derivative removes a chosen summand.
-/

namespace PathPeriods.Cutoff

open Polynomial
open scoped Polynomial
open PathPeriods.Moments

private theorem elimination {p : ℂ[X]} {z : ℂ} (hz : z ≠ 0) (hp : p ≠ 0)
    (hr : p.IsRoot z) (a : ℂ) :
    euler p - C a * p ≠ 0 ∧
      rootMultiplicity z p - 1 ≤ rootMultiplicity z (euler p - C a * p) := by
  have hpos := (rootMultiplicity_pos hp).mpr hr
  have he := euler_mult hz hp hr
  have hq : euler p - C a * p ≠ 0 := by
    intro h
    have hd : p ∣ euler p := (sub_eq_zero.mp h).symm ▸ dvd_mul_left p (C a)
    have := rootMultiplicity_le_rootMultiplicity_of_dvd (euler_ne_zero hp hr) hd z
    omega
  refine ⟨hq, (le_rootMultiplicity_iff hq).mpr (dvd_sub ?_ ?_)⟩
  · rw [← he]
    exact pow_rootMultiplicity_dvd _ _
  · exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff hp).mp (Nat.sub_le _ _)) _

private theorem elimination_sum {ι : Type*} (s : Finset ι) (w : ι → ℂ) (e : ι → ℕ)
    (a : ℂ) :
    euler (∑ i ∈ s, C (w i) * X ^ e i) - C a * (∑ i ∈ s, C (w i) * X ^ e i) =
      ∑ i ∈ s, C (w i * (e i : ℂ) - a * w i) * X ^ e i := by
  rw [euler, derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← euler, euler_term, map_sub, sub_mul, map_mul C a, mul_assoc]

/-- Repeated exponents and zero weights are allowed. -/
theorem bound {ι : Type*} (s : Finset ι) (w : ι → ℂ) (e : ι → ℕ) {z : ℂ}
    (hz : z ≠ 0) (hp : (∑ i ∈ s, C (w i) * X ^ e i) ≠ 0) :
    rootMultiplicity z (∑ i ∈ s, C (w i) * X ^ e i) < s.card := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    by_cases hr : (∑ j ∈ insert i s, C (w j) * X ^ e j).IsRoot z
    · have h := elimination hz hp hr (e i)
      rw [elimination_sum, Finset.sum_insert hi, mul_comm (w i), sub_self, map_zero,
        zero_mul, zero_add] at h
      have ht := ih (fun j => w j * (e j : ℂ) - (e i : ℂ) * w j) h.1
      have := h.2
      omega
    · rw [rootMultiplicity_eq_zero hr]
      exact Nat.zero_lt_succ _

end PathPeriods.Cutoff
