module

public import PathPeriods.WordPrefix

@[expose] public section
noncomputable section

namespace PathPeriods.WordShift

open Polynomial Word WordFull WordSub WordPrefix Quasi

/-- Polynomials in the original weight variable for all residues. -/
def Represents (f : PowerSeries ℂ) (t : ℕ) (p : ℕ → ℂ[X]) : Prop :=
  ∀ n : ℕ, seq f n = (p (n % t)).eval (n : ℂ)

/-- Every coefficient from degree j upwards is periodic with step r. -/
def Common (t : ℕ) (p : ℕ → ℂ[X]) (j r : ℕ) : Prop :=
  0 < r ∧ ∀ n i : ℕ, j ≤ i →
    (p ((n+r) % t)).coeff i = (p (n % t)).coeff i

variable {t k : ℕ} {f g : PowerSeries ℂ} {p q : ℕ → ℂ[X]}

/-- Equality on the progression gives a polynomial identity, including the low weights. -/
theorem identity (ht : 0 < t) (he : g = PowerSeries.X ^ k * f)
    (hp : Represents f t p) (hq : Represents g t q) (n : ℕ) :
    p (n % t) = (q ((n+k) % t)).comp (X + C (k : ℂ)) := by
  let v : ℕ → ℂ := fun i => ((n+i*t : ℕ) : ℂ)
  have hi : Function.Injective v := by
    intro i j h
    have hu : n+i*t = n+j*t := Nat.cast_injective (R := ℂ) h
    exact Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel hu)
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨i,rfl⟩
  have hc : seq f (n+i*t) = seq g (n+i*t+k) := by
    rw [he,seq,seq,PowerSeries.coeff_X_pow_mul]
  rw [hp,hq,Nat.add_mul_mod_self_right,
      show (n+i*t+k) % t = (n+k) % t by
        rw [show n+i*t+k = n+k+i*t by omega,Nat.add_mul_mod_self_right]] at hc
  change eval (v i) (p (n % t)) = eval (v i) _
  rw [eval_comp,eval_add,eval_X,eval_C]
  simpa only [v,Nat.cast_add] using hc

private theorem eq_above (a b : ℂ[X]) (j : ℕ) :
    (∀ i, j ≤ i → a.coeff i = b.coeff i) ↔ (a-b).degree < (j : WithBot ℕ) := by
  simp only [degree_lt_iff_coeff_zero,coeff_sub,sub_eq_zero]

theorem common_iff (ht : 0 < t) (he : g = PowerSeries.X ^ k * f)
    (hp : Represents f t p) (hq : Represents g t q) (j r : ℕ) :
    Common t p j r ↔ Common t q j r := by
  have point (n : ℕ) :
      (∀ i, j ≤ i → (p ((n+r) % t)).coeff i = (p (n % t)).coeff i) ↔
      (∀ i, j ≤ i → (q ((n+k+r) % t)).coeff i = (q ((n+k) % t)).coeff i) := by
    have hd : 0 < (X + C (k : ℂ)).degree := by rw [degree_X_add_C]; exact zero_lt_one
    rw [eq_above,eq_above,identity ht he hp hq,identity ht he hp hq,
      show n+r+k = n+k+r by omega,← sub_comp,degree_comp hd,degree_X_add_C,mul_one]
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun n => ?_⟩
    have hk : k ≤ k*t := Nat.le_mul_of_pos_right _ ht
    have hs := (point (n+k*t-k)).mp (h _)
    rw [Nat.sub_add_cancel (by omega : k ≤ n+k*t),Nat.add_mul_mod_self_right,
      show n+k*t+r = n+r+k*t by omega,Nat.add_mul_mod_self_right] at hs
    exact hs
  · rintro ⟨hr,h⟩
    exact ⟨hr,fun n => (point n).mpr (h _)⟩

/-- The residue systems exist, and all their upper coefficient periods agree. -/
theorem all_common (u : List Bool) (w : W) :
    let t := T u.length w
    ∃ p q, Represents (F u.length w) t p ∧ Represents (F 0 (block true u ++ w)) t q ∧
      ∀ j r, Common t p j r ↔ Common t q j r := by
  have ht := T_pos u.length w
  have h₁ := (WordFull.marked u.length w).2.2.1
  have h₂ := (WordFull.marked 0 (block true u ++ w)).2.2.1
  rw [least,zero_add] at h₂
  obtain ⟨p,hp⟩ := (residue_iff ht).mp h₁
  obtain ⟨q,hq⟩ := (residue_iff ht).mp h₂
  have he := WordPrefix.series 0 u w
  rw [zero_add] at he
  exact ⟨p,q,hp,hq,common_iff ht he hp hq⟩

end PathPeriods.WordShift
