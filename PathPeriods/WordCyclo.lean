module

public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

namespace PathPeriods.WordCyclo

open Polynomial

/-- A nonzero integer polynomial of degree below φ(d) cannot vanish at a primitive d-th root. -/
theorem nonzero {d : ℕ} {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (f : ℤ[X]) (hf : f ≠ 0) (h : f.natDegree < Nat.totient d) :
    (f.map (Int.castRingHom ℂ)).eval z ≠ 0 := by
  intro he
  have hc : cyclotomic d ℤ ∣ f := by
    rw [cyclotomic_eq_minpoly hz hd]
    apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral hd)
    rw [aeval_def, eval₂_eq_eval_map]
    exact he
  have hle := natDegree_le_of_dvd hc hf
  rw [natDegree_cyclotomic] at hle
  exact h.not_ge hle

/-- At least half of all residue classes modulo a prime power are units. -/
theorem prime_half {p i : ℕ} (hp : Nat.Prime p) (hi : 0 < i) :
    p^i ≤ 2 * Nat.totient (p^i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Nat.totient_prime_pow_succ hp, pow_succ, Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (by have := hp.two_le; omega)

/-- Only the factor at 2 can cost a factor of two in the squared totient estimate. -/
private theorem bound {d c : ℕ} (hc : 1 ≤ c) (he : 2 ∣ d → 2 ≤ c) :
    d ≤ c * d.totient^2 := by
  induction d using Nat.recOnPrimePow generalizing c with
  | zero => exact Nat.zero_le _
  | one => simpa using hc
  | prime_pow_mul a p i hp ha hi ih =>
    rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr ha).pow_left i), mul_pow]
    have h := prime_half hp hi
    by_cases h2 : p = 2
    · subst p
      have hc' := he (dvd_mul_of_dvd_left (dvd_pow_self 2 hi.ne') a)
      have ha' := ih (c := 1) le_rfl (fun h => (ha h).elim)
      rw [one_mul] at ha'
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (h.trans (Nat.mul_le_mul hc' (Nat.le_self_pow (by decide) _))) ha'
    · have hφ : 2 ≤ (p^i).totient := by
        rw [Nat.totient_prime_pow hp hi]
        have := hp.two_le
        exact le_trans (show 2 ≤ p-1 by omega)
          (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
      rw [Nat.mul_left_comm c]
      exact Nat.mul_le_mul (h.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hφ))
        (ih hc (fun h => he (dvd_mul_of_dvd_right h _)))

theorem totient_square (d : ℕ) : d ≤ 2 * d.totient^2 :=
  bound (by decide) (fun _ => le_rfl)

end PathPeriods.WordCyclo
