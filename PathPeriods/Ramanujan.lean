module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace PathPeriods.Ramanujan

open scoped ArithmeticFunction.Moebius
open Finset Polynomial

/-- The Ramanujan sum at the difference of two exponents.
The congruence expresses divisibility of the signed difference without truncating it. -/
def value (d r t : ℕ) : ℤ :=
  ∑ f ∈ d.divisors with r ≡ t [MOD f], (f : ℤ) * μ (d / f)

private theorem ratio_eq_one {d : ℕ} {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (r t : ℕ) : z ^ r * star (z ^ t) = 1 ↔ r ≡ t [MOD d] := by
  have h : z ^ t * star (z ^ t) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_pow, hz.norm'_eq_one hd.ne']
    simp
  constructor
  · intro e
    have ep : z ^ r = z ^ t := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h) (e.trans h.symm)
    apply hz.pow_inj (Nat.mod_lt r hd) (Nat.mod_lt t hd)
    rw [pow_eq_pow_of_modEq (Nat.mod_modEq r d) hz.pow_eq_one,
      pow_eq_pow_of_modEq (Nat.mod_modEq t d) hz.pow_eq_one, ep]
  · intro e
    rw [pow_eq_pow_of_modEq e hz.pow_eq_one, h]

private theorem geom_eval {d : ℕ} {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (r t : ℕ) : (∑ i ∈ range d, (z ^ r * star (z ^ t)) ^ i) =
      if r ≡ t [MOD d] then (d : ℂ) else 0 := by
  by_cases h : r ≡ t [MOD d]
  · rw [ite_eq_left h, (ratio_eq_one hd hz r t).mpr h]
    simp
  · rw [ite_eq_right h]
    have e : (z ^ r * star (z ^ t)) ^ d = 1 := by
      rw [mul_pow, ← star_pow, pow_right_comm z r d, pow_right_comm z t d, hz.pow_eq_one]
      simp
    apply mul_right_cancel₀ (sub_ne_zero.mpr (mt (ratio_eq_one hd hz r t).mp h))
    rw [geom_sum_mul, e, sub_self, zero_mul]

/-- Orthogonality of two powers, summing over all roots classified by exact order. -/
theorem sum_orders (r t : ℕ) (d : ℕ) (hd : 0 < d) :
    (∑ f ∈ d.divisors, ∑ z ∈ primitiveRoots f ℂ, z ^ r * star (z ^ t)) =
      if r ≡ t [MOD d] then (d : ℂ) else 0 := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  have hdis : (↑d.divisors : Set ℕ).PairwiseDisjoint (fun f => primitiveRoots f ℂ) :=
    fun _ _ _ _ h => IsPrimitiveRoot.disjoint h
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z d := ⟨_, Complex.isPrimitiveRoot_exp d hd.ne'⟩
  rw [← sum_biUnion hdis, ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
    ← geom_eval hd hz r t]
  symm
  refine sum_bij (fun i _ => z ^ i) ?_ ?_ ?_ ?_
  · intro i _
    rw [mem_nthRootsFinset hd, pow_right_comm, hz.pow_eq_one, one_pow]
  · exact fun _ hi _ hj h => hz.pow_inj (mem_range.mp hi) (mem_range.mp hj) h
  · intro w hw
    obtain ⟨i, hi, h⟩ := hz.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hd 1).mp hw)
    exact ⟨i, mem_range.mpr hi, h⟩
  · intro i _
    rw [mul_pow, ← star_pow, pow_right_comm z r i, pow_right_comm z t i]

/-- Möbius inversion recovers exactly the contribution of the primitive roots. -/
theorem eval (d r t : ℕ) (hd : 0 < d) :
    (value d r t : ℂ) = ∑ z ∈ primitiveRoots d ℂ, z ^ r * star (z ^ t) := by
  have h := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp (sum_orders r t) d hd
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (μ i : ℂ) *
    (if r ≡ t [MOD j] then (j : ℂ) else 0))] at h
  rw [← h, value, sum_filter, Int.cast_sum]
  refine sum_congr rfl fun f _ => ?_
  by_cases he : r ≡ t [MOD f] <;> simp [he, mul_comm]

end PathPeriods.Ramanujan
