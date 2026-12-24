module

public import PathPeriods.SingleGaussian
public import PathPeriods.Lucas

@[expose] public section

namespace PathPeriods.ThreeLucas

open Polynomial hiding factor
open SingleGaussian Poles

/-- No carry between the two remainders, with the two block counts explicit. -/
theorem lucas {d : ℕ} {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (k l r s : ℕ) (hrs : r + s < d) :
    (G (k*d+r) (l*d+s)).eval z = ((k+l).choose k : ℂ) * (G r s).eval z := by
  have hr : r < d := by omega
  have hs : s < d := by omega
  have hm (a b : ℕ) (hb : b < d) : (a*d+b)%d = b := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  have hq (a b : ℕ) (hb : b < d) : (a*d+b)/d = a := by
    rw [Nat.mul_comm a d, Nat.mul_add_div hd, Nat.div_eq_of_lt hb, Nat.add_zero]
  rw [symmetry, Lucas.no_carry hd hz (by rw [hm l s hs, hm k r hr]; omega),
    hm l s hs, hm k r hr, hq l s hs, hq k r hr, Nat.add_comm l k, symmetry s r]

/-- The residual Gaussian is nonzero because its top index is below the order. -/
theorem small_ne {d : ℕ} {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    {r s : ℕ} (hrs : r + s < d) : (G r s).eval z ≠ 0 := by
  intro h
  have hQ := Q_mult hd hz (r+s)
  rw [Nat.div_eq_of_lt hrs] at hQ
  have hroot : IsRoot (Q ℂ (r+s)) z := by
    rw [IsRoot.def, ← product, eval_mul, eval_mul, h, zero_mul, zero_mul]
  exact ((rootMultiplicity_pos (Q_ne_zero _)).mpr hroot).ne' hQ

end PathPeriods.ThreeLucas
