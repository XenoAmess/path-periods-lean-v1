module

public import PathPeriods.ThreeForced

@[expose] public section

namespace PathPeriods.BlockRoot

open Polynomial hiding factor
open SingleGaussian Poles ThreePhase

noncomputable section

private theorem phase_prod (z : ℂ) (n : ℕ) :
    phase z n = ∏ j ∈ Finset.range n, -z^(j+1) := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    have he : (n+1)*(n+1+1)/2 = n*(n+1)/2 + (n+1) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [Nat.mul_add 2, Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _),
        Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)]
      ring
    unfold phase
    rw [he, pow_add, pow_succ (-1 : ℂ)]
    ring

/-- On the last row before a carry the residual Gaussian cancels the phase. -/
private theorem last_row {d L : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d)
    (hl : 0 < L) (hd : L < d) :
    phase z (L-1) * (G (L-1) (d-L)).eval z = 1 := by
  apply mul_right_cancel₀ (eval_Q_ne_zero hz (show L-1 < d by omega))
  rw [mul_assoc, SingleGaussian.symmetry, eval_block, phase_prod, one_mul,
    ← Finset.prod_range_reflect (fun j => 1 - z^(d-L+j+1)) (L-1),
    ← Finset.prod_mul_distrib, Q, eval_prod]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have he : (j+1) + (d-L+(L-1-1-j)+1) = d := by omega
  rw [factor, eval_sub, eval_one, eval_pow, eval_X, neg_mul, mul_sub, mul_one,
    ← pow_add, he, hz.pow_eq_one, neg_sub]

private theorem split_phase (z : ℂ) (a b : ℕ) :
    phase z a * z^((a+(b+1))*(b+1)) = -phase z (a+(b+1)) * phase z b := by
  have he : a*(a+1)/2 + (a+(b+1))*(b+1) =
      (a+(b+1))*(a+(b+1)+1)/2 + b*(b+1)/2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [Nat.mul_add 2, Nat.mul_add 2, Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _),
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _),
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)]
    ring
  have hs : -((-1 : ℂ)^(a+(b+1))) * (-1)^b = (-1)^a := by
    rw [pow_add, pow_succ, mul_neg_one, mul_neg, neg_neg, mul_assoc, ← pow_add,
      ← Nat.two_mul, pow_mul]
    simp
  unfold phase
  rw [mul_assoc, ← pow_add, he, pow_add, ← neg_mul, mul_mul_mul_comm, hs]

private theorem residual {d L c : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d)
    (hl : 0 < L) (hd : L < d) (hc : L ≤ c) :
    phase z (c-L) * (G (L-1) (d-L)).eval z = -phase z c * (z^(c*L))⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (hz.ne_zero (by omega)))).2
  have hp := split_phase z (c-L) (L-1)
  rw [Nat.sub_add_cancel hl, Nat.sub_add_cancel hc] at hp
  rw [mul_right_comm, hp, mul_assoc, last_row hz hl hd, mul_one]

/-- Extract the common phase and the binomial weight for a nonzero residue L. -/
theorem ratio {u d L t c : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d)
    (hl : 0 < L) (hd : L < d) (ht : t < u) (hj : t*d+L ≤ c) :
    phase z (c-(t*d+L)) * (G (t*d+L-1) (u*d-(t*d+L))).eval z * (u : ℂ) / (↑(u-t) : ℂ) =
      -phase z c * (z^(c*L))⁻¹ * ((-1:ℂ)^t * (u.choose t : ℂ)) := by
  have hd' : 0 < d := by omega
  have hidx : u*d-(t*d+L) = (u-t-1)*d+(d-L) := by
    have hu : u*d = ((u-t-1)*d + t*d)+d := by
      rw [← Nat.add_mul, ← Nat.succ_mul, show (u-t-1+t).succ = u by omega]
    omega
  have hbin : ((u-1).choose t : ℂ) * (u : ℂ) = (u.choose t : ℂ) * (↑(u-t) : ℂ) := by
    have h := Nat.choose_mul_succ_eq (u-1) t
    rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at h
    rw [← Nat.cast_mul, ← Nat.cast_mul, h]
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (by omega : u-t ≠ 0))).2
  rw [show t*d+L-1 = t*d+(L-1) by omega, hidx,
    ThreeLucas.lucas hd' hz t (u-t-1) (L-1) (d-L) (by omega),
    show t+(u-t-1) = u-1 by omega, shift hd' hz (c-(t*d+L)) t,
    show c-(t*d+L)+t*d = c-L by omega, ← residual hz hl hd (by omega : L ≤ c),
    mul_assoc (phase z (c-L) * _), mul_assoc ((-1 : ℂ)^t) (u.choose t : ℂ), ← hbin]
  ac_rfl

end
end PathPeriods.BlockRoot
