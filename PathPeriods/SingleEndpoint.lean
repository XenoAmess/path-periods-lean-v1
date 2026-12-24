module

public import PathPeriods.Single
public import PathPeriods.SingleGaussian

@[expose] public section

/-!
The endpoint with residue d-1. A product in the reverse order avoids
negative exponents. The sign is recorded by a congruence modulo 2d.
-/

namespace PathPeriods.SingleEndpoint

open Polynomial Poles SingleGaussian

variable {d r : ℕ} {ζ : ℂ}

theorem root_pow_iff (hd : 2 ≤ d) (hz : IsPrimitiveRoot ζ d) (u v : ℕ) :
    ζ^u = ζ^v ↔ u ≡ v [MOD d] := by
  have h (m : ℕ) : ζ^(m%d) = ζ^m := by
    rw [hz.eq_orderOf,pow_mod_orderOf]
  constructor
  · intro he
    exact hz.pow_inj (Nat.mod_lt _ (by omega : 0 < d)) (Nat.mod_lt _ (by omega))
      ((h u).trans (he.trans (h v).symm))
  · intro he
    change u % d = v % d at he
    rw [← h u,← h v,he]

theorem half_sign (hd : 2 ≤ d) (hz : IsPrimitiveRoot ζ d) (he : Even (r*d)) :
    ζ^(r*d/2) = (-1 : ℂ)^r := by
  rcases Nat.even_or_odd r with hr|hr
  · rw [hr.neg_one_pow]
    obtain ⟨u,hu⟩ := hr
    have hu' : r*d/2 = u*d := by
      rw [hu,Nat.add_mul]
      omega
    rw [hu',pow_mul',hz.pow_eq_one,one_pow]
  · have hd' : Even d := by
      rcases Nat.even_or_odd d with h|h
      · exact h
      · exact False.elim ((hr.mul h).not_two_dvd_nat he.two_dvd)
    have hsq : (ζ^(d/2))^2 = 1 := by
      rw [← pow_mul,Nat.div_two_mul_two_of_even hd',hz.pow_eq_one]
    have hn : ζ^(d/2) = -1 := (sq_eq_one_iff.mp hsq).resolve_left
      (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    have h : r*d/2 = d/2*r := by
      have heq : r*d = (d/2*r)*2 := by
        rw [Nat.mul_right_comm, Nat.div_two_mul_two_of_even hd', Nat.mul_comm]
      omega
    rw [h,pow_mul,hn]

/-- Keep both sides doubled so that odd signs and odd orders do not
introduce a division by two modulo d. -/
theorem signed_pow_iff (hd : 2 ≤ d) (hz : IsPrimitiveRoot ζ d) (r u v : ℕ) :
    ζ^u = (-1 : ℂ)^r * ζ^v ↔ 2*u ≡ r*d + v*2 [MOD 2*d] := by
  by_cases he : Even (r*d)
  · rw [← half_sign hd hz he,← pow_add,root_pow_iff hd hz]
    have h : 2*(r*d/2+v) = r*d + v*2 := by
      rw [Nat.mul_add,Nat.two_mul_div_two_of_even he,Nat.mul_comm 2 v]
    rw [← h]
    exact ⟨Nat.ModEq.mul_left' _,Nat.ModEq.mul_left_cancel' (by decide)⟩
  · have ho : Odd (r*d) := by
      rw [Nat.odd_iff]
      rw [Nat.even_iff] at he
      omega
    constructor
    · intro h
      have h' := congrArg (fun z : ℂ => z^d) h
      have ha (n : ℕ) : (ζ^n)^d = 1 := by rw [← pow_mul,pow_mul',hz.pow_eq_one,one_pow]
      rw [mul_pow,ha,ha,← pow_mul,ho.neg_one_pow,mul_one] at h'
      exact False.elim (one_ne_zero (neg_eq_self.mp h'.symm))
    · intro h
      have hh := (h.dvd_iff (Nat.dvd_mul_right 2 d)).mp (Nat.dvd_mul_right 2 u)
      exact False.elim (ho.not_two_dvd_nat
        ((Nat.dvd_add_left (Nat.dvd_mul_left 2 v)).mp hh))

def tri (r : ℕ) := ∑ i ∈ Finset.range r, (i+1)

theorem tri_twice (r : ℕ) : 2*tri r = (r+1)*r := by
  have h := Finset.sum_range_id_mul_two (r+1)
  rw [Finset.sum_range_succ',Nat.add_zero,Nat.add_sub_cancel,Nat.mul_comm _ 2] at h
  exact h

/-- Multiplying through by the triangular power leaves just a sign. -/
theorem endpoint_eval (h : r < d) (hz : IsPrimitiveRoot ζ d) :
    ζ^(tri r) * (G (d-1-r) r).eval ζ = (-1 : ℂ)^r := by
  apply mul_right_cancel₀ (eval_Q_ne_zero hz h)
  rw [mul_assoc,eval_block,← Finset.prod_range_reflect (fun j => 1 - ζ^(d-1-r+j+1)) r]
  rw [tri,← Finset.prod_pow_eq_pow_sum]
  rw [Q,eval_prod,← Finset.prod_mul_distrib]
  have hs : (-1 : ℂ)^r = ∏ _j ∈ Finset.range r, (-1 : ℂ) := by
    rw [Finset.prod_const,Finset.card_range]
  rw [hs,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp only [Poles.factor,eval_sub,eval_one,eval_pow,eval_X]
  rw [mul_sub,mul_one,← pow_add,show j+1+(d-1-r+(r-1-j)+1) = d by omega,hz.pow_eq_one]
  rw [neg_one_mul,neg_sub]

/-- The shift by r+1 clears the negative exponent on the right and
uses the same formula for r=1 as for longer residues. -/
theorem endpoint_iff (hd : 2 ≤ d) (hr : 1 ≤ r) (h : r < d) (hz : IsPrimitiveRoot ζ d) :
    (G (d-1-r) r).eval ζ = ζ^(d-1-r) ↔ Single.Congruence r d := by
  have he := endpoint_eval h hz
  have hm : ζ^(r+1)*ζ^(d-1-r) = 1 := by
    rw [← pow_add,show r+1+(d-1-r) = d by omega,hz.pow_eq_one]
  have hn := hz.ne_zero (Nat.ne_of_gt (lt_trans (show 0 < r from hr) h))
  rw [Single.Congruence,← tri_twice,← signed_pow_iff hd hz]
  constructor
  · intro e
    rw [e] at he
    rw [← he,mul_assoc,mul_comm (ζ^(d-1-r)),hm,mul_one]
  · intro e
    apply mul_left_cancel₀ (pow_ne_zero (tri r) hn)
    rw [he,e,mul_assoc,hm,mul_one]

end PathPeriods.SingleEndpoint
