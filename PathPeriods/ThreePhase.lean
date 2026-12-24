module

public import PathPeriods.ThreeFull
public import PathPeriods.Alternating

@[expose] public section

namespace PathPeriods.ThreePhase

noncomputable section

def phase (z : ℂ) (i : ℕ) := (-1 : ℂ)^i * z^(i*(i+1)/2)

/-- A complete block always contributes a minus sign, including at order one. -/
private theorem block {d : ℕ} {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    phase z d = -1 := by
  unfold phase
  rcases Nat.even_or_odd d with he | ho
  · have hmod := Nat.even_iff.mp he
    have hsq : (z^(d/2))^2 = 1 := by
      rw [← pow_mul, Nat.div_two_mul_two_of_even he, hz.pow_eq_one]
    have hhalf : z^(d/2) = -1 := (sq_eq_one_iff.mp hsq).resolve_left
      (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    have hmul : d*(d+1)/2 = d/2*(d+1) := by
      have heq : d*(d+1) = d/2*(d+1)*2 := by
        rw [Nat.mul_right_comm, Nat.div_two_mul_two_of_even he]
      omega
    rw [he.neg_one_pow, hmul, pow_mul, hhalf, pow_succ, he.neg_one_pow, one_mul, one_mul]
  · have he : Even (d+1) := by
      rw [Nat.even_iff]
      have h := Nat.odd_iff.mp ho
      omega
    have hmul : d*(d+1)/2 = d*((d+1)/2) := by
      have heq : d*(d+1) = d*((d+1)/2)*2 := by
        rw [Nat.mul_assoc, Nat.div_two_mul_two_of_even he]
      omega
    rw [ho.neg_one_pow, hmul, pow_mul, hz.pow_eq_one, one_pow, mul_one]

private theorem step {d : ℕ} {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d) (i : ℕ) :
    phase z (i+d) = phase z i * (-1) := by
  have ht : (i+d)*(i+d+1)/2 = i*(i+1)/2 + d*(d+1)/2 + d*i := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [Nat.mul_add 2, Nat.mul_add 2, Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _),
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _),
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)]
    ring
  rw [← block hd hz]
  unfold phase
  rw [ht, pow_add, pow_add, pow_add, pow_mul z d i, hz.pow_eq_one, one_pow, mul_one]
  ac_rfl

theorem shift {d : ℕ} {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d) (i k : ℕ) :
    phase z i = (-1 : ℂ)^k * phase z (i+k*d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, step hd hz, pow_succ, mul_mul_mul_comm]
    simpa using ih

private theorem binom_eq (u k : ℕ) : Alternating.binom u k = u.choose k := by
  induction u generalizing k with
  | zero => cases k <;> simp [Alternating.binom]
  | succ u ih =>
    cases k with
    | zero => simp [Alternating.binom]
    | succ k => rw [Alternating.pascal, ih, ih, Nat.choose_succ_succ, Nat.add_comm]

private theorem cast_sum (u W v : ℕ) :
    (∑ k ∈ Finset.range (v+1), (-1 : ℂ)^k * (u.choose k : ℂ) / (↑(W-k) : ℂ)) =
      (Alternating.sum u W v : ℂ) := by
  induction v with
  | zero => simp [Alternating.sum, Alternating.term, binom_eq]
  | succ v ih =>
    rw [Finset.sum_range_succ, ih, Alternating.sum, Alternating.term, binom_eq]
    push_cast
    rw [mul_div_assoc]

theorem nonzero {u W v : ℕ} (hu : v ≤ u) (hv : v < W) :
    (∑ k ∈ Finset.range (v+1), (-1 : ℂ)^k * (u.choose k : ℂ) / (↑(W-k) : ℂ)) ≠ 0 := by
  rw [cast_sum]
  exact Rat.cast_ne_zero.mpr (Alternating.sum_ne_zero hu hv)

end
end PathPeriods.ThreePhase
