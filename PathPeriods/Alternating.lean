module

public import Std

@[expose] public section

/-!
Finite alternating binomial sums. We define the usual binomial coefficients
by Pascal's recursion to keep this argument within Std.
-/

namespace PathPeriods.Alternating

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | u + 1, k + 1 => binom u (k+1) + binom u k

theorem pascal (u k : Nat) : binom (u+1) (k+1) = binom u (k+1) + binom u k := rfl

theorem mark (u k : Nat) :
    (k+1) * binom (u+1) (k+1) = (u+1) * binom u k := by
  induction u generalizing k with
  | zero => cases k <;> simp [binom]
  | succ u ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [binom, Nat.mul_one] at h ⊢
      omega
    | succ k =>
      rw [pascal (u+1) (k+1), Nat.mul_add,
        ih (k+1), Nat.succ_mul (k+1), ih k, Nat.succ_mul (u+1),
        pascal u k, Nat.mul_add]
      omega

def term (u W k : Nat) : Rat :=
  (binom u k : Rat) / ((W-k : Nat) : Rat)

/-- A signed truncation with positive last term. -/
def signed (u W : Nat) : Nat → Rat
  | 0 => term u W 0
  | v + 1 => term u W (v+1) - signed u W v

/-- The unmodified sum from k = 0 to k = v. -/
def sum (u W : Nat) : Nat → Rat
  | 0 => term u W 0
  | v + 1 => sum u W v + (-1 : Rat)^(v+1) * term u W (v+1)

theorem mark_cast (u k : Nat) :
    ((k+1 : Nat) : Rat) * (binom (u+1) (k+1) : Rat)
      = ((u+1 : Nat) : Rat) * (binom u k : Rat) := by
  rw [← Rat.natCast_mul, ← Rat.natCast_mul, mark]

theorem split {W : Nat} (u k : Nat) (hk : k + 1 < W) :
    (W : Rat) * term (u+1) W (k+1) =
      (binom u (k+1) : Rat) + (binom u k : Rat) +
        ((u+1 : Nat) : Rat) * term u (W-1) k := by
  have hn : (W : Rat) = ((W-(k+1) : Nat) : Rat) + ((k+1 : Nat) : Rat) := by
    rw [← Rat.natCast_add, Nat.sub_add_cancel (by omega)]
  have hp : 0 < ((W-(k+1) : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have hD : W-1-k = W-(k+1) := by omega
  have hB : (binom (u+1) (k+1) : Rat) =
      (binom u (k+1) : Rat) + (binom u k : Rat) := by rw [binom, Rat.natCast_add]
  unfold term
  rw [hn, hD, Rat.div_def, Rat.div_def, Rat.add_mul,
    ← Rat.mul_assoc, Rat.mul_comm ((W-(k+1) : Nat) : Rat), Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_lt hp).symm, Rat.mul_one, ← Rat.mul_assoc,
    mark_cast, hB, Rat.mul_assoc]

theorem zero_term {W : Nat} (u : Nat) (h : 0 < W) :
    (W : Rat) * term u W 0 = 1 := by
  have hp := Rat.natCast_pos.mpr h
  rw [term, binom, Nat.sub_zero, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_lt hp).symm]
  rfl

private theorem mul_sub (a b c : Rat) : a * (b - c) = a*b - a*c := by grind

/-- A single recurrence covering both proper truncation and v = u. -/
theorem recurrence {W : Nat} (u v : Nat) (hv : v+1 < W) :
    (W : Rat) * signed (u+1) W (v+1) =
      (binom u (v+1) : Rat) + ((u+1 : Nat) : Rat) * signed u (W-1) v := by
  induction v with
  | zero =>
    rw [signed, signed, mul_sub, split u 0 hv, signed, zero_term _ (by omega)]
    have h : (binom u 0 : Rat) = 1 := by rw [binom]; rfl
    rw [h]
    grind
  | succ v ih =>
    rw [signed, mul_sub, split u (v+1) hv, ih (by omega), signed]
    grind

theorem signed_pos {u v W : Nat} (hu : v ≤ u) (hv : v < W) :
    0 < signed u W v := by
  induction v generalizing u W with
  | zero =>
    apply Rat.lt_of_mul_lt_mul_left (c := (W : Rat)) _ Rat.natCast_nonneg
    rw [Rat.mul_zero, signed, zero_term u hv]
    decide
  | succ v ih =>
    cases u with
    | zero => omega
    | succ u =>
      apply Rat.lt_of_mul_lt_mul_left (c := (W : Rat)) _ Rat.natCast_nonneg
      rw [Rat.mul_zero, recurrence u v hv]
      have hB : 0 ≤ (binom u (v+1) : Rat) := Rat.natCast_nonneg
      have hU : 0 < ((u+1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
      have hp := Rat.mul_pos hU (ih (u := u) (W := W-1) (by omega) (by omega))
      grind

theorem sum_eq (u W v : Nat) :
    sum u W v = (-1 : Rat)^v * signed u W v := by
  induction v with
  | zero => simp [sum, signed]
  | succ v ih =>
    rw [sum, ih, signed, Rat.pow_succ]
    grind

private theorem sign_squared (v : Nat) : (-1 : Rat)^v * (-1 : Rat)^v = 1 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Rat.pow_succ]
    grind

theorem sum_sign {u v W : Nat} (hu : v ≤ u) (hv : v < W) :
    0 < (-1 : Rat)^v * sum u W v := by
  rw [sum_eq, ← Rat.mul_assoc, sign_squared, Rat.one_mul]
  exact signed_pos hu hv

theorem sum_ne_zero {u v W : Nat} (hu : v ≤ u) (hv : v < W) :
    sum u W v ≠ 0 := by
  have h := sum_sign hu hv
  intro hz
  rw [hz, Rat.mul_zero] at h
  exact Rat.lt_irrefl h

end PathPeriods.Alternating
