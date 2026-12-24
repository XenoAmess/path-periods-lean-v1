module

public import PathPeriods.SingleGaussian
public import PathPeriods.IntegerTest

@[expose] public section

namespace PathPeriods.ThreeNumerator

open Polynomial hiding factor
open Poles SingleGaussian

noncomputable section

/-- Index the summands by k = c - j, so the omitted exponent increases with k. -/
def rest (a b c k : ℕ) : ℂ[X] :=
  ∏ i ∈ (Finset.range (c+1)).erase k, factor ℂ (a+b+1+i)

def H (a b c : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (c+1),
    (-1 : ℂ[X])^k * X^(k*(k+1)/2) * G (c-k) (b+k) * rest a b c k

theorem split_tail (a b c k : ℕ) (hk : k ≤ c) :
    tail ℂ (a+(b+c)+1) (c+1) = factor ℂ (a+b+1+k) * rest a b c k := by
  unfold tail rest
  rw [Finset.mul_prod_erase _ (fun i => factor ℂ (a+b+1+i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)),
    ← Finset.prod_range_reflect (fun i => factor ℂ (a+b+1+i))]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  congr 1
  omega

private theorem degree_twice (k : ℕ) : 2 * (Q ℂ k).natDegree = k * (k+1) := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    rw [degree_Q_step, Nat.mul_add, ih]
    ring

/-- The triangular shift and the rectangle fit in Q of length b+c.
The omitted tail factor supplies the strict inequality. -/
private theorem term_lt (a b c k : ℕ) (hk : k ≤ c) :
    ((-1 : ℂ[X])^k * X^(k*(k+1)/2) * G (c-k) (b+k) * rest a b c k).natDegree <
      (den ℂ a (b+c) (a+(b+c)+1) c).natDegree := by
  have hr : rest a b c k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => factor_ne_zero (by omega)
  have hf : factor ℂ (a+b+1+k) ≠ 0 := factor_ne_zero (by omega)
  have hQ := degree_Q_add (c-k) (b+k)
  rw [show c-k+(b+k) = b+c by omega, degree_Q_add b k] at hQ
  have ht := degree_twice k
  rw [den, split_tail a b c k hk,
    natDegree_mul (mul_ne_zero (Q_ne_zero _) (Q_ne_zero _)) (mul_ne_zero hf hr),
    natDegree_mul (Q_ne_zero _) (Q_ne_zero _), natDegree_mul hf hr, degree_factor]
  refine lt_of_le_of_lt natDegree_mul_le ?_
  refine lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le _) ?_
  refine lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right natDegree_mul_le _) _) ?_
  rw [natDegree_pow, natDegree_neg, natDegree_one, Nat.mul_zero, natDegree_X_pow, natDegree_G]
  omega

theorem proper (a b c : ℕ) :
    (H a b c).natDegree < (den ℂ a (b+c) (a+(b+c)+1) c).natDegree := by
  let D := (den ℂ a (b+c) (a+(b+c)+1) c).natDegree
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (term_lt a b c 0 (Nat.zero_le _))
  refine lt_of_le_of_lt (b := D-1) ?_ (by omega)
  unfold H
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  exact Nat.le_sub_one_of_lt (term_lt a b c k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

/-- Use the same Pascal recursion over the integers. -/
def GZ : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | u+1, v+1 => GZ u (v+1) + X^(u+1) * GZ (u+1) v

theorem map_GZ (u v : ℕ) : (GZ u v).map (Int.castRingHom ℂ) = G u v := by
  induction u generalizing v with
  | zero => simp [GZ, G_zero_left]
  | succ u ih =>
    induction v with
    | zero => simp [GZ, G_zero_right]
    | succ v ih' =>
      rw [GZ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        ih, ih', pascal]

def HZ (a b c : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (c+1),
    (-1 : ℤ[X])^k * X^(k*(k+1)/2) * GZ (c-k) (b+k) *
      ∏ i ∈ (Finset.range (c+1)).erase k, (1 - X^(a+b+1+i))

theorem map_HZ (a b c : ℕ) : (HZ a b c).map (Int.castRingHom ℂ) = H a b c := by
  simp only [HZ, H, rest, factor, Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_X,
    Polynomial.map_sub, map_GZ]

theorem integer (a b c : ℕ) :
    H a b c = IntegerTest.numerator (HZ a b c).support (HZ a b c).coeff id := by
  rw [← map_HZ]
  conv_lhs => rw [as_sum_support_C_mul_X_pow (HZ a b c)]
  simp only [IntegerTest.numerator, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, id_eq]
  rfl

end

end PathPeriods.ThreeNumerator
