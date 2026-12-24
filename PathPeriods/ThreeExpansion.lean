module

public import PathPeriods.SingleGaussian

@[expose] public section

namespace PathPeriods.ThreeExpansion

open Polynomial hiding factor
open Poles SingleGaussian

noncomputable section

private def weight (M k : ℕ) : ℂ[X] :=
  (-1 : ℂ[X])^k * X^(k*(k+1)/2 + k*M)

private def term (M c k : ℕ) : ℂ[X] :=
  weight M k * G k (c-k)

private theorem shift (M c k : ℕ) (hk : k ≤ c) :
    weight M (k+1) * X^(c-k) = -(weight M k * X^(M+c+1)) := by
  have h : (k+1)*(k+1+1)/2 + (k+1)*M + (c-k) =
      k*(k+1)/2 + k*M + (M+c+1) := by
    rw [show (k+1)*(k+1+1) = k*(k+1) + 2*(k+1) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.succ_mul]
    omega
  unfold weight
  rw [pow_succ (-1 : ℂ[X]), mul_assoc, ← pow_add, h, pow_add _ _ (M+c+1)]
  ring

private theorem interior (M c k : ℕ) (hk : k < c) :
    term M (c+1) (k+1) = term M c (k+1) - term M c k * X^(M+c+1) := by
  have hp : G (k+1) (c-k) =
      G (k+1) (c-(k+1)) + X^(c-k) * G k (c-k) := by
    rw [symmetry (k+1) (c-k), symmetry (k+1) (c-(k+1)), symmetry k (c-k),
      show c-k = c-(k+1)+1 by omega, pascal]
  unfold term
  rw [Nat.add_sub_add_right, hp, mul_add, ← mul_assoc _ (X^(c-k) : ℂ[X]),
    shift M c k hk.le]
  ring

private theorem step (M c : ℕ) :
    (∑ k ∈ Finset.range (c+1+1), term M (c+1) k) =
      (∑ k ∈ Finset.range (c+1), term M c k) * factor ℂ (M+c+1) := by
  have h₀ : term M (c+1) 0 = term M c 0 := by simp [term, G_zero_left]
  have hlast : term M (c+1) (c+1) = -(term M c c * X^(M+c+1)) := by
    simpa [term, G_zero_right] using shift M c c le_rfl
  have hmid : (∑ k ∈ Finset.range c, term M (c+1) (k+1)) =
      ∑ k ∈ Finset.range c, (term M c (k+1) - term M c k * X^(M+c+1)) :=
    Finset.sum_congr rfl fun k hk => interior M c k (Finset.mem_range.mp hk)
  rw [Finset.sum_range_succ' (term M (c+1)), Finset.sum_range_succ _ c,
    hmid, Finset.sum_sub_distrib, ← Finset.sum_mul, hlast, h₀, factor, mul_sub, mul_one]
  nth_rw 1 [Finset.sum_range_succ' (term M c) c]
  rw [Finset.sum_range_succ (term M c) c]
  ring

/-- Finite q-binomial expansion of the tail rectangle with denominators cleared. -/
theorem expansion (M c : ℕ) :
    Q ℂ c * G M c =
      ∑ k ∈ Finset.range (c+1), (-1 : ℂ[X])^k * X^(k*(k+1)/2 + k*M) * G k (c-k) := by
  rw [mul_comm, block_product]
  change _ = ∑ k ∈ Finset.range (c+1), term M c k
  induction c with
  | zero => simp [term, weight, G_zero_left]
  | succ c ih => rw [Finset.prod_range_succ, ih, step]

/-- Absorb the middle block of factors after shifting its weights by k. -/
theorem adjust (b c k : ℕ) (hk : k ≤ c) :
    G k (c-k) * Q ℂ (b+c) * Q ℂ k = Q ℂ c * G (c-k) (b+k) * Q ℂ (b+k) := by
  apply mul_right_cancel₀ (Q_ne_zero (K := ℂ) (c-k))
  calc
    _ = G k (c-k) * Q ℂ k * Q ℂ (c-k) * Q ℂ (b+c) := by ac_rfl
    _ = Q ℂ c * (G (c-k) (b+k) * Q ℂ (c-k) * Q ℂ (b+k)) := by
      rw [product, product, show k+(c-k) = c by omega, show c-k+(b+k) = b+c by omega]
    _ = _ := by ac_rfl

end

end PathPeriods.ThreeExpansion
