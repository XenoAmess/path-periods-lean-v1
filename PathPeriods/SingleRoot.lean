module

public import PathPeriods.Poles
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Simplicity of unit-circle zeros of G - X^u for a reciprocal polynomial.
We compare Euler derivatives of a polynomial and its conjugate reversal.
Padding the degree avoids any hypothesis on natDegree G.
-/

namespace PathPeriods.SingleRoot

open Polynomial
open scoped ComplexConjugate

noncomputable section

variable {G : ℂ[X]} {z : ℂ} {L u d : ℕ}

private theorem circle_ne_zero (hz : ‖z‖ = 1) : z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)

private theorem circle_conj (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private theorem circle_infinite : Set.Infinite {w : ℂ | ‖w‖ = 1} := by
  let f (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (↑(n + 1 : ℕ) : ℂ))
  have hf (n : ℕ) : IsPrimitiveRoot (f n) (n + 1) :=
    Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)
  have hinj : Function.Injective f := by
    intro i j he
    have hi := (hf i).eq_orderOf
    rw [he, ← (hf j).eq_orderOf] at hi
    exact Nat.succ.inj hi
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  exact (hf n).norm'_eq_one (Nat.succ_ne_zero _)

/-- Evaluation of the Euler derivative. -/
def E (G : ℂ[X]) (z : ℂ) : ℂ := z * eval z (derivative G)

private theorem euler_pow (z : ℂ) (n : ℕ) : E (X ^ n) z = (n : ℂ) * z ^ n := by
  rw [E, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

private theorem euler_shift (z : ℂ) (G : ℂ[X]) (n : ℕ) :
    E (X ^ n * G) z = (n : ℂ) * z ^ n * eval z G + z ^ n * E G z := by
  rw [E, derivative_mul, eval_add, eval_mul, eval_mul, eval_pow, eval_X,
    mul_add, ← mul_assoc, ← E, euler_pow, E]
  ring

private theorem euler_sum {ι : Type*} (s : Finset ι) (w : ι → ℂ) (e : ι → ℕ) (z : ℂ) :
    E (∑ i ∈ s, C (w i) * X ^ e i) z =
      ∑ i ∈ s, (e i : ℂ) * (w i * z ^ e i) := by
  rw [E, derivative_sum, eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul, eval_mul, eval_C, mul_left_comm z, ← E, euler_pow, mul_left_comm]

private theorem euler_coeffs (G : ℂ[X]) (z : ℂ) :
    E G z = ∑ i ∈ Finset.range (G.natDegree + 1), (i : ℂ) * (G.coeff i * z ^ i) := by
  calc
    _ = E (∑ i ∈ Finset.range (G.natDegree + 1), C (G.coeff i) * X ^ i) z :=
      congrArg (fun P => E P z) G.as_sum_range_C_mul_X_pow
    _ = _ := euler_sum _ _ (fun i => i) _

private def dual (G : ℂ[X]) (N : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (G.natDegree + 1), C (conj (G.coeff i)) * X ^ (N - i)

private theorem eval_dual {N : ℕ} (hN : G.natDegree ≤ N) (hz : ‖z‖ = 1) :
    eval z (dual G N) = z ^ N * conj (eval z G) := by
  rw [dual, eval_finsetSum, eval_eq_sum_range (p := G), map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, circle_conj hz, inv_pow,
    pow_sub₀ z (circle_ne_zero hz) (by omega)]
  ring

private theorem euler_dual {N : ℕ} (hN : G.natDegree ≤ N) (hz : ‖z‖ = 1) :
    E (dual G N) z + z ^ N * conj (E G z) = (N : ℂ) * eval z (dual G N) := by
  rw [dual, euler_sum, euler_coeffs G, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_mul, map_natCast, map_pow,
    circle_conj hz, inv_pow, Nat.cast_sub (by omega),
    pow_sub₀ z (circle_ne_zero hz) (by omega)]
  ring

/-- Reciprocity on the unit circle determines the real part
of the rotated Euler derivative. -/
theorem euler_reciprocal
    (hG : ∀ w : ℂ, ‖w‖ = 1 → eval w G = w ^ L * conj (eval w G)) (hz : ‖z‖ = 1) :
    E G z + z ^ L * conj (E G z) = (L : ℂ) * eval z G := by
  let N := G.natDegree
  have hN : G.natDegree ≤ N + L := Nat.le_add_right _ _
  have hdual : dual G (N + L) = X ^ N * G := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply circle_infinite.mono
    intro w hw
    change eval w (dual G (N + L)) = eval w (X ^ N * G)
    rw [eval_dual hN hw, eval_mul, eval_pow, eval_X, pow_add, mul_assoc, ← hG w hw]
  have he := euler_dual hN hz
  rw [hdual, euler_shift, eval_mul, eval_pow, eval_X, pow_add, Nat.cast_add] at he
  apply mul_left_cancel₀ (pow_ne_zero N (circle_ne_zero hz))
  calc
    _ = ((N : ℂ) * z ^ N * eval z G + z ^ N * E G z + z ^ N * z ^ L * conj (E G z)) -
        (N : ℂ) * z ^ N * eval z G := by ring
    _ = _ := by rw [he]; ring

/-- First-order contact with the monomial forces the central exponent. -/
theorem contact
    (hG : ∀ w : ℂ, ‖w‖ = 1 → eval w G = w ^ L * conj (eval w G)) (hz : ‖z‖ = 1)
    (hr : IsRoot (G - X ^ u) z) (hdr : IsRoot (derivative (G - X ^ u)) z) :
    2 * u = L := by
  rw [IsRoot.def, eval_sub, sub_eq_zero, eval_pow, eval_X] at hr
  rw [IsRoot.def, derivative_sub, eval_sub, sub_eq_zero] at hdr
  have he : E G z = (u : ℂ) * eval z G := by
    rw [hr, ← euler_pow, E, E, hdr]
  have h := euler_reciprocal hG hz
  rw [he, map_mul, map_natCast, mul_left_comm (z ^ L), ← hG z hz] at h
  apply Nat.cast_injective (R := ℂ)
  apply mul_right_cancel₀ (show eval z G ≠ 0 by rw [hr]; exact pow_ne_zero _ (circle_ne_zero hz))
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, two_mul]
  exact h

theorem sub_ne_zero
    (hG : ∀ w : ℂ, ‖w‖ = 1 → eval w G = w ^ L * conj (eval w G)) (hu : 2 * u ≠ L) :
    G - X ^ u ≠ 0 := by
  intro he
  exact hu (contact hG (z := 1) (by simp) (by simp [he, IsRoot.def]) (by simp [he, IsRoot.def]))

/-- Noncentral perturbations have no repeated unit-circle zeros.
This requires neither a bound on the degree nor real coefficients. -/
theorem circle_simple
    (hG : ∀ w : ℂ, ‖w‖ = 1 → eval w G = w ^ L * conj (eval w G)) (hu : 2 * u ≠ L)
    (hz : ‖z‖ = 1) : rootMultiplicity z (G - X ^ u) ≤ 1 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨hr, hdr⟩ := (one_lt_rootMultiplicity_iff_isRoot (sub_ne_zero hG hu)).mp h
  exact hu (contact hG hz hr hdr)

theorem simple_of_reciprocal
    (hrec : ∀ {w : ℂ}, w ≠ 0 → eval w G = w ^ L * eval w⁻¹ G)
    (hreal : ∀ w : ℂ, eval (conj w) G = conj (eval w G))
    (hu : 2 * u ≠ L) (hz : ‖z‖ = 1) :
    rootMultiplicity z (G - X ^ u) ≤ 1 := by
  apply circle_simple (L := L) _ hu hz
  intro w hw
  rw [← hreal w, circle_conj hw]
  exact hrec (circle_ne_zero hw)

/-- Interface for any primitive root of positive order. -/
theorem simple_of_primitive
    (hrec : ∀ {w : ℂ}, w ≠ 0 → eval w G = w ^ L * eval w⁻¹ G)
    (hreal : ∀ w : ℂ, eval (conj w) G = conj (eval w G))
    (hu : 2 * u ≠ L) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (G - X ^ u) ≤ 1 :=
  simple_of_reciprocal hrec hreal hu (hz.norm'_eq_one hd.ne')

/-- In the Gaussian application u is the size of the first block. -/
theorem single_edge {m : ℕ}
    (hrec : ∀ {w : ℂ}, w ≠ 0 → eval w G = w ^ (u * m) * eval w⁻¹ G)
    (hreal : ∀ w : ℂ, eval (conj w) G = conj (eval w G))
    (hu : 0 < u) (hm : 3 ≤ m) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (G - X ^ u) ≤ 1 := by
  apply simple_of_primitive hrec hreal _ hd hz
  rw [Nat.mul_comm 2]
  exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left hm hu)

theorem circle_relation
    (hrec : ∀ {w : ℂ}, w ≠ 0 → eval w G = w ^ L * eval w⁻¹ G)
    (hreal : ∀ w : ℂ, eval (conj w) G = conj (eval w G))
    (w : ℂ) (hw : ‖w‖ = 1) : eval w G = w ^ L * conj (eval w G) := by
  rw [← hreal w, circle_conj hw]
  exact hrec (circle_ne_zero hw)

theorem single_ne_zero {m : ℕ}
    (hrec : ∀ {w : ℂ}, w ≠ 0 → eval w G = w ^ (u * m) * eval w⁻¹ G)
    (hreal : ∀ w : ℂ, eval (conj w) G = conj (eval w G))
    (hu : 0 < u) (hm : 3 ≤ m) : G - X ^ u ≠ 0 := by
  apply sub_ne_zero (circle_relation hrec hreal)
  rw [Nat.mul_comm 2]
  exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left hm hu)

/-- The exact pole criterion before evaluating the Gaussian at large orders.
All d with 2d ≤ u + m are poles regardless of the value of G. -/
theorem pole_iff {m : ℕ}
    (hrec : ∀ {w : ℂ}, w ≠ 0 → eval w G = w ^ (u * m) * eval w⁻¹ G)
    (hreal : ∀ w : ℂ, eval (conj w) G = conj (eval w G))
    (hu : 0 < u) (hm : 3 ≤ m) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (G - X ^ u) < rootMultiplicity z (Poles.Q ℂ (u+m)) ↔
      2*d ≤ u+m ∨ (d ≤ u+m ∧ eval z G ≠ z ^ u) := by
  have h₁ := single_edge hrec hreal hu hm hd hz
  have h₂ := rootMultiplicity_pos (x := z) (single_ne_zero hrec hreal hu hm)
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero] at h₂
  have h₃ := Nat.le_div_iff_mul_le (x := 2) (y := u+m) hd
  have h₄ := Nat.le_div_iff_mul_le (x := 1) (y := u+m) hd
  rw [Nat.one_mul] at h₄
  rw [Poles.Q_mult hd hz]
  by_cases he : eval z G = z ^ u
  · have hpos := h₂.mpr he
    simp only [he, ne_eq, not_true_eq_false, and_false, or_false]
    omega
  · have hzero : ¬ 0 < rootMultiplicity z (G - X ^ u) := fun h => he (h₂.mp h)
    simp only [he, ne_eq, not_false_eq_true, and_true]
    omega

theorem small_order {m : ℕ}
    (hrec : ∀ {w : ℂ}, w ≠ 0 → eval w G = w ^ (u * m) * eval w⁻¹ G)
    (hreal : ∀ w : ℂ, eval (conj w) G = conj (eval w G))
    (hu : 0 < u) (hm : 3 ≤ m) (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (hle : 2*d ≤ u+m) :
    rootMultiplicity z (G - X ^ u) < rootMultiplicity z (Poles.Q ℂ (u+m)) :=
  (pole_iff hrec hreal hu hm hd hz).mpr (.inl hle)

end

end PathPeriods.SingleRoot
