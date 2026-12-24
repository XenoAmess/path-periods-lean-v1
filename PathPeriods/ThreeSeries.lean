module

public import PathPeriods.ThreeBox
public import PathPeriods.ThreeExpansion
public import PathPeriods.ThreeNumerator
public import PathPeriods.ThreeSums

@[expose] public section

namespace PathPeriods.ThreeSeries

open Polynomial hiding factor
open Poles SingleGaussian Fibres ThreeSums ThreeNumerator

noncomputable section

/-- Clear Q_c in the finite box, then interchange the four finite sums. -/
theorem expand_box (a b c N : ℕ) :
    Q ℂ c * ThreeBox.finite a b c N =
      ∑ k ∈ Finset.range (c+1), ∑ t ∈ Finset.range (N+1),
        ∑ ds ∈ Count.box N a, ∑ es ∈ Count.box N b, summand a b c k t ds es := by
  unfold ThreeBox.finite
  rw [Finset.mul_sum, Finset.sum_comm (s := Finset.range (c+1))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm (s := Finset.range (c+1))]
  refine Finset.sum_congr rfl fun ds _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm (s := Finset.range (c+1))]
  refine Finset.sum_congr rfl fun es _ => ?_
  rw [mul_left_comm, ThreeExpansion.expansion, Finset.mul_sum]
  rfl

variable {R : Type*} [CommRing R] (f : ℂ[X] →+* R) {N : ℕ}

/-- The middle increments have weights b+k,...,1+k. The factor Q_(b+k)
is a unit in the truncated ring, so no field division is needed. -/
theorem middle_adjust (hn : f X ^ (N+1) = 0) (b c k : ℕ) (hk : k ≤ c) :
    middle f N k b * f (G k (c-k)) * f (Q ℂ (b+c)) =
      f (Q ℂ c) * f (G (c-k) (b+k)) := by
  apply (Q_unit f hn (b+k)).mul_right_cancel
  calc
    _ = f (G k (c-k)) * f (Q ℂ (b+c)) * (middle f N k b * f (Q ℂ (b+k))) := by ac_rfl
    _ = _ := by
      rw [middle_clear f hn, ← map_mul, ← map_mul, ThreeExpansion.adjust b c k hk,
        map_mul, map_mul]

theorem clear_summand (hn : f X ^ (N+1) = 0) (a b c k : ℕ) (hk : k ≤ c) :
    (∑ t ∈ Finset.range (N+1), ∑ ds ∈ Count.box N a, ∑ es ∈ Count.box N b,
        f (summand a b c k t ds es)) *
        f (den ℂ a (b+c) (a+(b+c)+1) c) =
      f (Q ℂ c) * f ((-1:ℂ[X])^k * X^(k*(k+1)/2) * G (c-k) (b+k) * rest a b c k) := by
  have hl : left f N 0 a * f (Q ℂ a) = 1 := by
    simpa [show Q ℂ 0 = 1 by simp [Q]] using left_clear f hn 0 a
  rw [split_sum, den, split_tail a b c k hk]
  simp only [map_mul]
  calc
    _ = ((∑ t ∈ Finset.range (N+1), f X ^ ((a+b+1+k)*t)) * f (factor ℂ (a+b+1+k))) *
        (left f N 0 a * f (Q ℂ a)) *
        (middle f N k b * f (G k (c-k)) * f (Q ℂ (b+c))) *
        (f ((-1:ℂ[X])^k) * f (X^(k*(k+1)/2)) * f (rest a b c k)) := by ac_rfl
    _ = _ := by
      rw [geometric f hn (by omega : 0 < a+b+1+k), hl, one_mul, one_mul,
        middle_adjust f hn b c k hk]
      ac_rfl

theorem clear_box (hn : f X ^ (N+1) = 0) (a b c : ℕ) :
    f (ThreeBox.finite a b c N * den ℂ a (b+c) (a+(b+c)+1) c) = f (H a b c) := by
  apply (Q_unit f hn c).mul_left_cancel
  rw [← map_mul, ← mul_assoc, expand_box, H, map_mul]
  simp only [map_sum]
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk =>
    clear_summand f hn a b c k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem truncate (a b c N : ℕ) :
    X ^ (N+1) ∣ ThreeBox.finite a b c N * den ℂ a (b+c) (a+(b+c)+1) c - H a b c := by
  let I : Ideal ℂ[X] := Ideal.span {X ^ (N+1)}
  have hn : Ideal.Quotient.mk I X ^ (N+1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr (dvd_refl _)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  exact clear_box (Ideal.Quotient.mk I) hn a b c

def F (a b c : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (Reverse.counts (word a b c))

theorem coeff (a b c n : ℕ) :
    PowerSeries.coeff n (F a b c) = Reverse.counts (word a b c) n := by
  rw [F, PowerSeries.coeff_mk]

theorem series (a b c : ℕ) :
    F a b c * (den ℂ a (b+c) (a+(b+c)+1) c : PowerSeries ℂ) =
      (H a b c : PowerSeries ℂ) := by
  apply coeff_bridge _ _ _ (ThreeBox.finite a b c) _ (truncate a b c)
  intro N i hi
  rw [coeff, ThreeBox.coeff_finite a b c N i hi]

theorem fits_zero (ss : List Bool) :
    Fits ss (List.replicate (ss.length+1) 0) := by
  induction ss with
  | nil => trivial
  | cons x ss ih =>
    rw [List.length_cons, List.replicate_succ]
    rw [List.replicate_succ] at ih ⊢
    exact ⟨by cases x <;> simp, ih⟩

theorem nonzero (a b c : ℕ) : H a b c ≠ 0 := by
  have hp : (Reverse.labels (word a b c) 0).Nonempty := by
    refine ⟨_, Reverse.mem_labels.mpr ⟨fits_zero _, ?_⟩⟩
    simp
  have hF : F a b c ≠ 0 := by
    intro he
    have h := coeff a b c 0
    rw [he, map_zero, Reverse.counts, eq_comm, Nat.cast_eq_zero] at h
    exact (Finset.card_pos.mpr hp).ne' h
  have hden : (den ℂ a (b+c) (a+(b+c)+1) c : PowerSeries ℂ) ≠ 0 :=
    fun h => den_ne_zero a (b+c) (show c < a+(b+c)+1 by omega)
      (Polynomial.coe_eq_zero_iff.mp h)
  intro h
  have he := series a b c
  rw [h, Polynomial.coe_zero] at he
  exact mul_ne_zero hF hden he

end
end PathPeriods.ThreeSeries
