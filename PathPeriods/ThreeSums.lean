module

public import PathPeriods.Reverse
public import PathPeriods.SingleGaussian
public import PathPeriods.IntegerTest

@[expose] public section

namespace PathPeriods.ThreeSums

open Polynomial hiding factor
open Poles SingleGaussian Fibres

noncomputable section

variable {R : Type*} [CommRing R] (f : ℂ[X] →+* R) {N : ℕ}

/-- Partition the finite list box by its first coordinate. -/
theorem box_sum (N a : ℕ) (g : List ℕ → R) :
    (∑ l ∈ Count.box N (a+1), g l) =
      ∑ t ∈ Finset.range (N+1), ∑ l ∈ Count.box N a, g (t :: l) := by
  rw [Count.box, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun t _ => Finset.sum_image
      (fun _ _ _ _ h => (List.cons.inj h).2)
  · intro i _ j _ h
    refine Finset.disjoint_left.mpr fun l hl hl' => ?_
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hl'
    exact h (List.cons.inj he.symm).1

theorem nilpow (hn : f X ^ (N+1) = 0) {r : ℕ} (hr : 0 < r) :
    (f X ^ r) ^ (N+1) = 0 := by
  rw [pow_right_comm, hn, zero_pow hr.ne']

theorem geometric (hn : f X ^ (N+1) = 0) {r : ℕ} (hr : 0 < r) :
    (∑ t ∈ Finset.range (N+1), f X ^ (r*t)) * f (factor ℂ r) = 1 := by
  simp only [Poles.factor, map_sub, map_one, map_pow, pow_mul]
  rw [geom_sum_mul_neg, nilpow f hn hr, sub_zero]

theorem Q_unit (hn : f X ^ (N+1) = 0) (r : ℕ) : IsUnit (f (Q ℂ r)) := by
  induction r with
  | zero => simp [Q]
  | succ r ih =>
    rw [Q_step, map_mul]
    refine ih.mul ?_
    rw [Poles.factor, map_sub, map_one, map_pow]
    exact IsNilpotent.isUnit_one_sub ⟨_,nilpow f hn (Nat.succ_pos _)⟩

def left (N i a : ℕ) : R := ∑ ds ∈ Count.box N a, f X ^ inc (i+1) ds

theorem left_step (N i a : ℕ) :
    left f N i (a+1) = (∑ t ∈ Finset.range (N+1), f X ^ ((i+1)*t)) *
      left f N (i+1) a := by
  rw [left, box_sum, left, Finset.sum_mul_sum]
  simp only [inc, pow_add]

theorem left_clear (hn : f X ^ (N+1) = 0) (i a : ℕ) :
    left f N i a * f (Q ℂ (i+a)) = f (Q ℂ i) := by
  induction a generalizing i with
  | zero => simp [left, Count.box, inc]
  | succ a ih =>
    rw [left_step, show i + (a+1) = i+1+a by omega, mul_assoc, ih, Q_step i, map_mul,
      mul_left_comm, geometric f hn (Nat.succ_pos i), mul_one]

def middle (N k b : ℕ) : R :=
  ∑ es ∈ Count.box N b, f X ^ (dec es + k * es.sum)

theorem middle_step (N k b : ℕ) :
    middle f N k (b+1) = (∑ t ∈ Finset.range (N+1), f X ^ ((b+k+1)*t)) *
      middle f N k b := by
  rw [middle, box_sum, middle, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l hl => ?_
  rw [← pow_add, dec, List.sum_cons, (Count.mem_box.mp hl).1]
  congr 1
  ring

theorem middle_clear (hn : f X ^ (N+1) = 0) (k b : ℕ) :
    middle f N k b * f (Q ℂ (b+k)) = f (Q ℂ k) := by
  induction b with
  | zero => simp [middle, Count.box, dec]
  | succ b ih =>
    rw [middle_step, Nat.succ_add, Q_step, map_mul, ← mul_assoc, mul_assoc _ (middle _ _ _ _),
      ih, mul_right_comm, geometric f hn (Nat.succ_pos _), one_mul]

/-- One Gaussian expansion term, before summation in the free coordinates. -/
def summand (a b c k t : ℕ) (ds es : List ℕ) : ℂ[X] :=
  X ^ (inc 1 ds + (a+b+1)*t + dec es) *
    ((-1:ℂ[X])^k * X^(k*(k+1)/2 + k*(t+es.sum)) * G k (c-k))

theorem split_summand (a b c k t : ℕ) (ds es : List ℕ) :
    f (summand a b c k t ds es) =
      f X ^ ((a+b+1+k)*t) *
      (f X ^ inc 1 ds * (f X ^ (dec es + k*es.sum) *
      f ((-1:ℂ[X])^k * X^(k*(k+1)/2) * G k (c-k)))) := by
  simp only [summand, map_mul, map_pow, mul_add, add_mul, pow_add]
  ac_rfl

theorem split_sum (N a b c k : ℕ) :
    (∑ t ∈ Finset.range (N+1), ∑ ds ∈ Count.box N a, ∑ es ∈ Count.box N b,
        f (summand a b c k t ds es)) =
      (∑ t ∈ Finset.range (N+1), f X ^ ((a+b+1+k)*t)) *
      (left f N 0 a * (middle f N k b *
        f ((-1:ℂ[X])^k * X^(k*(k+1)/2) * G k (c-k)))) := by
  conv_rhs =>
    rw [Finset.sum_mul]
    arg 2
    ext t
    arg 2
    rw [left, Finset.sum_mul]
    arg 2
    ext ds
    arg 2
    rw [middle, Finset.sum_mul]
  simp only [split_summand, Finset.mul_sum, Nat.zero_add]

/-- Passing from a finite box to formal series uses only the coefficient
under consideration. No convergence of a series of formal series is required. -/
theorem coeff_bridge (F : PowerSeries ℂ) (P H : ℂ[X]) (A : ℕ → ℂ[X])
    (hc : ∀ N i, i ≤ N → (A N).coeff i = PowerSeries.coeff i F)
    (hdiv : ∀ N, X ^ (N+1) ∣ A N * P - H) :
    F * (P : PowerSeries ℂ) = (H : PowerSeries ℂ) := by
  apply PowerSeries.ext
  intro n
  have hh := Polynomial.X_pow_dvd_iff.mp (hdiv n) n (Nat.lt_succ_self n)
  rw [Polynomial.coeff_sub, sub_eq_zero] at hh
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, ← hh, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.coeff_coe, hc n i.1 (Nat.le.intro (Finset.mem_antidiagonal.mp hi))]

end
end PathPeriods.ThreeSums
