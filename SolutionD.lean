module

public import PathPeriods.SingleProfile
public import PathPeriods.SingleCount
public import PathPeriods.SingleFull
public import PathPeriods.Single

@[expose] public section
noncomputable section

namespace PathPeriods.Single

variable {a m r d p j : ℕ}

theorem verifyD_candidate_large (hm : 3 ≤ m) (hd : m + 1 < d) :
    Candidate a m d ↔ a + m + 2 = 2 * d ∧ (m + 1) * (m - 2) ≡ m * d [MOD 2 * d] :=
  candidate_large hm hd

theorem verifyD_sharp_iff (hm : 3 ≤ m) (hp : p.Prime) :
    Candidate (5 * m + 4) m (p ^ j) ↔
      p = 3 ∧ ∃ k, 2 ≤ k ∧ m = 3 ^ k - 1 ∧ j = k + 1 :=
  sharp_iff hm hp

theorem verifyD_odd_family (hm : 5 ≤ m) (ho : Odd m) :
    0 < 2 * m ^ 2 - 3 * m - 6 ∧ m + 1 < (m + 1) * (m - 2) ∧
      Candidate (2 * m ^ 2 - 3 * m - 6) m ((m + 1) * (m - 2)) :=
  odd_family hm ho

theorem verifyD_odd_family_not_power (hm : 5 ≤ m) (ho : Odd m) (hp : p.Prime) :
    ¬ Candidate (2 * m ^ 2 - 3 * m - 6) m (p ^ j) :=
  odd_family_not_power hm ho hp

theorem verifyD_prime_ratio (hm : 3 ≤ m) (hp : p.Prime) (hj : 0 < j)
    (h : Candidate a m (p^j)) : D a m = p * T a m :=
  prime_ratio hm hp hj h

theorem verifyD_linear_lcm (hm : 3 ≤ m) (ha : 5 * m + 5 ≤ a) : D a m = T a m :=
  linear_lcm hm ha

theorem verifyD_sharp_lcm (k : ℕ) (hk : 2 ≤ k) :
    D (5 * (3 ^ k - 1) + 4) (3 ^ k - 1) = 3 * T (5 * (3 ^ k - 1) + 4) (3 ^ k - 1) :=
  sharp_lcm k hk

theorem verifyD_odd_lcm (hm : 5 ≤ m) (ho : Odd m) :
    D (2 * m ^ 2 - 3 * m - 6) m = T (2 * m ^ 2 - 3 * m - 6) m :=
  odd_lcm hm ho

theorem verifyD_quadratic (hm : 3 ≤ m) (h : Candidate a m d) :
    a ≤ 2 * m ^ 2 - 3 * m - 6 :=
  quadratic hm h

end PathPeriods.Single

namespace PathPeriods.SingleCount

open Polynomial
open Count (Blocks violates)
open ExceptionalCount (arm Family)
open scoped Classical

theorem verifyD_formula (a m : ℕ) (hm : 0 < m) :
    path a m * ((Poles.Q ℂ (a+1) * Poles.Q ℂ m * Poles.Q ℂ (a+m+1) : ℂ[X]) : PowerSeries ℂ) =
      ((Poles.Q ℂ (a+m+1) - X^(a+1) * Poles.Q ℂ (a+1) * Poles.Q ℂ m : ℂ[X]) :
        PowerSeries ℂ) :=
  formula a m hm

theorem verifyD_mem_labels {a m N : ℕ} {l : List ℕ} (hm : 0 < m) :
    l ∈ labels a m N ↔ Fibres.Fits (Fibres.word a 1 (m-1)) l ∧ l.sum = N :=
  mem_labels hm

end PathPeriods.SingleCount

namespace PathPeriods.SingleFull

open Polynomial Poles Quasi SingleGaussian
variable {a m d t : ℕ}

theorem verifyD_large (hm : 3 ≤ m) (d : ℕ) (hi : a+m+1 < 2*d)
    (hl : d ≤ a+m+1) :
    (∃ z : ℂ, IsPrimitiveRoot z d ∧ (G (a+1) m).eval z ≠ z^(a+1)) ↔
      Intervals.hasSize a 1 (m-1) d ∧ ¬ Single.Candidate a m d :=
  large hm d hi hl

theorem verifyD_series (a : ℕ) (hm : 0 < m) :
    SingleCount.path a m * (Q ℂ (a+m+1) : PowerSeries ℂ) =
      ((G (a+1) m - X^(a+1) : ℂ[X]) : PowerSeries ℂ) :=
  series a hm

theorem verifyD_period_iff (hm : 3 ≤ m) :
    HasPeriod (count a m) t ↔ 0 < t ∧ Single.T a m ∣ t :=
  period_iff hm

theorem verifyD_least_period (hm : 3 ≤ m) :
    HasPeriod (count a m) (Single.T a m) ∧
    ∀ t, HasPeriod (count a m) t → Single.T a m ≤ t :=
  least_period hm

theorem verifyD_clears (hm : 3 ≤ m) :
    (∀ x : PathGeometry.V a 1 (m-1) → ℝ,
      Geometry.Vertex (PathGeometry.edge a 1 (m-1)) x → Geometry.Clears t x) ↔
    Single.D a m ∣ t :=
  clears hm

theorem verifyD_missing_iff (hm : 3 ≤ m) (hd : 0 < d) (hle : d ≤ a+m+1) :
    (Intervals.hasSize a 1 (m-1) d ∧
     ¬ ∃ z : ℂ, IsPrimitiveRoot z d ∧
       rootMultiplicity z (G (a+1) m - X^(a+1)) < rootMultiplicity z (Q ℂ (a+m+1))) ↔
      Single.Candidate a m d :=
  missing_iff hm hd hle

end PathPeriods.SingleFull

namespace PathPeriods.SingleProfile

open Polynomial
open Poles SingleGaussian
open scoped Classical
variable {a A d m : ℕ} {z : ℂ}

theorem verifyD_root_iff (hA : 0 < A) (hm : 0 < m) (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d) :
    (G A m).eval z = z^A ↔ Drop A m d :=
  root_iff hA hm hd hz

theorem verifyD_at_order_one (A m : ℕ) : mult A m 1 = A+m :=
  at_order_one A m

theorem verifyD_poles (hm : 3 ≤ m) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (Q ℂ (a+m+1)) -
      rootMultiplicity z (G (a+1) m - X^(a+1)) = mult (a+1) m d :=
  poles hm hd hz

theorem verifyD_series_poles (a : ℕ) (hm : 3 ≤ m) :
    SingleCount.path a m * (Q ℂ (a+m+1) : PowerSeries ℂ) =
      ((G (a+1) m - X^(a+1) : ℂ[X]) : PowerSeries ℂ) ∧
    ∀ (d : ℕ), 0 < d → ∀ z : ℂ, IsPrimitiveRoot z d →
      rootMultiplicity z (Q ℂ (a+m+1)) -
        rootMultiplicity z (G (a+1) m - X^(a+1)) = mult (a+1) m d :=
  series_poles a hm

end PathPeriods.SingleProfile
