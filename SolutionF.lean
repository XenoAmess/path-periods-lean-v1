module

public import PathPeriods.IntroExamples
public import PathPeriods.ExceptionalCount
public import PathPeriods.ExceptionalGeometry
public import PathPeriods.Exceptional
public import PathPeriods.ExceptionalSeries
public import PathPeriods.ExceptionalPeriod
public import PathPeriods.One

@[expose] public section
noncomputable section

namespace PathPeriods
open Polynomial
open _root_.PathPeriods.Count Poles Quasi

theorem path_product (a : ℕ) :
    path a * (Q ℂ (a+3) : PowerSeries ℂ) * (Q ℂ 2 : PowerSeries ℂ) =
      ((factor ℂ (a+3) * factor ℂ (a+2) - X ^ (a+1) * Q ℂ 2 : ℂ[X]) : PowerSeries ℂ) := by
  have hc (k : ℕ) : chain k * (Q ℂ k : PowerSeries ℂ) = 1 := chain_mul_denom k
  have hs (k : ℕ) : Q ℂ (k+1) = Q ℂ k * factor ℂ (k+1) := Finset.prod_range_succ _ _
  rw [path_formula, sub_mul, sub_mul, Polynomial.coe_sub, Polynomial.coe_mul,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  congr 1
  · rw [hs (a+2), hs (a+1), Polynomial.coe_mul, Polynomial.coe_mul]
    calc
      _ = (chain (a+1) * (Q ℂ (a+1) : PowerSeries ℂ)) *
          (chain 2 * (Q ℂ 2 : PowerSeries ℂ)) *
          ((factor ℂ (a+3) : PowerSeries ℂ) * (factor ℂ (a+2) : PowerSeries ℂ)) := by ring
      _ = _ := by rw [hc, hc, one_mul, one_mul]
  · rw [mul_right_comm (chain (a+3)) _ (Q ℂ (a+3) : PowerSeries ℂ), hc, one_mul]

/-- Both lists in Count.labellings are read from right to left.
The minimum of the first must be at most the maximum of the second. -/
def fixedSum (a N : ℕ) : ℂ := (labellings a N).card

theorem path_period_iff {a t : ℕ} (ha : 1 ≤ a) (ht : 0 < t) :
    HasPeriod (fixedSum a) t ↔ One.T (a+3) ∣ t := by
  have he : fixedSum a = seq (path a) := by
    funext N
    simp only [fixedSum, seq, path, PowerSeries.coeff_mk]
  rw [he]
  exact one_from_chains (n := a+3) (by omega) ht (path_product a)

theorem path_minimal {a : ℕ} (ha : 1 ≤ a) :
    HasPeriod (fixedSum a) (One.T (a+3)) ∧
    ∀ t, HasPeriod (fixedSum a) t → One.T (a+3) ≤ t := by
  refine ⟨(path_period_iff ha (One.T_pos _)).mpr (dvd_refl _), ?_⟩
  intro t ht
  exact Nat.le_of_dvd ht.1 ((path_period_iff ha ht.1).mp ht)

/-- No hypothesis on a generating function. D is the lcm in One.D_dvd_weights. -/
theorem fixedSum_collapse {a : ℕ} (ha : 1 ≤ a) :
    (∃ t, HasPeriod (fixedSum a) t ∧ t < One.D (a+3)) ↔
      ∃ p k, One.Prime p ∧ 0 < k ∧ One.lost (a+3) (p^k) := by
  rw [← One.collapse_iff (by omega : 4 ≤ a+3)]
  obtain ⟨h,hl⟩ := path_minimal ha
  exact ⟨fun ⟨t,ht,hlt⟩ => lt_of_le_of_lt (hl t ht) hlt, fun hlt => ⟨_,h,hlt⟩⟩

theorem fixedSum_unbounded (B : ℕ) :
    ∃ a t, 1 ≤ a ∧ HasPeriod (fixedSum a) t ∧
      (∀ u, HasPeriod (fixedSum a) u → t ≤ u) ∧ B * t < One.D (a+3) := by
  obtain ⟨n,hn,hr⟩ := One.unbounded B
  obtain ⟨a,rfl⟩ : ∃ a, n = a+3 := ⟨n-3, by omega⟩
  exact ⟨a,_,by omega,(path_minimal (a:=a) (by omega)).1,
    (path_minimal (a:=a) (by omega)).2,hr⟩

theorem interval_lcm {a m : ℕ} (ha : 1 ≤ a) :
    One.D (a+3) ∣ m ↔ ∀ d, Intervals.hasSize a 1 1 d → d ∣ m := by
  rw [One.D_dvd_weights (by omega), Intervals.one_weights]
  rfl

theorem geometric_lcm {a m : ℕ} (ha : 1 ≤ a) :
    One.D (a+3) ∣ m ↔ ∀ x : PathGeometry.V a 1 1 → ℝ,
    Geometry.Vertex (PathGeometry.edge a 1 1) x → Geometry.Clears m x :=
  (interval_lcm ha).trans PathGeometry.clears_iff.symm

/-- Both the least quasiperiod and the geometric denominator for the prime family. -/
theorem prime_paths {p : ℕ} (hp : One.Prime p) (h : 5 ≤ p) :
    ∃ a t, 1 ≤ a ∧ a+3 = 2*p-1 ∧ HasPeriod (fixedSum a) t ∧
      (∀ u, HasPeriod (fixedSum a) u → t ≤ u) ∧
      ∀ m, p*t ∣ m ↔ ∀ x : PathGeometry.V a 1 1 → ℝ,
        Geometry.Vertex (PathGeometry.edge a 1 1) x → Geometry.Clears m x := by
  let a := 2*p-4
  have ha : 1 ≤ a := by unfold a; omega
  have hn : a+3 = 2*p-1 := by unfold a; omega
  refine ⟨a,_,ha,hn,(path_minimal ha).1,(path_minimal ha).2,?_⟩
  intro m
  rw [← geometric_lcm ha, hn, One.prime_family hp (by omega)]

namespace Full

open ExceptionalPeriod ExceptionalCount ExceptionalGeometry

def count (a k N : ℕ) : ℂ := (labels a k N).card

theorem period_iff (a k t : ℕ) : HasPeriod (count a k) t ↔ 0 < t ∧ T a k ∣ t := by
  have he : count a k = seq (ExceptionalCount.path a k) := by
    funext N
    exact (coeff_labels a k N).symm
  rw [he, ExceptionalSeries.period_iff (a := a) (k := k) (formula a k), T_dvd_iff_gt_one]

theorem least_period (a k : ℕ) :
    HasPeriod (count a k) (T a k) ∧ ∀ t, HasPeriod (count a k) t → T a k ≤ t := by
  refine ⟨(period_iff a k _).mpr ⟨T_pos _ _,dvd_refl _⟩,?_⟩
  intro t ht
  exact Nat.le_of_dvd ht.1 ((period_iff a k t).mp ht).2

theorem clears (a k t : ℕ) :
    (∀ x : V a k → ℝ, Geometry.Vertex (edge a k) x → Geometry.Clears t x) ↔ D a k ∣ t := by
  rw [ExceptionalGeometry.clears_iff,D_dvd_iff]
  constructor
  · intro h d hd hw
    by_cases he : d = 1
    · rw [he]
      exact one_dvd _
    exact h d (by omega) hw
  · exact fun h d hd => h d (by omega)

/-- All lengths, including both zero arms. The least period is taken from
the exact fixed-weight labellings, and the denominator from all slice vertices. -/
theorem exact_ratio (a k : ℕ) :
    ∃ t d : ℕ, HasPeriod (count a k) t ∧
      (∀ u, HasPeriod (count a k) u → t ≤ u) ∧
      (∀ z, (∀ x : V a k → ℝ, Geometry.Vertex (edge a k) x → Geometry.Clears z x) ↔ d ∣ z) ∧
      0 < d ∧ (d/t = 1 ∨ Nat.Prime (d/t)) ∧
      (∀ p, Nat.Prime p → (d/t = p ↔ ∃ i : ℕ, 0 < i ∧ p^i ∣ Exceptional.S a k ∧
       (a+2) % (p^i) ≠ 0 ∧
       Exceptional.S a k / (p^i) = 2 + (if (a+2) % (p^i) = 1 then 1 else 0) +
         (if (a+2) % (p^i) = p^i-1 then 1 else 0))) :=
  ⟨T a k, D a k, (least_period a k).1, (least_period a k).2, clears a k, D_pos a k,
    ratio_one_or_prime a k, fun _ hp => ratio_residues hp⟩

end Full

end PathPeriods

namespace PathPeriods.One

theorem verifyF_cancellation {n d : Nat} (hn : 4 ≤ n) (hd : 0 < d) :
    support n d ∧ ¬ pole n d ↔ lost n d :=
  cancellation hn hd

theorem verifyF_prime_ratio {n p k : Nat} (hn : 4 ≤ n) (hp : Prime p) (hk : 0 < k)
    (hl : lost n (p ^ k)) : D n = p * T n :=
  prime_ratio hn hp hk hl

theorem verifyF_collapse_iff {n : Nat} (hn : 4 ≤ n) :
    T n < D n ↔ ∃ p k, Prime p ∧ 0 < k ∧ lost n (p ^ k) :=
  collapse_iff hn

end PathPeriods.One

namespace PathPeriods.Exceptional

variable {a k d : Nat}

theorem verifyF_cancellation (a k : Nat) (hd : 1 < d) :
    d ∣ S a k ∧ W a k d = 1 ↔
    d ∣ S a k ∧ (a+2)%d ≠ 0 ∧
      S a k / d = 2 + (if (a+2)%d = 1 then 1 else 0) +
        (if (a+2)%d = d-1 then 1 else 0) :=
  cancellation a k hd

theorem verifyF_fixed_m {m : Nat} (hm : 2 ≤ m) (hd : 1 < d) (ha : 2*(m+1) ≤ a) :
    d ∣ a+2+m ∧ W a (m-2) d = 1 ↔ a+2+m = 2*d :=
  fixed_m hm hd ha

theorem verifyF_cancellation_cases (a k : Nat) (hd : 1 < d) :
    d ∣ S a k ∧ W a k d = 1 ↔
      (S a k = 2*d ∧ 1 < (a+2)%d ∧ (a+2)%d < d-1) ∨
      (S a k = 3*d ∧ 2 < d ∧ ((a+2)%d = 1 ∨ (a+2)%d = d-1)) ∨
      (S a k = 8 ∧ d = 2 ∧ (a+2)%d = 1) :=
  cancellation_cases a k hd

theorem verifyF_no_larger_multiple {e : Nat} (hd : 1 < d) (hc : d ∣ S a k ∧ W a k d = 1)
    (hde : d ∣ e) (hlt : d < e) : W a k e = 0 :=
  no_larger_multiple hd hc hde hlt

theorem verifyF_proper_divisor {e : Nat} (hd : 1 < d) (hc : d ∣ S a k ∧ W a k d = 1)
    (he : 1 < e) (hed : e ∣ d) (hlt : e < d) : 1 < W a k e :=
  proper_divisor hd hc he hed hlt

theorem verifyF_sharp {m : Nat} (hm : 2 ≤ m) :
    (m+1) ∣ S (2*m+1) (m-2) ∧ W (2*m+1) (m-2) (m+1) = 1 ∧
      S (2*m+1) (m-2) ≠ 2*(m+1) :=
  sharp hm

end PathPeriods.Exceptional

namespace PathPeriods.ExceptionalCount

open Polynomial Exceptional
open scoped Classical

theorem verifyF_formula (a k : ℕ) :
    path a k *
      ((Poles.Q ℂ a * Poles.Q ℂ k * Poles.factor ℂ 1 *
        Poles.factor ℂ (a+2) * Poles.factor ℂ (k+2) *
        Poles.factor ℂ (S a k-1) : ℂ[X]) : PowerSeries ℂ) =
      (Poles.factor ℂ (S a k) : PowerSeries ℂ) :=
  formula a k

theorem verifyF_mem_labels {a k N : ℕ} {l : List ℕ} :
    l ∈ labels a k N ↔ Fibres.Fits (word a k) l ∧ l.sum = N :=
  mem_labels

theorem verifyF_coeff_labels (a k N : ℕ) :
    PowerSeries.coeff N (path a k) = (labels a k N).card :=
  coeff_labels a k N

end PathPeriods.ExceptionalCount

namespace PathPeriods.ExceptionalPeriod

open PathPeriods.Exceptional
variable {a k d e p q i j t : ℕ}

theorem verifyF_power_unique (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hi : Lost a k (p^i)) (hj : Lost a k (q^j)) : p = q ∧ i = j :=
  power_unique hp hq hi hj

theorem verifyF_ratio_long_arm (hp : Nat.Prime p) (ha : 2*(k+2+1) ≤ a) :
    D a k / T a k = p ↔ ∃ i, 0 < i ∧ S a k = 2 * p^i :=
  ratio_long_arm hp ha

theorem verifyF_unbounded (k B N : ℕ) :
    ∃ a, N ≤ a ∧ 2*(k+2+1) ≤ a ∧ B < D a k / T a k :=
  unbounded k B N

theorem verifyF_sharp_ratio {m : ℕ} (hm : 2 ≤ m) (hp : Nat.Prime (m+1)) :
    D (2*m+1) (m-2) / T (2*m+1) (m-2) = m+1 :=
  sharp_ratio hm hp

end PathPeriods.ExceptionalPeriod

namespace PathPeriods.ExceptionalSeries

open Polynomial Poles Quasi Exceptional
variable {a k d t r : ℕ} {ζ : ℂ} {F : PowerSeries ℂ}

theorem verifyF_missing_iff (a k : ℕ) (hd : 1 < d) (hζ : IsPrimitiveRoot ζ d) :
    0 < rootMultiplicity ζ (denom a k) ∧
      rootMultiplicity ζ (denom a k) ≤ rootMultiplicity ζ (factor ℂ (S a k)) ↔
      (S a k = 2*d ∧ 1 < (a+2)%d ∧ (a+2)%d < d-1) ∨
      (S a k = 3*d ∧ 2 < d ∧ ((a+2)%d = 1 ∨ (a+2)%d = d-1)) ∨
      (S a k = 8 ∧ d = 2 ∧ (a+2)%d = 1) :=
  missing_iff a k hd hζ

end PathPeriods.ExceptionalSeries

namespace PathPeriods.IntroExamples

open Polynomial hiding factor
open Poles Exceptional ExceptionalPeriod BlockFull

theorem verifyF_series_eq (a : ℕ) :
    ThreeSeries.F a 1 1 = ExceptionalCount.path a 0 :=
  series_eq a

theorem verifyF_numerator (a : ℕ) : ThreeNumerator.H a 1 1 = factor ℂ (S a 0) :=
  numerator a

theorem verifyF_missing_iff {a d : ℕ} {z : ℂ} (ha : 6 ≤ a) (hd : 0 < d)
    (hz : IsPrimitiveRoot z d) :
    (∃ k, Intervals.hasSize a 1 1 k ∧ d ∣ k) ∧ P a 1 1 z = 0 ↔ a+4 = 2*d :=
  missing_iff ha hd hz

theorem verifyF_six :
    D 6 0 = 360 ∧ T 6 0 = 72 ∧
    ∀ (d : ℕ) (z : ℂ), 0 < d → IsPrimitiveRoot z d →
      ((∃ k, Intervals.hasSize 6 1 1 k ∧ d ∣ k) ∧ P 6 1 1 z = 0 ↔ d = 5) :=
  six

theorem verifyF_eight :
    D 8 0 = 9240 ∧ T 8 0 = 9240 ∧
    (∀ (d : ℕ) (z : ℂ), 0 < d → IsPrimitiveRoot z d →
      ((∃ k, Intervals.hasSize 8 1 1 k ∧ d ∣ k) ∧ P 8 1 1 z = 0 ↔ d = 6)) ∧
    ∀ (d : ℕ) (z : ℂ), d = 2 ∨ d = 3 → IsPrimitiveRoot z d → 0 < P 8 1 1 z :=
  eight

end PathPeriods.IntroExamples

namespace PathPeriods.ExceptionalGeometry

open Geometry Exceptional
variable {a k l r d m : ℕ}

theorem verifyF_supported (hd : 0 < d) :
    0 < W a k d ↔ ∃ I : Finset (V a k), I.Nonempty ∧ Ideal (edge a k) I ∧
      Connected (edge a k) I ∧ d ∣ I.card :=
  supported hd

theorem verifyF_clears_iff :
    (∀ x : V a k → ℝ, Vertex (edge a k) x → Clears m x) ↔
    ∀ d, 1 < d → 0 < W a k d → d ∣ m :=
  clears_iff

end PathPeriods.ExceptionalGeometry

namespace PathPeriods
open _root_.PathPeriods.Count Poles Quasi

theorem verifyF_path_period_iff {a t : ℕ} (ha : 1 ≤ a) (ht : 0 < t) :
    HasPeriod (fixedSum a) t ↔ One.T (a+3) ∣ t :=
  path_period_iff ha ht

theorem verifyF_path_minimal {a : ℕ} (ha : 1 ≤ a) :
    HasPeriod (fixedSum a) (One.T (a+3)) ∧
    ∀ t, HasPeriod (fixedSum a) t → One.T (a+3) ≤ t :=
  path_minimal ha

theorem verifyF_fixedSum_collapse {a : ℕ} (ha : 1 ≤ a) :
    (∃ t, HasPeriod (fixedSum a) t ∧ t < One.D (a+3)) ↔
      ∃ p k, One.Prime p ∧ 0 < k ∧ One.lost (a+3) (p^k) :=
  fixedSum_collapse ha

theorem verifyF_fixedSum_unbounded (B : ℕ) :
    ∃ a t, 1 ≤ a ∧ HasPeriod (fixedSum a) t ∧
      (∀ u, HasPeriod (fixedSum a) u → t ≤ u) ∧ B * t < One.D (a+3) :=
  fixedSum_unbounded B

theorem verifyF_geometric_lcm {a m : ℕ} (ha : 1 ≤ a) :
    One.D (a+3) ∣ m ↔ ∀ x : PathGeometry.V a 1 1 → ℝ,
    Geometry.Vertex (PathGeometry.edge a 1 1) x → Geometry.Clears m x :=
  geometric_lcm ha

theorem verifyF_prime_paths {p : ℕ} (hp : One.Prime p) (h : 5 ≤ p) :
    ∃ a t, 1 ≤ a ∧ a+3 = 2*p-1 ∧ HasPeriod (fixedSum a) t ∧
      (∀ u, HasPeriod (fixedSum a) u → t ≤ u) ∧
      ∀ m, p*t ∣ m ↔ ∀ x : PathGeometry.V a 1 1 → ℝ,
        Geometry.Vertex (PathGeometry.edge a 1 1) x → Geometry.Clears m x :=
  prime_paths hp h

end PathPeriods

namespace PathPeriods.Full
open ExceptionalPeriod ExceptionalCount ExceptionalGeometry Quasi

theorem verifyF_period_iff (a k t : ℕ) : HasPeriod (count a k) t ↔ 0 < t ∧ T a k ∣ t :=
  period_iff a k t

theorem verifyF_least_period (a k : ℕ) :
    HasPeriod (count a k) (T a k) ∧ ∀ t, HasPeriod (count a k) t → T a k ≤ t :=
  least_period a k

theorem verifyF_clears (a k t : ℕ) :
    (∀ x : V a k → ℝ, Geometry.Vertex (edge a k) x → Geometry.Clears t x) ↔ D a k ∣ t :=
  clears a k t

theorem verifyF_exact_ratio (a k : ℕ) :
    ∃ t d : ℕ, HasPeriod (count a k) t ∧
      (∀ u, HasPeriod (count a k) u → t ≤ u) ∧
      (∀ z, (∀ x : V a k → ℝ, Geometry.Vertex (edge a k) x → Geometry.Clears z x) ↔ d ∣ z) ∧
      0 < d ∧ (d/t = 1 ∨ Nat.Prime (d/t)) ∧
      (∀ p, Nat.Prime p → (d/t = p ↔ ∃ i : ℕ, 0 < i ∧ p^i ∣ Exceptional.S a k ∧
       (a+2) % (p^i) ≠ 0 ∧
       Exceptional.S a k / (p^i) = 2 + (if (a+2) % (p^i) = 1 then 1 else 0) +
         (if (a+2) % (p^i) = p^i-1 then 1 else 0))) :=
  exact_ratio a k

end PathPeriods.Full
