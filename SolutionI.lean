module

public import PathPeriods.Census
public import PathPeriods.GaussianCensus
public import PathPeriods.CyclotomicDivision
public import PathPeriods.CentreOrder

@[expose] public section
noncomputable section

namespace PathPeriods.CentreOrder

open Polynomial SingleGaussian
variable {M r K d A m h : ℕ} {z : ℂ}

theorem verifyI_at_root (hm : 0 < M) (hr : 0 < r) (hd : 2 ≤ d) (hl : r < d)
    (hk : 2*K = M*r) (hz : IsPrimitiveRoot z d)
    (he : (G M r).eval z = z^K) (hen : d ∣ M ∨ d ∣ M+r+1) :
    rootMultiplicity z (G M r - X^K) = if r+1 = d then 2 else 1 :=
  at_root hm hr hd hl hk hz he hen

theorem verifyI_gaussian (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (K : ℕ) :
    rootMultiplicity z (G M r - X^K) ≤ 2 ∧
    (rootMultiplicity z (G M r - X^K) = 2 ↔
      2*K = M*r ∧ d = r+1 ∧ d ∣ M ∧ d ∣ K) :=
  gaussian hr hm hd hz K

end PathPeriods.CentreOrder

namespace PathPeriods.CyclotomicDivision

open Polynomial
variable {d : ℕ} {z : ℂ}

theorem verifyI_iff_mult (hd : 0 < d) (hz : IsPrimitiveRoot z d) (p : ℚ[X])
    (hp : p.map (algebraMap ℚ ℂ) ≠ 0) (n : ℕ) :
    stops d p n ↔ rootMultiplicity z (p.map (algebraMap ℚ ℂ)) = n :=
  iff_mult hd hz p hp n

end PathPeriods.CyclotomicDivision

namespace PathPeriods.GaussianCensus

open SingleGaussian Polynomial
variable {M r d K : ℕ} {z : ℂ}

theorem verifyI_zero_test (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) (hz : IsPrimitiveRoot z d) (K : ℕ) :
    IsRoot (G M r - X^K) z ↔ r < d ∧ ((M+r)%d = r ∧ K%d = 0 ∨
      (M+r)%d = d-1 ∧ (r*(r+1)+2*K)%(2*d) = (r*d)%(2*d)) :=
  zero_test hr hm hd hz K

theorem verifyI_exact_order (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) (hz : IsPrimitiveRoot z d) (K : ℕ) :
    rootMultiplicity z (G M r - X^K) = order M r K d :=
  exact_order hr hm hd hz K

theorem verifyI_division (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) (K : ℕ)
    (p : ℚ[X]) (hp : p.map (algebraMap ℚ ℂ) = G M r - X^K) (n : ℕ) :
    CyclotomicDivision.stops d p n ↔ order M r K d = n :=
  division hr hm hd K p hp n

end PathPeriods.GaussianCensus

namespace PathPeriods.Census

open Polynomial SingleGaussian GaussianCensus WordField Word

theorem verifyI_roots :
    count atRoot (fun _ => true) = 71877 ∧ count atRoot (fun t => t == 1) = 784 ∧
      count atRoot (fun t => t == 2) = 14 :=
  roots

theorem verifyI_division_counts (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ M r K d, 1 ≤ M → M ≤ 12 → 1 ≤ r → r ≤ M → K ≤ M*r+3 →
      1 ≤ d → d ≤ M+r+3 → ∃ p : ℚ[X], p.map (algebraMap ℚ ℂ) = G M r - X^K ∧
        CyclotomicDivision.stops d p (f M r K d)) :
    count f (fun _ => true) = 71877 ∧ count f (fun t => t == 1) = 784 ∧
      count f (fun t => t == 2) = 14 :=
  division_counts f h

theorem verifyI_termination (M r K d : ℕ) (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) :
    ∃ p : ℚ[X], p.map (algebraMap ℚ ℂ) = G M r - X^K ∧
      CyclotomicDivision.stops d p (order M r K d) :=
  termination M r K d hr hm hd

theorem verifyI_marked :
    ∃ s l : List W, s.Nodup ∧ l.Nodup ∧ s.length = 10922 ∧ l.length = 152 ∧
      (∀ w : W, w ∈ s ↔ ∃ b v, v.length < 7 ∧ w = (false,b)::v) ∧
      (∀ w : W, w ∈ l ↔ w ∈ s ∧ ∃ t : ℤ, (H w).eval (q^t) = 0) ∧
      ∀ w ∈ s, ∀ t : ℤ, (H w).eval (q^t) = 0 →
        t = -1 ∧ rootMultiplicity (q^t) (H w) = 1 :=
  marked

end PathPeriods.Census
