module

public import PathPeriods.MarkedCount
public import PathPeriods.MarkedFull
public import PathPeriods.MarkedPeriod
public import PathPeriods.CentreFull
public import PathPeriods.CentreMissing
public import PathPeriods.CentreRatio
public import PathPeriods.MarkedRoot
public import PathPeriods.MarkedBudget
public import PathPeriods.MarkedBridge
public import PathPeriods.WordObstruction

@[expose] public section
noncomputable section

namespace PathPeriods.MarkedRoot

open Polynomial SingleGaussian
variable {A m h d r ℓ W u k : ℕ} {z : ℂ}
open scoped Classical

theorem verifyE_root_iff (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d) :
    IsRoot (H A m h) z ↔ Test A m h d :=
  root_iff hd hz

theorem verifyE_large_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hl : d ≤ A+m) (hu : A+m < 2*d)
    (hz : IsPrimitiveRoot z d) :
    IsRoot (H A m h) z ↔ Endpoint A m h d :=
  large_iff ha hm hl hu hz

theorem verifyE_supported_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hl : d ≤ A+m) (hu : A+m < 2*d)
    (hz : IsPrimitiveRoot z d) :
    Intervals.hasSize (A-1) 1 (m-1) d ∧ IsRoot (H A m h) z ↔
      (A < m ∧ d = m ∧ d ∣ h*A) ∨
      (d ≠ A ∧ A+m = 2*d-1 ∧ Phase (m%d) d (h*A)) :=
  supported_iff ha hm hl hu hz

theorem verifyE_multiplicity (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (H A m h) = zeros A m h d :=
  multiplicity ha hm hh hd hz

theorem verifyE_poles (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (Poles.Q ℂ (A+m)) - rootMultiplicity z (H A m h) =
      (A+m)/d - zeros A m h d :=
  poles ha hm hh hd hz

end PathPeriods.MarkedRoot

namespace PathPeriods.MarkedCount

open Polynomial hiding factor
open ExceptionalCount (Family)
open Poles
open Count (box mem_box)
open scoped Classical

theorem verifyE_h_range {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    ∃ b v, v.length+1 = m ∧ h b v = k :=
  h_range hm hk

theorem verifyE_mem_labels {u v : List Bool} {b : Bool} {t : List ℕ} {N : ℕ} :
    t ∈ labels u b v N ↔ Fits u b v t ∧ t.sum = N :=
  mem_labels

theorem verifyE_coeff_labels (u : List Bool) (b : Bool) (v : List Bool) (N : ℕ) :
    PowerSeries.coeff N (path u b v) = (labels u b v N).card :=
  coeff_labels u b v N

theorem verifyE_series (u : List Bool) (b : Bool) (v : List Bool) :
    path u b v * (Q ℂ (u.length+1+(v.length+1)) : PowerSeries ℂ) =
      ((X^(B u + B v) * MarkedRoot.H (u.length+1) (v.length+1) (h b v) : ℂ[X]) :
        PowerSeries ℂ) :=
  series u b v

theorem verifyE_B_positions (u : List Bool) :
    ((u.zipIdx 1).map (fun p => p.2 * p.1.toNat)).sum = B u :=
  B_positions u

end PathPeriods.MarkedCount

namespace PathPeriods.MarkedBridge

open Polynomial MarkedRoot
variable {A m h d f p q i j : ℕ} {z w : ℂ}

theorem verifyE_lost_power_iff (ha : m+2 ≤ A) (hm : 1 ≤ m) (hh : h ≤ m) (hne : 2*h ≠ m)
    (hp : Nat.Prime p) (hz : IsPrimitiveRoot z (p^i)) :
    Lost A m h (p^i) z ↔ Even m ∧ A+m+1 = 2*p^i ∧ Odd p ∧
      p^i ∣ (m+1) * MarkedPower.offset m h :=
  lost_power_iff ha hm hh hne hp hz

theorem verifyE_sharp (ha : m+2 ≤ A) (hm : 1 ≤ m) (hh : h ≤ m) (hne : 2*h ≠ m)
    (hp : Nat.Prime p) (hz : IsPrimitiveRoot z (p^i)) (hl : Lost A m h (p^i) z) :
    Even m ∧ Odd p ∧ 3*p^i ≤ (m+1)^2 ∧
      (3*p^i = (m+1)^2 ↔
        (∃ s : ℕ, 2 ≤ s ∧ m+1 = 3^s) ∧ 3 * MarkedPower.offset m h = m+1 ∧
          p^i = (m+1)^2 / 3) :=
  sharp ha hm hh hne hp hz hl

theorem verifyE_attained (s : ℕ) (hs : 2 ≤ s) :
    let m := 3^s - 1
    let y := 3^(s-1)
    let d := 3^(2*s-1)
    let A := 2*d - (m+1)
    m+2 ≤ A ∧ A+m+1 = 2*d ∧ 3*d = (m+1)^2 ∧
      ∀ h : ℕ, h = m/2 - y ∨ h = m/2 + y →
        h ≤ m ∧ 2*h ≠ m ∧ MarkedPower.offset m h = y ∧
        ∀ z : ℂ, IsPrimitiveRoot z d → Lost A m h d z :=
  attained s hs

end PathPeriods.MarkedBridge

namespace PathPeriods.MarkedBudget

open MarkedPower
variable {t m h X y p e j s q : ℕ}

theorem verifyE_sharp (t N : ℕ) :
    ∃ m h a p e : ℕ, N < m ∧ Marked m t h ∧ 2 * h < m ∧ m + 1 ≤ a ∧
      Nat.Prime p ∧ Odd p ∧ 0 < e ∧ a + m + 2 = 2 * p ^ e ∧
      Test m h (p ^ e) ∧ p ^ e = H t * (m + 1) :=
  sharp t N

theorem verifyE_equality_iff (hp : Nat.Prime p) :
    (Marked m t h ∧ 2 * h ≠ m ∧ m + 1 < p ^ e ∧ Test m h (p ^ e) ∧
      p ^ e = H t * (m + 1)) ↔
    Odd p ∧ ∃ j s : ℕ, 0 < j ∧ j < s ∧ H t = p ^ j ∧
      m + 1 = p ^ s ∧ 2 * h + 1 = H t ∧ e = s + j :=
  equality_iff hp

end PathPeriods.MarkedBudget

namespace PathPeriods.MarkedPeriod

open Polynomial Poles Quasi MarkedRoot SingleGaussian
variable {A m h B d t p e : ℕ} {ζ : ℂ} {F : PowerSeries ℂ}
open scoped Classical

theorem verifyE_clears (ha : 1 ≤ A) (hm : 1 ≤ m) :
    (∀ x : PathGeometry.V (A-1) 1 (m-1) → ℝ,
      Geometry.Vertex (PathGeometry.edge (A-1) 1 (m-1)) x → Geometry.Clears t x) ↔
    Single.D (A-1) m ∣ t :=
  clears ha hm

theorem verifyE_missing_iff (B : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    (Intervals.hasSize (A-1) 1 (m-1) d ∧
      rootMultiplicity ζ (Q ℂ (A+m)) ≤ rootMultiplicity ζ (X ^ B * H A m h)) ↔
    Intervals.hasSize (A-1) 1 (m-1) d ∧ A+m < 2*d ∧ Endpoint A m h d :=
  missing_iff B ha hm hh hd hζ

theorem verifyE_power_loss_cases (ha : 1 ≤ A) (hm : 1 ≤ m) (hp : p.Prime) (he : 0 < e) :
    p ^ e ∣ Single.D (A-1) m ∧ ¬ p ^ e ∣ T A m h ↔
    (A < m ∧ p ^ e = m ∧ p ^ e ∣ h*A) ∨
    (p ^ e ≠ A ∧ A+m+1 = 2*p ^ e ∧ Phase (m % p ^ e) (p ^ e) (h*A)) :=
  power_loss_cases ha hm hp he

theorem verifyE_loss_unique {q f : ℕ} (ha : 1 ≤ A) (hm : 1 ≤ m)
    (hh : 2*h ≠ m) (hh' : h ≤ m)
    (hp : p.Prime) (he : 0 < e) (hq : q.Prime) (hf : 0 < f)
    (h₁ : p ^ e ∣ Single.D (A-1) m ∧ ¬ p ^ e ∣ T A m h)
    (h₂ : q ^ f ∣ Single.D (A-1) m ∧ ¬ q ^ f ∣ T A m h) :
    p = q ∧ e = f :=
  loss_unique ha hm hh hh' hp he hq hf h₁ h₂

theorem verifyE_prime_ratio (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m) (hh' : h ≤ m)
    (hp : p.Prime) (he : 0 < e)
    (hl : p ^ e ∣ Single.D (A-1) m ∧ ¬ p ^ e ∣ T A m h) :
    Single.D (A-1) m = p * T A m h :=
  prime_ratio ha hm hh hh' hp he hl

theorem verifyE_equal_iff (ha : 1 ≤ A) (hm : 1 ≤ m) :
    Single.D (A-1) m = T A m h ↔
      ¬ ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ Intervals.hasSize (A-1) 1 (m-1) (p ^ e) ∧
        A+m < 2*p ^ e ∧ Endpoint A m h (p ^ e) :=
  equal_iff ha hm

theorem verifyE_dichotomy (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m) (hh' : h ≤ m) :
    Single.D (A-1) m = T A m h ∨
      ∃ p : ℕ, Nat.Prime p ∧ Single.D (A-1) m = p * T A m h :=
  dichotomy ha hm hh hh'

end PathPeriods.MarkedPeriod

namespace PathPeriods.MarkedFull

open MarkedCount MarkedPeriod Quasi
variable {u v : List Bool} {b : Bool} {A m g p e t : ℕ}

theorem verifyE_sequence_eq (u : List Bool) (b : Bool) (v : List Bool) :
    counts u b v = seq (path u b v) :=
  sequence_eq u b v

theorem verifyE_period_iff_count (hne : 2*h b v ≠ v.length+1) :
    HasPeriod (counts u b v) t ↔
      0 < t ∧ T (u.length+1) (v.length+1) (h b v) ∣ t :=
  period_iff_count hne

theorem verifyE_least (u : List Bool) (hne : 2*h b v ≠ v.length+1) :
    let s := T (u.length+1) (v.length+1) (h b v)
    HasPeriod (counts u b v) s ∧ ∀ t, HasPeriod (counts u b v) t → s ≤ t :=
  least u hne

theorem verifyE_criterion (ha : v.length+2 ≤ u.length) (hne : 2*h b v ≠ v.length+1)
    (hp : p.Prime) (he : 0 < e) :
    Lost u b v (p^e) ↔
      Even (v.length+1) ∧ u.length+1+(v.length+1)+1 = 2*p^e ∧ Odd p ∧
      p^e ∣ (v.length+2)*MarkedPower.offset (v.length+1) (h b v) :=
  criterion ha hne hp he

theorem verifyE_cost (ha : v.length+2 ≤ u.length) (hne : 2*h b v ≠ v.length+1)
    (hp : p.Prime) (he : 0 < e) (hc : b.toNat + v.count true ≤ t)
    (hl : Lost u b v (p^e)) :
    p^e ≤ min (MarkedBudget.H t * (v.length+2)) ((v.length+2)^2/3) :=
  cost ha hne hp he hc hl

theorem verifyE_ratio (hne : 2*h b v ≠ v.length+1) (hp : p.Prime) (he : 0 < e)
    (hl : Lost u b v (p^e)) :
    Single.D u.length (v.length+1) = p * T (u.length+1) (v.length+1) (h b v) :=
  ratio hne hp he hl

theorem verifyE_long_equal_iff (ha : v.length+2 ≤ u.length) (hne : 2*h b v ≠ v.length+1) :
    Single.D u.length (v.length+1) = T (u.length+1) (v.length+1) (h b v) ↔
    ¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ Even (v.length+1) ∧
      u.length+1+(v.length+1)+1 = 2*p^e ∧ Odd p ∧
      p^e ∣ (v.length+2)*MarkedPower.offset (v.length+1) (h b v) :=
  long_equal_iff ha hne

theorem verifyE_realized (t N : ℕ) :
    ∃ (u : List Bool) (b : Bool) (v : List Bool) (p e : ℕ),
    N < v.length+1 ∧ b.toNat + v.count true ≤ t ∧ 2*h b v < v.length+1 ∧
    v.length+2 ≤ u.length ∧ Nat.Prime p ∧ 0 < e ∧
    Lost u b v (p^e) ∧ p^e = MarkedBudget.H t * (v.length+2) ∧
    HasPeriod (counts u b v) (T (u.length+1) (v.length+1) (h b v)) ∧
    ∀ s, HasPeriod (counts u b v) s → T (u.length+1) (v.length+1) (h b v) ≤ s :=
  realized t N

theorem verifyE_quadratic (s : ℕ) (hs : 2 ≤ s) :
    let m := 3^s - 1
    let d := 3^(2*s-1)
    let y := 3^(s-1)
    ∀ g : ℕ, g = m/2 - y ∨ g = m/2 + y →
      ∃ (u : List Bool) (b : Bool) (v : List Bool),
        v.length+1 = m ∧ u.length+m+2 = 2*d ∧ h b v = g ∧
        3*d = (m+1)^2 ∧ Lost u b v d ∧
        Single.D u.length m = 3 * T (u.length+1) m g ∧
        HasPeriod (counts u b v) (T (u.length+1) m g) ∧
        ∀ t, HasPeriod (counts u b v) t → T (u.length+1) m g ≤ t :=
  quadratic s hs

end PathPeriods.MarkedFull

namespace PathPeriods.CentreRatio

variable {A m t p e d : ℕ}

theorem verifyE_dichotomy (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (ht : Period A m t) :
    Single.D (A-1) m / t = 1 ∨ Nat.Prime (Single.D (A-1) m / t) :=
  dichotomy ha hm he ht

theorem verifyE_ratio_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (ht : Period A m t)
    (hp : p.Prime) :
    Single.D (A-1) m / t = p ↔ Even (min A m) ∧ ∃ e : ℕ, 0 < e ∧ Missing A m (p^e) :=
  ratio_iff ha hm he ht hp

theorem verifyE_odd_ratio (ha : 1 ≤ A) (hm : 1 ≤ m) (he : Even m) (ht : Period A m t)
    (ho : Odd (min A m)) : Single.D (A-1) m / t = 1 :=
  odd_ratio ha hm he ht ho

theorem verifyE_long_ratio_iff (hm : 1 ≤ m) (he : Even m) (ht : Period (a+1) m t)
    (ha : 2*(m+1) ≤ a) (hp : p.Prime) :
    Single.D a m / t = p ↔ ∃ e : ℕ, 0 < e ∧ a+1+m = 2*p^e-1 :=
  long_ratio_iff hm he ht ha hp

theorem verifyE_long_one_iff (hm : 1 ≤ m) (he : Even m) (ht : Period (a+1) m t)
    (ha : 2*(m+1) ≤ a) :
    Single.D a m / t = 1 ↔
      ¬ ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ a+1+m = 2*p^e-1 :=
  long_one_iff hm he ht ha

theorem verifyE_sharp (he : Even m) :
    Even (2*m+1+1+m) ∧ (∀ d, Missing (2*m+1+1) m d ↔ d = m+1) :=
  sharp he

theorem verifyE_sharp_ratio_iff (hm : 1 ≤ m) (he : Even m) (ht : Period (2*m+1+1) m t)
    (hp : p.Prime) :
    Single.D (2*m+1) m / t = p ↔ ∃ e : ℕ, 0 < e ∧ p^e = m+1 :=
  sharp_ratio_iff hm he ht hp

theorem verifyE_six_two (ht : Period 2 6 t) :
    (∀ d, Missing 2 6 d ↔ d = 3 ∨ d = 6) ∧ Single.D 1 6 / t = 3 :=
  six_two ht

theorem verifyE_four_one (ht : Period 1 4 t) :
    (∀ d, Missing 1 4 d ↔ d = 2) ∧ 4 ∣ t ∧ Single.D 0 4 / t = 1 :=
  four_one ht

end PathPeriods.CentreRatio

namespace PathPeriods.CentreMissing

open CentreRatio
open scoped Classical
variable {A m d n : ℕ}

theorem verifyE_missing_supported (h : Missing A m d) :
    0 < d ∧ d ≤ A+m ∧ (m < A → d ≠ A) :=
  missing_supported h

end PathPeriods.CentreMissing

namespace PathPeriods.CentreFull

open Polynomial Poles Quasi MarkedRoot SingleGaussian CentreRatio CentreMissing
variable {A m h B d t p e : ℕ} {ζ : ℂ} {F : PowerSeries ℂ}
open scoped Classical
open MarkedCount MarkedFull

theorem verifyE_multiplicity (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h=m)
    (hd : 0 < d) (hl : d ≤ A+m) (hz : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ (H A m h) = CentreMissing.zeros A m d :=
  multiplicity ha hm hh hd hl hz

theorem verifyE_numerator_ne_zero (B : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ m) :
    (X : ℂ[X]) ^ B * H A m h ≠ 0 :=
  numerator_ne_zero B ha hm

theorem verifyE_pole_iff (B : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h=m)
    (hd : 0 < d) (hl : d ≤ A+m) (hz : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ (X^B * H A m h) < rootMultiplicity ζ (Q ℂ (A+m)) ↔
      (m < A → d ≠ A) ∧ ¬ Missing A m d :=
  pole_iff B ha hm hh hd hl hz

theorem verifyE_period (A m : ℕ) : Period A m (T A m) :=
  period A m

theorem verifyE_period_full_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h = m)
    (hB : B ≤ A*(A-1)/2 + m*(m-1)/2)
    (hF : F * (Q ℂ (A+m) : PowerSeries ℂ) = ((X ^ B * H A m h : ℂ[X]) : PowerSeries ℂ)) :
    HasPeriod (seq F) t ↔ 0 < t ∧ T A m ∣ t :=
  period_full_iff ha hm hh hB hF

theorem verifyE_from_labels {u v : List Bool} {b : Bool} (hh : 2*MarkedCount.h b v = v.length+1) :
    HasPeriod (counts u b v) t ↔ 0 < t ∧ T (u.length+1) (v.length+1) ∣ t :=
  from_labels hh

theorem verifyE_least {u v : List Bool} {b : Bool} (hh : 2*MarkedCount.h b v = v.length+1) :
    let s := T (u.length+1) (v.length+1)
    HasPeriod (counts u b v) s ∧ ∀ t, HasPeriod (counts u b v) t → s ≤ t :=
  least hh

theorem verifyE_classification {u v : List Bool} {b : Bool} (hh : 2*MarkedCount.h b v = v.length+1) :
    let s := T (u.length+1) (v.length+1)
    let D := Single.D u.length (v.length+1)
    HasPeriod (counts u b v) s ∧ (∀ t, HasPeriod (counts u b v) t → s ≤ t) ∧
      (D/s = 1 ∨ Nat.Prime (D/s)) ∧ (∀ p, Nat.Prime p →
        (D/s = p ↔ Even (min (u.length+1) (v.length+1)) ∧
          ∃ e : ℕ, 0 < e ∧ Missing (u.length+1) (v.length+1) (p^e))) :=
  classification hh

theorem verifyE_unbounded (hm : 1 ≤ m) (he : Even m) (k : ℕ) :
    ∃ a : ℕ, 2*(m+1) ≤ a ∧ k < Single.D a m / T (a+1) m :=
  unbounded hm he k

theorem verifyE_examples :
    (∀ d, Missing 2 6 d ↔ d = 3 ∨ d = 6) ∧ Single.D 1 6 / T 2 6 = 3 ∧
    (∀ d, Missing 1 4 d ↔ d = 2) ∧ 4 ∣ T 1 4 ∧ Single.D 0 4 / T 1 4 = 1 :=
  examples

end PathPeriods.CentreFull

namespace PathPeriods.WordObstruction

open Word WordFull WordSub Asymptotics Filter

theorem verifyE_quadratic (s : ℕ) (hs : 2 ≤ s) :
    let m := 3^s - 1
    ∃ (a : ℕ) (b : Bool) (v : List Bool),
      let w := (false,b)::block true v
      w.length = m ∧ 0 < v.count true ∧ ¬ (InFirst w ∨ InSecond w) ∧
      3 * (a + m + 2) = 2 * (m+1)^2 ∧ T a w < D (signs a w) :=
  quadratic s hs

theorem verifyE_no_subquadratic (f : ℕ → ℕ)
    (hf : (fun m => (f m : ℝ)) =o[atTop] (fun m : ℕ => (m : ℝ)^2)) (M : ℕ) :
    ∃ (m a : ℕ) (b : Bool) (v : List Bool),
      let w := (false,b)::block true v
      M ≤ m ∧ w.length = m ∧ 0 < v.count true ∧ ¬ (InFirst w ∨ InSecond w) ∧
      3 * (a + m + 2) = 2 * (m+1)^2 ∧ f m ≤ a ∧ T a w < D (signs a w) :=
  no_subquadratic f hf M

end PathPeriods.WordObstruction
