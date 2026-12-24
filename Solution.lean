module

public import PathPeriods.WordClassification
public import PathPeriods.WordSlice
public import PathPeriods.WordLattice
public import PathPeriods.WordVertices
public import PathPeriods.WordDimension
public import PathPeriods.Inversions
public import PathPeriods.WordFar
public import PathPeriods.WordFull
public import PathPeriods.WordGeometry
public import PathPeriods.WordValuation

@[expose] public section
noncomputable section

namespace PathPeriods.WordGeometry

open Geometry Reverse

theorem verify_size_iff_vertex (s : List Bool) (k : ℕ) :
    Word.size s k ↔ ∃ x : V s → ℝ, Vertex (edge s) x ∧ (supp x).card = k :=
  size_iff_vertex s k

theorem verify_clears (s : List Bool) (t : ℕ) : Reverse.ClearsAll s t ↔ Word.D s ∣ t :=
  clears s t

end PathPeriods.WordGeometry

namespace PathPeriods.WordFull

open Polynomial Poles Quasi Word
open scoped Classical

theorem verify_pole_iff {a : ℕ} {w : W} {d : ℕ} {z : ℂ} (hd : 0 < d)
    (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (P a w) < rootMultiplicity z (Q ℂ (a+w.length+1)) ↔ hit a w d :=
  pole_iff hd hz

theorem verify_period_iff (a : ℕ) (w : W) (t : ℕ) :
    HasPeriod (seq (F a w)) t ↔ 0 < t ∧ T a w ∣ t :=
  period_iff a w t

theorem verify_supported {a : ℕ} {w : W} {d : ℕ} (hd : 0 < d) (h : hit a w d) :
    ∃ j, Word.size (signs a w) j ∧ d ∣ j :=
  supported hd h

theorem verify_T_dvd_D (a : ℕ) (w : W) : T a w ∣ D (signs a w) :=
  T_dvd_D a w

theorem verify_collapse_iff (a : ℕ) (w : W) : T a w < D (signs a w) ↔ Lost a w :=
  collapse_iff a w

end PathPeriods.WordFull

namespace PathPeriods.WordValuation

open Polynomial Poles Word WordFull
open scoped Classical
open WordMoments IntegerTest

theorem verify_valuation (a : ℕ) (w : W) {p : ℕ} (hp : Nat.Prime p) :
    (T a w).factorization p = (orders a w).sup (fun d => d.factorization p) :=
  valuation a w hp

theorem verify_collapse_iff_zero (a : ℕ) (w : W) :
    T a w < D (signs a w) ↔ ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
      ∀ d, (∃ j, Word.size (signs a w) j ∧ d ∣ j) →
        p^(D (signs a w)).factorization p ∣ d →
        ∀ k < min (WordMoments.order a w d) (HZ w (a+w.length+1)).support.card,
          energy (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k = 0 :=
  collapse_iff_zero a w

end PathPeriods.WordValuation

namespace PathPeriods.Inversions

theorem verify_I_one_iff (w : List Bool) :
    I w = 1 ↔ ∃ a k, w = List.replicate a true ++ false :: true :: List.replicate k false :=
  I_one_iff w

end PathPeriods.Inversions

namespace PathPeriods.WordFar

open Polynomial Word WordFull WordSub SingleGaussian

theorem verify_stable (b : Bool) (v : W) (a : ℕ)
    (ha : 6*(v.length+1)^2 ≤ a)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v))) :
    T a ((false,b)::v) = D (signs a ((false,b)::v)) :=
  stable b v a ha hw

theorem verify_marked (b : Bool) (v : W) (a : ℕ)
    (ha : 6*(v.length+1)^2 ≤ a)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v))) (t : ℕ) :
    Quasi.HasPeriod (Quasi.seq (F a ((false,b)::v))) t ↔
      0 < t ∧ D (signs a ((false,b)::v)) ∣ t :=
  marked b v a ha hw t

theorem verify_weak_case (v : List Bool) (a : ℕ)
    (ha : 6*(v.length+1)^2 ≤ a) (hw : Inversions.I (false::v) ≠ 1) (t : ℕ) :
    Quasi.HasPeriod (Quasi.seq (F a (Word.weak (false::v)))) t ↔
      0 < t ∧ D (signs a (Word.weak (false::v))) ∣ t :=
  weak_case v a ha hw t

theorem verify_retain (b : Bool) (v : W) (a d : ℕ)
    (ha : 8*WordAllOrders.h ((false,b)::v)*(v.length+1)^4 ≤ a)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)))
    (hs : ∃ j, Word.size (signs a ((false,b)::v)) j ∧ d ∣ j) :
    WordFull.hit a ((false,b)::v) d :=
  retain b v a d ha hw hs

end PathPeriods.WordFar

namespace PathPeriods.WordClassification

open Word WordFull WordRatio WordSub

theorem verify_shape (v : List Bool) :
    Inversions.I (false::v) = 1 ↔ ∃ k, v = true :: List.replicate k false :=
  shape v

theorem verify_marked (b : Bool) (v : W) :
    Result ((false,b)::v) (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)) :=
  marked b v

theorem verify_weak_case (v : List Bool) :
    Result (Word.weak (false::v)) (Inversions.I (false::v) = 1) :=
  weak_case v

end PathPeriods.WordClassification

namespace PathPeriods.WordDimension

open Geometry Reverse Module

theorem verify_dimension (s : List Bool) :
    finrank ℝ (vectorSpan ℝ (slice s)) = s.length :=
  dimension s

end PathPeriods.WordDimension

namespace PathPeriods.WordVertices

open Geometry Reverse WordGeometry

theorem verify_count (s : List Bool) :
    Nat.card {x : V s → ℝ // Vertex (edge s) x} = s.length + 1 + Inversions.I s :=
  count s

end PathPeriods.WordVertices

namespace PathPeriods.WordSlice

open Geometry Reverse WordDimension WordClassification Module

theorem verify_extra_iff (s : List Bool) : oneExtra s ↔ Inversions.I s = 1 :=
  extra_iff s

theorem verify_shape (s : List Bool) :
    oneExtra s ↔ ∃ a k, s = List.replicate a true ++ false :: true :: List.replicate k false :=
  shape s

theorem verify_geometric (v : List Bool) (a : ℕ) :
    Persistent (Word.weak (false::v)) ↔ oneExtra (List.replicate a true ++ false::v) :=
  geometric v a

theorem verify_ratios (v : List Bool) (a : ℕ) :
    Unbounded (Word.weak (false::v)) ↔ oneExtra (List.replicate a true ++ false::v) :=
  ratios v a

end PathPeriods.WordSlice

namespace PathPeriods.WordLattice

open Geometry Reverse Word WordFull
open scoped Classical

theorem verify_poly_eq (s : List Bool) : poly s = WordDimension.slice s :=
  poly_eq s

theorem verify_mem_dilate (s : List Bool) (N : ℕ) (x : V s → ℝ) :
    x ∈ dilate s N ↔ Cone (edge s) x ∧ ∑ i, x i = (N : ℝ) :=
  mem_dilate s N x

theorem verify_counts (a : ℕ) (w : W) :
    (fun N => (count a w N : ℂ)) = Quasi.seq (Word.F a w) :=
  counts a w

theorem verify_period (a : ℕ) (w : W) (t : ℕ) :
    Quasi.HasPeriod (fun N => (count a w N : ℂ)) t ↔ 0 < t ∧ T a w ∣ t :=
  period a w t

theorem verify_weak_count (a : ℕ) (s : List Bool) (N : ℕ) :
    count a (Word.weak s) N = ehrhart (List.replicate a true ++ s) N :=
  weak_count a s N

theorem verify_ehrhart_period (a : ℕ) (s : List Bool) (t : ℕ) :
    Quasi.HasPeriod (fun N => (ehrhart (List.replicate a true ++ s) N : ℂ)) t ↔
      0 < t ∧ T a (Word.weak s) ∣ t :=
  ehrhart_period a s t

end PathPeriods.WordLattice
