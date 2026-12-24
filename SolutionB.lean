module

public import PathPeriods.WordGeometry
public import PathPeriods.WordFull
public import PathPeriods.WordSeries
public import PathPeriods.WordField
public import PathPeriods.WordShort
public import PathPeriods.WordFar
public import PathPeriods.WordArray
public import PathPeriods.WordValuation
public import PathPeriods.WordPrefix
public import PathPeriods.WordPotential
public import PathPeriods.WordMarking
public import PathPeriods.WordShift
public import PathPeriods.Quasi
public import PathPeriods.WordLattice
public import PathPeriods.WordPoly
public import PathPeriods.WordMoments
public import PathPeriods.WordExpansion
public import PathPeriods.Reverse

@[expose] public section
noncomputable section

namespace PathPeriods.Quasi

open Polynomial Poles
variable {t k : ℕ} {A B : ℂ[X]} {F : PowerSeries ℂ}

theorem verifyB_residue_iff {f : ℕ → ℂ} (ht : 0 < t) :
    HasPeriod f t ↔ ∃ P : ℕ → ℂ[X], ∀ n : ℕ, f n = eval (n : ℂ) (P (n % t)) :=
  residue_iff ht

end PathPeriods.Quasi

namespace PathPeriods.Reverse

open Geometry Quasi
open scoped Classical

theorem verifyB_flip_involutive (ss : List Bool) : flip (flip ss) = ss :=
  flip_involutive ss

theorem verifyB_flip_prepend (a : ℕ) (ss : List Bool) :
    flip (List.replicate a true ++ ss) = flip ss ++ List.replicate a false :=
  flip_prepend a ss

theorem verifyB_clears_iff (ss : List Bool) (d : ℕ) :
    ClearsAll (flip ss) d ↔ ClearsAll ss d :=
  clears_iff ss d

end PathPeriods.Reverse

namespace PathPeriods.WordGeometry

open Geometry Reverse
variable {s : List Bool} {l r k : ℕ}

theorem verifyB_segment_ideal (hlr : l ≤ r) (hr : r ≤ s.length) :
    Ideal (edge s) (segment s l r) ↔
      (l = 0 ∨ s[l-1]? = some false) ∧ (r = s.length ∨ s[r]? = some true) :=
  segment_ideal hlr hr

theorem verifyB_connected_segment (hlr : l ≤ r) (hr : r ≤ s.length) :
    Connected (edge s) (segment s l r) :=
  connected_segment hlr hr

theorem verifyB_exists_segment {I : Finset (V s)} (hne : I.Nonempty)
    (hc : Connected (edge s) I) :
    ∃ l r, l ≤ r ∧ r ≤ s.length ∧ I = segment s l r :=
  exists_segment hne hc

theorem verifyB_size_iff (s : List Bool) (k : ℕ) :
    Word.size s k ↔ ∃ I : Finset (V s),
      I.Nonempty ∧ Ideal (edge s) I ∧ Connected (edge s) I ∧ I.card = k :=
  size_iff s k

theorem verifyB_size_iff_vertex (s : List Bool) (k : ℕ) :
    Word.size s k ↔ ∃ x : V s → ℝ, Vertex (edge s) x ∧ (supp x).card = k :=
  size_iff_vertex s k

theorem verifyB_D_dvd_iff (s : List Bool) (t : ℕ) :
    Word.D s ∣ t ↔ ∀ k, Word.size s k → k ∣ t :=
  D_dvd_iff s t

theorem verifyB_clears (s : List Bool) (t : ℕ) : Reverse.ClearsAll s t ↔ Word.D s ∣ t :=
  clears s t

theorem verifyB_D_flip (s : List Bool) : Word.D (Reverse.flip s) = Word.D s :=
  D_flip s

end PathPeriods.WordGeometry

namespace PathPeriods.WordPoly

open Polynomial Word Poles SingleGaussian

theorem verifyB_proper (a : ℕ) (w : W) :
    (P a w).natDegree < (Q ℂ (a+w.length+1)).natDegree :=
  proper a w

end PathPeriods.WordPoly

namespace PathPeriods.WordSeries

open Polynomial Word Poles SingleGaussian

theorem verifyB_series (a : ℕ) (w : W) :
    F a w * (Q ℂ (a+w.length+1) : PowerSeries ℂ) = (P a w : PowerSeries ℂ) :=
  series a w

end PathPeriods.WordSeries

namespace PathPeriods.WordExpansion

open Polynomial hiding factor
open Poles Word WordCut SingleGaussian

theorem verifyB_expand (a : ℕ) (w : Word.W) :
    Word.P a w * WordCut.den a w = WordCut.H w (a+w.length+1) * Poles.Q ℂ (a+w.length+1) :=
  expand a w

end PathPeriods.WordExpansion

namespace PathPeriods.WordMoments

open Polynomial hiding factor
open Word Poles

theorem verifyB_den_ne_zero (a : ℕ) (w : W) : WordCut.den a w ≠ 0 :=
  den_ne_zero a w

end PathPeriods.WordMoments

namespace PathPeriods.WordFull

open Polynomial Poles Quasi Word
open scoped Classical

theorem verifyB_T_pos (a : ℕ) (w : W) : 0 < T a w :=
  T_pos a w

theorem verifyB_pole_iff {a : ℕ} {w : W} {d : ℕ} {z : ℂ} (hd : 0 < d)
    (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (P a w) < rootMultiplicity z (Q ℂ (a+w.length+1)) ↔ hit a w d :=
  pole_iff hd hz

theorem verifyB_period_iff (a : ℕ) (w : W) (t : ℕ) :
    HasPeriod (seq (F a w)) t ↔ 0 < t ∧ T a w ∣ t :=
  period_iff a w t

theorem verifyB_supported {a : ℕ} {w : W} {d : ℕ} (hd : 0 < d) (h : hit a w d) :
    ∃ j, Word.size (signs a w) j ∧ d ∣ j :=
  supported hd h

theorem verifyB_T_dvd_D (a : ℕ) (w : W) : T a w ∣ D (signs a w) :=
  T_dvd_D a w

theorem verifyB_collapse_iff (a : ℕ) (w : W) : T a w < D (signs a w) ↔ Lost a w :=
  collapse_iff a w

end PathPeriods.WordFull

namespace PathPeriods.WordValuation

open Polynomial Poles Word WordFull
open scoped Classical
open WordMoments IntegerTest

theorem verifyB_valuation (a : ℕ) (w : W) {p : ℕ} (hp : Nat.Prime p) :
    (T a w).factorization p = (orders a w).sup (fun d => d.factorization p) :=
  valuation a w hp

theorem verifyB_collapse_iff_zero (a : ℕ) (w : W) :
    T a w < D (signs a w) ↔ ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
      ∀ d, (∃ j, Word.size (signs a w) j ∧ d ∣ j) →
        p^(D (signs a w)).factorization p ∣ d →
        ∀ k < min (WordMoments.order a w d) (HZ w (a+w.length+1)).support.card,
          energy (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k = 0 :=
  collapse_iff_zero a w

end PathPeriods.WordValuation

namespace PathPeriods.WordArray

open Polynomial Word WordMoments
open IntegerTest WordFull WordValuation

theorem verifyB_specialize (a : ℕ) (w : W) :
    (shifted w).eval (X^(a+1)) = HZ w (a+w.length+1) :=
  specialize a w

theorem verifyB_exponent_eq (m a : ℕ) (b : Index) :
    (exponent a b : ℤ) = original m b + ((a+m+1 : ℕ) : ℤ) * b.1 :=
  exponent_eq m a b

theorem verifyB_expansion (P : Polynomial ℤ[X]) (a : ℕ) :
    P.eval (X^(a+1)) = ∑ b ∈ cells P, C (weight P b) * X ^ exponent a b :=
  expansion P a

theorem verifyB_moments (a : ℕ) (w : W) (d k r : ℕ) :
    moment (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k r =
      moment (cells (shifted w)) (weight (shifted w)) (exponent a) d k r :=
  moments a w d k r

theorem verifyB_energies (a : ℕ) (w : W) (d k : ℕ) :
    energy (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k =
      energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k :=
  energies a w d k

theorem verifyB_pole_iff (a : ℕ) (w : W) {d u : ℕ} {z : ℂ} (hd : 0 < d) (hu : 0 < u)
    (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (WordCut.den a w) - rootMultiplicity z (WordCut.H w (a+w.length+1)) = u ↔
      ∃ k < min (WordMoments.order a w d) (cells (shifted w)).card,
        WordMoments.order a w d = k + u ∧
        (∀ i < k, ¬ 0 < energy (cells (shifted w)) (weight (shifted w)) (exponent a) d i) ∧
        0 < energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k :=
  pole_iff a w hd hu hz

theorem verifyB_hit_iff (a : ℕ) (w : W) {d : ℕ} (hd : 0 < d) :
    WordFull.hit a w d ↔ ∃ k < min (WordMoments.order a w d) (cells (shifted w)).card,
      0 < energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k :=
  hit_iff a w hd

theorem verifyB_zero_iff (a : ℕ) (w : W) {d : ℕ} (hd : 0 < d) :
    ¬ hit a w d ↔
      ∀ k < min (WordMoments.order a w d) (cells (shifted w)).card,
        energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k = 0 :=
  zero_iff a w hd

theorem verifyB_collapse_iff_zero (a : ℕ) (w : W) :
    T a w < D (signs a w) ↔ ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
      ∀ d, (∃ j, Word.size (signs a w) j ∧ d ∣ j) →
        p^(D (signs a w)).factorization p ∣ d →
        ∀ k < min (WordMoments.order a w d) (cells (shifted w)).card,
          energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k = 0 :=
  collapse_iff_zero a w

end PathPeriods.WordArray

namespace PathPeriods.WordField

open Polynomial Word WordCut WordSub

theorem verifyB_root_iff (w : W) (t : ℤ) : Root w t ↔ (H w).eval (q^t) = 0 :=
  root_iff w t

theorem verifyB_slope (w : W) :
    φ ((derivative (neg 1 w)).eval 1) =
      shift 1 w * (q⁻¹ * (derivative (H w)).eval q⁻¹) :=
  slope w

theorem verifyB_classify (b : Bool) (v : W) (t : ℤ) :
    (H ((false,b)::v)).eval (q^t) = 0 ↔
      t = -1 ∧ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)) :=
  classify b v t

theorem verifyB_simple (b : Bool) (v : W) (hr : (H ((false,b)::v)).eval q⁻¹ = 0) :
    rootMultiplicity q⁻¹ (H ((false,b)::v)) = 1 :=
  simple b v hr

theorem verifyB_weak_iff (v : List Bool) (t : ℤ) :
    (H (weak (false::v))).eval (q^t) = 0 ↔ t = -1 ∧ Inversions.I (false::v) = 1 :=
  weak_iff v t

end PathPeriods.WordField

namespace PathPeriods.WordShort

open Polynomial Word WordSub

theorem verifyB_iff_field (b : Bool) (v : W) (n d : ℕ) (t : ℤ) (z : ℂ)
    (hn : v.length+1 < n) (ht : t.natAbs ≤ v.length+1)
    (hd : 3*(v.length+1)^2 < d) (hz : IsPrimitiveRoot z d) (he : z^n = z^t)
    (hφ : if t < 0 then (v.length+1)*(v.length+2)+2*(v.length+1)*t.natAbs < 2*d.totient
          else (v.length+1)*(v.length+2) < d.totient) :
    (WordCut.H ((false,b)::v) n).eval z = 0 ↔
      (WordField.H ((false,b)::v)).eval (WordField.q^t) = 0 :=
  iff_field b v n d t z hn ht hd hz he hφ

end PathPeriods.WordShort

namespace PathPeriods.WordFar

open Polynomial Word WordArc WordFull WordSub SingleGaussian

theorem verifyB_nonzero (b : Bool) (v : W) (n d : ℕ) (m : ℕ) (hv : m = v.length+1)
    (hd : 3*m^2 < d) (hl : m < n%d) (hu : n%d + m < d) :
    (WordCut.H ((false,b)::v) n).eval (z d) ≠ 0 :=
  nonzero b v n d m hv hd hl hu

end PathPeriods.WordFar

namespace PathPeriods.WordLattice

open Geometry Reverse Word WordFull
open scoped Classical

theorem verifyB_counts (a : ℕ) (w : W) :
    (fun N => (count a w N : ℂ)) = Quasi.seq (Word.F a w) :=
  counts a w

theorem verifyB_period (a : ℕ) (w : W) (t : ℕ) :
    Quasi.HasPeriod (fun N => (count a w N : ℂ)) t ↔ 0 < t ∧ T a w ∣ t :=
  period a w t

end PathPeriods.WordLattice

namespace PathPeriods.WordPrefix

open Polynomial Word WordFull WordSub
open scoped Classical

theorem verifyB_series (a : ℕ) (u : List Bool) (w : W) :
    F a (block true u ++ w) = PowerSeries.X ^ cost a u * F (a+u.length) w :=
  series a u w

theorem verifyB_numerator (a : ℕ) (u : List Bool) (w : W) :
    P a (block true u ++ w) = X ^ cost a u * P (a+u.length) w :=
  numerator a u w

theorem verifyB_least (a : ℕ) (u : List Bool) (w : W) :
    T a (block true u ++ w) = T (a+u.length) w :=
  least a u w

theorem verifyB_lattice (u : List Bool) (w : W) (t : ℕ) :
    Quasi.HasPeriod (fun N => (WordLattice.count 0 (block true u ++ w) N : ℂ)) t ↔
      0 < t ∧ T u.length w ∣ t :=
  lattice u w t

end PathPeriods.WordPrefix

namespace PathPeriods.WordPotential

open scoped Classical
open IdealCount
variable {V : Type} [Fintype V] [PartialOrder V]
variable {σ τ : V → V → Bool} {φ : V → ℤ}

theorem verifyB_translation (h : Change σ τ φ) :
    ∃ e : Part σ ≃ Part τ, ∀ x : Part σ,
      (∀ i, ((e x).val i : ℤ) = x.val i + φ i) ∧
      (∑ i, ((e x).val i : ℤ)) = (∑ i, (x.val i : ℤ)) + ∑ i, φ i :=
  translation h

end PathPeriods.WordPotential

namespace PathPeriods.WordMarking

open Word WordFull WordSub WordClassification

theorem verifyB_outside (b : Bool) (v : List Bool) :
    ¬ (InFirst (rule b (false::v)) ∨ InSecond (rule b (false::v))) :=
  outside b v

theorem verifyB_fixed_rule (b : Bool) (v : List Bool) :
    StableRange (rule b (false::v)) :=
  fixed_rule b v

theorem verifyB_two (b s c : Bool) :
    InFirst [(false,b),(s,c)] ↔ InSecond [(false,b),(s,c)] :=
  two b s c

theorem verifyB_four :
    Unbounded [(false,true),(true,true),(true,true),(true,false)] ∧
    StableRange (Word.weak [false,true,true,true]) :=
  four

theorem verifyB_one_flip (N B : ℕ) :
    ∃ a : ℕ, N ≤ a ∧
      signs a [(false,false),(true,false)] = signs a [(false,true),(true,false)] ∧
      B * T a [(false,false),(true,false)] < T a [(false,true),(true,false)] :=
  one_flip N B

end PathPeriods.WordMarking

namespace PathPeriods.WordShift

open Polynomial Word WordFull WordSub WordPrefix Quasi
variable {t k : ℕ} {f g : PowerSeries ℂ} {p q : ℕ → ℂ[X]}

theorem verifyB_common_iff (ht : 0 < t) (he : g = PowerSeries.X ^ k * f)
    (hp : Represents f t p) (hq : Represents g t q) (j r : ℕ) :
    Common t p j r ↔ Common t q j r :=
  common_iff ht he hp hq j r

theorem verifyB_all_common (u : List Bool) (w : W) :
    let t := T u.length w
    ∃ p q, Represents (F u.length w) t p ∧ Represents (F 0 (block true u ++ w)) t q ∧
      ∀ j r, Common t p j r ↔ Common t q j r :=
  all_common u w

end PathPeriods.WordShift
