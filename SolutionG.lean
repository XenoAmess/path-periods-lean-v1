module

public import PathPeriods.WordFull
public import PathPeriods.WordPoly
public import PathPeriods.WordSeries
public import PathPeriods.WordNonneg
public import PathPeriods.WordConditional
public import PathPeriods.WordTransfer
public import PathPeriods.WordCoefficient
public import PathPeriods.WordDensity
public import PathPeriods.WordRankCount
public import PathPeriods.WordAtOne
public import PathPeriods.WordPrefix
public import PathPeriods.WordTest
public import PathPeriods.WordDescentPoly

@[expose] public section
noncomputable section

namespace PathPeriods.WordPoly

open Polynomial Word Poles SingleGaussian

theorem verifyG_nonzero (a : ℕ) (w : W) : F a w ≠ 0 :=
  nonzero a w

end PathPeriods.WordPoly

namespace PathPeriods.WordTest

open Polynomial Poles
variable {P B A C : ℂ[X]} {S : PowerSeries ℂ} {n d t : ℕ} {z : ℂ}
variable {ι : Type*} (u : Finset ι) (w : ι → ℤ) (e : ι → ℕ)

theorem verifyG_no_pole (hs : IdealCount.Reg z S)
    (he : S * (B : PowerSeries ℂ) = (P : PowerSeries ℂ)) (hp : P ≠ 0) :
    rootMultiplicity z B ≤ rootMultiplicity z P :=
  no_pole hs he hp

end PathPeriods.WordTest

namespace PathPeriods.WordSeries

open Polynomial Word Poles SingleGaussian

theorem verifyG_nonzero (a : ℕ) (w : W) : P a w ≠ 0 :=
  nonzero a w

end PathPeriods.WordSeries

namespace PathPeriods.WordFull

open Polynomial Poles Word
open scoped Classical

theorem verifyG_H_ne (a : ℕ) (w : W) : WordCut.H w (a+w.length+1) ≠ 0 :=
  H_ne a w

end PathPeriods.WordFull

namespace PathPeriods.WordNonneg

open Polynomial Word WordSub WordCut SingleGaussian

theorem verifyG_A_ne_zero (w : W) (j : ℕ) : A w j ≠ 0 :=
  A_ne_zero w j

end PathPeriods.WordNonneg

namespace PathPeriods.WordConditional

open Word
open scoped Classical

theorem verifyG_mem_rows {w : W} {t N : ℕ} {l : List ℕ} :
    l ∈ rows w t N ↔ Fits w (t::l) ∧ l.sum = N :=
  mem_rows

theorem verifyG_mem_full {w : W} {N : ℕ} {l : List ℕ} :
    l ∈ labels w N ↔ Fits w l ∧ l.sum = N :=
  mem_full

theorem verifyG_start (w : W) : bound w 0 = F 0 w :=
  start w

theorem verifyG_step (w : W) (t : ℕ) :
    bound w (t+1) + tail w t * PowerSeries.X^t = bound w t :=
  step w t

end PathPeriods.WordConditional

namespace PathPeriods.WordTransfer

open Polynomial hiding factor
open Word WordCut WordExpansion Poles SingleGaussian WordConditional

theorem verifyG_at_one (w : W) : (raised w).eval 1 = P 0 w :=
  at_one w

theorem verifyG_minus (b : Bool) (w : W) (u : ℂ[X]) :
    (cleared ((false,b)::w)).eval u = (raised w).eval (X^b.toNat * u) :=
  minus b w u

theorem verifyG_plus (b : Bool) (w : W) (u : ℂ[X]) :
    (cleared ((true,b)::w)).eval u + (raised w).eval (X^(!b).toNat * u) = P 0 w :=
  plus b w u

theorem verifyG_drop (w : W) (t : ℕ) :
    (raised w).eval (X^(t+1)) + (cleared w).eval (X^t) * X^t * factor ℂ (w.length+1) =
      (raised w).eval (X^t) :=
  drop w t

theorem verifyG_conditional (w : W) (t : ℕ) :
    tail w t * (Q ℂ w.length : PowerSeries ℂ) =
      (((cleared w).eval (X^t) : ℂ[X]) : PowerSeries ℂ) :=
  conditional w t

theorem verifyG_at_lower_bound (w : W) (t : ℕ) :
    bound w t * (Q ℂ (w.length+1) : PowerSeries ℂ) =
      (((raised w).eval (X^t) : ℂ[X]) : PowerSeries ℂ) :=
  at_lower_bound w t

theorem verifyG_constant (b : Bool) (w : W) :
    (cleared ((true,b)::w)).eval 0 = P 0 w ∧
    (cleared ((true,b)::w)).eval 0 ≠ 0 ∧
    (cleared ((true,b)::w)).eval 0 = (raised w).eval 1 :=
  constant b w

end PathPeriods.WordTransfer

namespace PathPeriods.WordCoefficient

open Word WordCut WordTransfer WordNonneg Polynomial ThreeNumerator WordMoments

theorem verifyG_lift_int (w : W) :
    (integral w).map (Polynomial.mapRingHom (Int.castRingHom ℂ)) = cleared w :=
  lift_int w

theorem verifyG_coeff (w : W) (e : ℕ) :
    (integral w).coeff e =
      if e ≤ w.length ∧ w.length-e ∈ cuts w then GZ e (w.length-e) * BZ w (w.length-e)
      else 0 :=
  coeff w e

theorem verifyG_gaussian (w : W) (e : ℕ) : GZ e (w.length-e) ∣ (integral w).coeff e :=
  gaussian w e

theorem verifyG_at_cut (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    (cleared w).coeff (w.length-j) = A w j :=
  at_cut w hj

theorem verifyG_locations (w : W) (e : ℕ) :
    (e ≤ w.length ∧ w.length-e ∈ cuts w) ↔
      e = w.length ∨ ∃ b, w[e]? = some (true,b) :=
  locations w e

theorem verifyG_support (w : W) (e : ℕ) :
    (cleared w).coeff e ≠ 0 ↔ e = w.length ∨ ∃ b, w[e]? = some (true,b) :=
  support w e

theorem verifyG_top (w : W) :
    ∃ r : ℕ, (cleared w).coeff w.length = X^r ∨ (cleared w).coeff w.length = -(X^r) :=
  top w

end PathPeriods.WordCoefficient

namespace PathPeriods.WordDensity

open Polynomial hiding factor
open Word WordCut WordExpansion WordTransfer Poles

theorem verifyG_positive (w : W) {x : ℝ} (h : 0 < x) (h' : x < 1) : 0 < normalized w x :=
  positive w h h'

theorem verifyG_endpoint (b : Bool) (w : W) : 0 < normalized ((false,b)::w) 1 :=
  endpoint b w

end PathPeriods.WordDensity

namespace PathPeriods.WordAtOne

open Word WordCut Polynomial

theorem verifyG_sum (b : Bool) (v : W) :
    (∑ j ∈ cuts ((false,b)::v), (A ((false,b)::v) j).eval 1) = (P 0 v).eval 1 :=
  sum b v

end PathPeriods.WordAtOne

namespace PathPeriods.WordRankCount

open Word WordExtension Polynomial

theorem verifyG_value (w : W) : (P 0 w).eval 1 = (E w : ℂ) :=
  value w

theorem verifyG_positive (w : W) : 0 < E w :=
  positive w

theorem verifyG_entry_sum (w : W) :
    (∑ j ∈ cuts w, (WordExpansion.nextEntry w j).eval 1) = (E w : ℂ) :=
  entry_sum w

theorem verifyG_total (b : Bool) (w : W) :
    (∑ j ∈ cuts ((false,b)::w), (WordCut.A ((false,b)::w) j).eval 1) = (E w : ℂ) :=
  total b w

theorem verifyG_specialize (b : Bool) (w : W) :
    (WordSub.neg 0 ((false,b)::w)).map (evalRingHom (1:ℂ)) =
      C (E w : ℂ) * (1-X)^((cuts w).card-1) :=
  specialize b w

end PathPeriods.WordRankCount

namespace PathPeriods.WordPrefix

open Polynomial Word WordFull WordSub
open scoped Classical

theorem verifyG_zeros (a : ℕ) (u : List Bool) (w : W) {z : ℂ} (hz : z ≠ 0) :
    rootMultiplicity z (P a (block true u ++ w)) = rootMultiplicity z (P (a+u.length) w) :=
  zeros a u w hz

theorem verifyG_sign_word (a : ℕ) (u : List Bool) (w : W) :
    signs a (block true u ++ w) = signs (a+u.length) w :=
  sign_word a u w

theorem verifyG_orders (a : ℕ) (u : List Bool) (w : W) {d : ℕ} (hd : 0 < d) :
    hit a (block true u ++ w) d ↔ hit (a+u.length) w d :=
  orders a u w hd

end PathPeriods.WordPrefix

namespace PathPeriods.WordDescentPoly

open Word WordExtension WordBinomial Polynomial

theorem verifyG_comparison {s : ℕ} (hs : 0 < s) (w : W) :
    (WordLimit.scale s w.length : ℂ) * WordLimit.L s w =
      (-1:ℂ)^w.length * (d w).eval (-(s : ℂ)) :=
  comparison hs w

end PathPeriods.WordDescentPoly
