module

public import PathPeriods.WordTorsion
public import PathPeriods.TorsionCurve
public import PathPeriods.WordAtoms
public import PathPeriods.WordMass
public import PathPeriods.Reverse
public import PathPeriods.WordSpan
public import PathPeriods.WordExpansion
public import PathPeriods.WordInitial
public import PathPeriods.WordAtOne

@[expose] public section
noncomputable section

namespace PathPeriods.Reverse

open Fibres Geometry Quasi
open scoped Classical

theorem verifyC_flip_involutive (ss : List Bool) : flip (flip ss) = ss :=
  flip_involutive ss

theorem verifyC_flip_prepend (a : ℕ) (ss : List Bool) :
    flip (List.replicate a true ++ ss) = flip ss ++ List.replicate a false :=
  flip_prepend a ss

theorem verifyC_counts_eq (ss : List Bool) : counts (flip ss) = counts ss :=
  counts_eq ss

theorem verifyC_period_iff (ss : List Bool) (t : ℕ) :
    HasPeriod (counts (flip ss)) t ↔ HasPeriod (counts ss) t :=
  period_iff ss t

theorem verifyC_clears_iff (ss : List Bool) (d : ℕ) :
    ClearsAll (flip ss) d ↔ ClearsAll ss d :=
  clears_iff ss d

end PathPeriods.Reverse

namespace PathPeriods.WordExpansion

open Polynomial hiding factor
open Poles Word WordCut SingleGaussian

theorem verifyC_expand (a : ℕ) (w : Word.W) :
    Word.P a w * WordCut.den a w = WordCut.H w (a+w.length+1) * Poles.Q ℂ (a+w.length+1) :=
  expand a w

theorem verifyC_entry_eq (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    nextEntry w j * factor ℂ (w.length+1-j) = A w j * factor ℂ (w.length+1) :=
  entry_eq w hj

theorem verifyC_entry_shift (w : W) (b : Bool) {j : ℕ} (hj : j ∈ cuts w) :
    A ((false,b)::w) j = X^((w.length+1-j)*b.toNat) * nextEntry w j ∧
    A ((true,b)::w) j = -(X^((w.length+1-j)*(!b).toNat) * nextEntry w j) :=
  entry_shift w b hj

theorem verifyC_entry_constant (w : W) (b : Bool) :
    A ((true,b)::w) (w.length+1) = ∑ j ∈ cuts w, nextEntry w j :=
  entry_constant w b

end PathPeriods.WordExpansion

namespace PathPeriods.WordAtOne

open Word WordCut Polynomial

theorem verifyC_eval (b : Bool) (v : W) :
    (WordSub.neg 0 ((false,b)::v)).map (Polynomial.evalRingHom (1:ℂ)) =
      C ((P 0 v).eval 1) * (1-X)^((cuts v).card-1) :=
  eval b v

end PathPeriods.WordAtOne

namespace PathPeriods.WordTorsion

open Polynomial Word WordCut WordSub

theorem verifyC_nonvertical (b : Bool) (v : W) (i j : ℤ) (hj : j ≠ 0)
    {ω : ℂ} (hω : ω ≠ 0)
    (h : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 → x^i*y^j = ω → value ((false,b)::v) x y = 0) :
    j.natAbs = 1 ∧ ω = 1 :=
  nonvertical b v i j hj hω h

theorem verifyC_vertical_formula (w : W) (x : ℂ) :
    value w x 1 = (A w 0).eval x * ∏ i ∈ (cuts w).erase 0, (1 - (x^i)⁻¹) :=
  vertical_formula w x

theorem verifyC_vertical (w : W) {d : ℕ} (hd : 0 < d) {x : ℂ} (hx : IsPrimitiveRoot x d)
    (h : ∀ y : ℂ, y ≠ 0 → value w x y = 0) : d ≤ w.length :=
  vertical w hd hx h

end PathPeriods.WordTorsion

namespace PathPeriods.WordTorsion

open Polynomial Word

theorem verifyC_finite (b : Bool) (v : W) : (points ((false,b)::v)).Finite :=
  finite b v

end PathPeriods.WordTorsion

namespace PathPeriods.WordAtoms

open Word Polynomial SingleGaussian

theorem verifyC_bounds {w : W} {t : Term} (h : t ∈ terms w) :
    2*t.b ≤ w.length*(w.length+1) ∧ t.s+t.k ≤ w.length :=
  bounds h

theorem verifyC_mono (e : Bool × Bool) (w : W) : (terms w).length ≤ (terms (e::w)).length :=
  mono e w

theorem verifyC_pos (w : W) : 0 < (terms w).length :=
  pos w

theorem verifyC_expansion (a : ℕ) (w : W) :
    P a w = ((terms w).map (fun t => (X : ℂ[X])^(t.b + a*t.s) * G a t.k)).sum :=
  expansion a w

end PathPeriods.WordAtoms

namespace PathPeriods.WordMass

open Word WordAtoms SingleGaussian Polynomial

theorem verifyC_grow_le (e : Bool × Bool) (w : W) : sizeW w ≤ sizeW (e::w) :=
  grow_le e w

end PathPeriods.WordMass

namespace PathPeriods.WordSpan

open Polynomial hiding factor
open Word WordCut WordSub SingleGaussian Poles WordExpansion

theorem verifyC_coeff_bound (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    2*(WordCut.A w j).natDegree ≤ w.length*(w.length+1) :=
  coeff_bound w hj

theorem verifyC_bound (b : Bool) (v : W) (j : ℕ) :
    ((WordSub.neg 0 ((false,b)::v)).coeff j).natDegree ≤ (v.length+1)^2 :=
  bound b v j

end PathPeriods.WordSpan

namespace PathPeriods.WordInitial

open Word Inversions Polynomial

theorem verifyC_number (w : W) : (cuts w).card = (w.map Prod.fst).count true + 1 :=
  number w

theorem verifyC_initial (a : ℕ) (w : W) (r : ℕ) :
    (0,r) ∈ intervals ((prepend a w).map Prod.fst) ↔
    (0 < r ∧ r ≤ a) ∨ ∃ j ∈ cuts w, r+j = a+w.length+1 :=
  initial a w r

theorem verifyC_other (a : ℕ) (w : W) {l r : ℕ} (hl : 0 < l)
    (h : (l,r) ∈ intervals ((prepend a w).map Prod.fst)) :
    r-l ≤ w.length :=
  other a w hl h

theorem verifyC_specialize (b : Bool) (w : W) :
    (WordSub.neg 0 ((false,b)::w)).map (evalRingHom (1:ℂ)) =
      C (WordExtension.E w : ℂ) * (1-X)^((w.map Prod.fst).count true) :=
  specialize b w

end PathPeriods.WordInitial
