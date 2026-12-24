module

public import PathPeriods.WordLabelling
public import PathPeriods.MajorIndex
public import PathPeriods.TiedWeight
public import PathPeriods.TiedSlice
public import PathPeriods.WordJoin
public import PathPeriods.FixedShuffle
public import PathPeriods.ShuffleSum
public import PathPeriods.WordShuffle
public import PathPeriods.WordPascal

@[expose] public section
noncomputable section

namespace PathPeriods.WordPascal

open Polynomial Word

theorem verifyH_mixed (u : List Bool) : false ∈ u → true ∈ u → 2 ≤ E u :=
  mixed u

end PathPeriods.WordPascal

namespace PathPeriods.MajorIndex

open MajorOrder MajorChain Poles Polynomial
open scoped Classical
variable {V : Type} [Fintype V] {R : V → V → Prop} {ω : V → ℕ} {n : ℕ}

theorem verifyH_formula (hn : Fintype.card V = n+1) (hω : Function.Injective ω)
    (hR : ∀ i, ¬ R i i) :
    IdealCount.F R (mark ω) Finset.univ * (Q ℂ (n+1) : PowerSeries ℂ) =
      (enumerator R ω n : PowerSeries ℂ) :=
  formula hn hω hR

theorem verifyH_degree (R : V → V → Prop) (ω : V → ℕ) (n : ℕ) :
    (enumerator R ω n).natDegree ≤ (n+1).choose 2 :=
  degree R ω n

theorem verifyH_proper (R : V → V → Prop) (ω : V → ℕ) (n : ℕ) :
    (enumerator R ω n).natDegree < (Q ℂ (n+1)).natDegree :=
  proper R ω n

theorem verifyH_value (R : V → V → Prop) (ω : V → ℕ) (n : ℕ) :
    (enumerator R ω n).eval 1 = ((extns R (n+1)).card : ℂ) :=
  value R ω n

end PathPeriods.MajorIndex

namespace PathPeriods.WordLabelling

open Word MajorOrder Reverse WordExtension
open scoped Classical

theorem verifyH_compatible (w : W) (f : Equiv.Perm (V (w.map flip)))
    (hf : f ∈ extensions (w.map flip)) :
    Compatible w (fun i => (f (transport w i)).val) :=
  compatible w f hf

theorem verifyH_exists_labels (w : W) :
    ∃ f : Vertex w ≃ Fin (w.length+1), Compatible w (fun i => (f i).val) :=
  exists_labels w

theorem verifyH_series (w : W) {ω : Vertex w → ℕ} (h : Compatible w ω) :
    F 0 w = IdealCount.F (edge (w.map Prod.fst)) (mark ω) Finset.univ :=
  series w h

theorem verifyH_numerator (w : W) {ω : Vertex w → ℕ} (hi : Function.Injective ω)
    (h : Compatible w ω) :
    P 0 w = MajorIndex.enumerator (edge (w.map Prod.fst)) ω w.length :=
  numerator w hi h

end PathPeriods.WordLabelling

namespace PathPeriods.TiedWeight

open IdealCount
open scoped Classical
variable {V : Type} [Fintype V]
variable {R : V → V → Prop} {σ : V → V → Bool} {N : ℕ} {x : V → ℕ}

theorem verifyH_indicator (x : V → ℕ) (S : Finset (V × V)) :
    (if ∀ e ∈ S, x e.1 ≠ x e.2 then (1:ℂ) else 0) =
      ∑ T ∈ S.powerset, if tie x T then (-1:ℂ)^T.card else 0 :=
  indicator x S

theorem verifyH_count (R : V → V → Prop) (σ : V → V → Bool) (N : ℕ) :
    ((labels R σ Finset.univ N).card : ℂ) =
      ∑ T ∈ (strict R σ).powerset, (-1:ℂ)^T.card *
        ((labels (close R T) weak Finset.univ N).card : ℂ) :=
  count R σ N

theorem verifyH_series (R : V → V → Prop) (σ : V → V → Bool) :
    F R σ Finset.univ = ∑ T ∈ (strict R σ).powerset, PowerSeries.C ((-1:ℂ)^T.card) *
      F (close R T) weak Finset.univ :=
  series R σ

end PathPeriods.TiedWeight

namespace PathPeriods.TiedSlice

open TiedWeight Geometry
open scoped Classical
variable {V : Type} [Fintype V] {R : V → V → Prop} {σ : V → V → Bool}

theorem verifyH_lattice [Nonempty V] (R : V → V → Prop) (N : ℕ) (p : V → ℕ) :
    p ∈ IdealCount.labels R weak Finset.univ N ↔
    ∃ u, Slice R u ∧ ∀ i, (p i : ℝ) = (N : ℝ)*u i :=
  lattice R N p

end PathPeriods.TiedSlice

namespace PathPeriods.FixedShuffle

open Poles ChainAttach MajorIndex MajorOrder SingleGaussian Polynomial
open scoped Classical
variable {V : Type} [Fintype V] {a n : ℕ} {ω : V → ℕ}

theorem verifyH_pinned {e : Fin (n+1) ≃ V} {k : Fin (n+1)}
    {p : Fin (a+n+1) ≃ Fin a ⊕ V} (hp : p ∈ shuffles a e k) :
    (p.symm (.inr (e k))).val = a+k.val :=
  pinned hp

theorem verifyH_fixed (hi : Function.Injective ω) (a : ℕ) (e : Fin (n+1) ≃ V)
    (k : Fin (n+1)) :
    (∑ p ∈ shuffles a e k, (X : ℂ[X]) ^ MajorChain.maj (label a ω) p) =
      X ^ (MajorChain.maj ω e + a*tailCount ω e k) * G a k.val :=
  fixed hi a e k

end PathPeriods.FixedShuffle

namespace PathPeriods.ShuffleSum

open MajorOrder ChainAttach FixedShuffle MajorIndex Polynomial SingleGaussian
open scoped Classical
variable {V : Type} [Fintype V] {a n : ℕ} {ω : V → ℕ} {R : V → V → Prop}

theorem verifyH_expansion (hn : Fintype.card V = n+1) (hi : Function.Injective ω)
    (R : V → V → Prop) (v : V) (a : ℕ) :
    enumerator (attach a v R) (label a ω) (a+n) =
      ∑ e ∈ extns R (n+1), X ^ (MajorChain.maj ω e + a*tailCount ω e (e.symm v)) *
        G a (e.symm v).val :=
  expansion hn hi R v a

theorem verifyH_series (hn : Fintype.card V = n+1) (hi : Function.Injective ω)
    (hR : ∀ i, ¬R i i) (v : V) (a : ℕ) :
    IdealCount.F (attach a v R) (mark (label a ω)) Finset.univ *
      (Poles.Q ℂ (a+n+1) : PowerSeries ℂ) =
      ((∑ e ∈ extns R (n+1), X ^ (MajorChain.maj ω e + a*tailCount ω e (e.symm v)) *
        G a (e.symm v).val : ℂ[X]) : PowerSeries ℂ) :=
  series hn hi hR v a

end PathPeriods.ShuffleSum

namespace PathPeriods.WordJoin

open Word WordLabelling ChainAttach MajorOrder
open scoped Classical
variable {a : ℕ} {w : W} {ω : Vertex w → ℕ}

theorem verifyH_series (h : Compatible w ω) (a : ℕ) :
    F a w = IdealCount.F (attach a 0 (Reverse.edge (w.map Prod.fst)))
      (mark (label a ω)) Finset.univ :=
  series h a

end PathPeriods.WordJoin

namespace PathPeriods.WordShuffle

open Word WordLabelling MajorOrder MajorChain ChainAttach Polynomial SingleGaussian
open scoped Classical

theorem verifyH_faces (w : W) :
    F 0 w = ∑ T ∈ (TiedWeight.strict (Reverse.edge (w.map Prod.fst))
        (WordVector.marks w)).powerset, PowerSeries.C ((-1:ℂ)^T.card) *
      IdealCount.F (TiedWeight.close (Reverse.edge (w.map Prod.fst)) T)
        TiedWeight.weak Finset.univ :=
  faces w

theorem verifyH_clears (w : W) {T : Finset (Vertex w × Vertex w)}
    (hT : T ∈ (TiedWeight.strict (Reverse.edge (w.map Prod.fst))
      (WordVector.marks w)).powerset) {x : Vertex w → ℝ}
    (hx : Geometry.Vertex (TiedWeight.close (Reverse.edge (w.map Prod.fst)) T) x) :
    Geometry.Clears (D (w.map Prod.fst)) x :=
  clears w hT hx

theorem verifyH_expansion (a : ℕ) (w : W) {ω : Vertex w → ℕ} (hi : Function.Injective ω)
    (h : Compatible w ω) :
    P a w = ∑ e ∈ extns (Reverse.edge (w.map Prod.fst)) (w.length+1),
      X ^ (maj ω e + a*tailCount ω e (e.symm 0)) * G a (e.symm 0).val :=
  expansion a w hi h

theorem verifyH_terms (w : W) :
    (extns (Reverse.edge (w.map Prod.fst)) (w.length+1)).card = WordExtension.E w :=
  terms w

theorem verifyH_bounds {V : Type} {n : ℕ} (ω : V → ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) :
    2 * maj ω e ≤ n*(n+1) ∧ tailCount ω e k + k.val ≤ n :=
  bounds ω e k

end PathPeriods.WordShuffle
