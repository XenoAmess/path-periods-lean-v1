module

public import PathPeriods.Reverse
public import PathPeriods.ThreeNumerator
public import PathPeriods.IntegerTest

@[expose] public section

noncomputable section

namespace PathPeriods.Word

open Polynomial SingleGaussian Poles
open scoped Classical

/-- A sign (true for plus) and its strictness bit. -/
abbrev W := List (Bool × Bool)

def Fits : W → List ℕ → Prop
  | [], [_] => True
  | (s,b) :: w, x :: y :: ys =>
      (if s then y+b.toNat ≤ x else x+b.toNat ≤ y) ∧ Fits w (y :: ys)
  | _, _ => False

def weak (w : List Bool) : W := w.map (fun s => (s,false))

def prepend (a : ℕ) (w : W) : W := List.replicate a (true,false) ++ w

def labels (w : W) (N : ℕ) :=
  (Count.box N (w.length+1)).filter (fun xs => Fits w xs ∧ xs.sum = N)

def F (a : ℕ) (w : W) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => ((labels (prepend a w) N).card : ℂ))

/-- Complementing a minus edge imposes a plus edge with flipped strictness. -/
def P : ℕ → W → ℂ[X]
  | _, [] => 1
  | a, (true,b)::w => X^((a+1)*b.toNat) * P (a+1) w
  | a, (false,b)::w => G (a+1) (w.length+1) * P 0 w -
      X^((a+1)*(!b).toNat) * P (a+1) w

def size (s : List Bool) (d : ℕ) :=
  ∃ l r : ℕ, l ≤ r ∧ r ≤ s.length ∧
    (l = 0 ∨ s[l-1]? = some false) ∧
    (r = s.length ∨ s[r]? = some true) ∧ r+1-l = d

def D (s : List Bool) : ℕ :=
  One.foldLcm (fun d => decide (size s d)) (s.length+1)

/-- Complementary cut sizes. A plus sign contributes the number of vertices to its right. -/
def cuts : W → Finset ℕ
  | [] => {0}
  | (true,_)::w => insert (w.length+1) (cuts w)
  | (false,_)::w => cuts w

end PathPeriods.Word
