module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section

namespace PathPeriods.One

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Lcm of the selected positive orders up to the inclusive bound. -/
def foldLcm (f : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => if f (n + 1) then Nat.lcm (foldLcm f n) (n + 1) else foldLcm f n

end PathPeriods.One

namespace PathPeriods.Ramanujan

open scoped ArithmeticFunction.Moebius
open Finset Polynomial

/-- The Ramanujan sum at the difference of two exponents.
The congruence expresses divisibility of the signed difference without truncating it. -/
def value (d r t : ℕ) : ℤ :=
  ∑ f ∈ d.divisors with r ≡ t [MOD f], (f : ℤ) * μ (d / f)

end PathPeriods.Ramanujan

namespace PathPeriods.IntegerTest

open Polynomial
variable {ι : Type*} (s : Finset ι) (w : ι → ℤ) (e : ι → ℕ)

/-- Fold an Euler moment by the residues of its exponents. -/
def moment (d k r : ℕ) : ℤ :=
  ∑ i ∈ s with e i % d = r, w i * (e i : ℤ)^k

/-- An integer quadratic form. Only the proof uses complex roots. -/
def energy (d k : ℕ) : ℤ :=
  ∑ r ∈ Finset.range d, ∑ t ∈ Finset.range d,
    moment s w e d k r * moment s w e d k t * Ramanujan.value d r t

end PathPeriods.IntegerTest

namespace PathPeriods.ThreeNumerator

open Polynomial

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Use the same Pascal recursion over the integers. -/
def GZ : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | u+1, v+1 => GZ u (v+1) + X^(u+1) * GZ (u+1) v

end PathPeriods.ThreeNumerator

namespace PathPeriods.Word

open Polynomial
open scoped Classical

/-- A sign (true for plus) and its strictness bit. -/
abbrev W := List (Bool × Bool)

/-- Attach false to each sign so every inequality is weak. -/
def weak (w : List Bool) : W := w.map (fun s => (s,false))

/-- Prepend a weak plus chain of the indicated length. -/
def prepend (a : ℕ) (w : W) : W := List.replicate a (true,false) ++ w

/-- Complementing a minus edge imposes a plus edge with flipped strictness. -/

def size (s : List Bool) (d : ℕ) :=
  ∃ l r : ℕ, l ≤ r ∧ r ≤ s.length ∧
    (l = 0 ∨ s[l-1]? = some false) ∧
    (r = s.length ∨ s[r]? = some true) ∧ r+1-l = d

/-- Least common multiple of the connected ideal sizes. -/
def D (s : List Bool) : ℕ :=
  One.foldLcm (fun d => decide (size s d)) (s.length+1)

/-- Complementary cut sizes. A plus sign contributes the number of vertices to its right. -/
def cuts : W → Finset ℕ
  | [] => {0}
  | (true,_)::w => insert (w.length+1) (cuts w)
  | (false,_)::w => cuts w

end PathPeriods.Word

namespace PathPeriods.WordPoly

open Polynomial Word

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- The complementary-edge recursion over the integers. -/
def PZ : ℕ → W → ℤ[X]
  | _, [] => 1
  | a, (true,b)::w => X^((a+1)*b.toNat) * PZ (a+1) w
  | a, (false,b)::w => ThreeNumerator.GZ (a+1) (w.length+1) * PZ 0 w -
      X^((a+1)*(!b).toNat) * PZ (a+1) w

end PathPeriods.WordPoly

namespace PathPeriods.WordMoments

open Polynomial
open Word

/-- The signed suffix over the integers, including the strictness shifts. -/
def BZ : W → ℕ → ℤ[X]
  | [], _ => 1
  | (true,b)::w, j =>
      if j = w.length+1 then WordPoly.PZ 0 w
      else -(X^((w.length+1-j)*(!b).toNat) * BZ w j)
  | (false,b)::w, j => X^((w.length+1-j)*b.toNat) * BZ w j

/-- Clear all complementary cuts except the chosen cut in each summand. -/
def HZ (w : W) (n : ℕ) : ℤ[X] :=
  ∑ j ∈ cuts w, ThreeNumerator.GZ (w.length-j) j * BZ w j *
    ∏ i ∈ (cuts w).erase j, (1 - X^(n-i))

/-- Each complementary cut contributes a simple zero just when its exponent
is divisible by the order of the primitive root. -/
def order (a : ℕ) (w : W) (d : ℕ) :=
  a/d + w.length/d + ((cuts w).filter (fun j => d ∣ a+w.length+1-j)).card

end PathPeriods.WordMoments

namespace PathPeriods.WordFull

open Polynomial Word
open scoped Classical

/-- Erase the strictness bits after extending the path. -/
def signs (a : ℕ) (w : W) := (prepend a w).map Prod.fst

/-- A folded Euler moment has positive energy before the denominator order is exhausted. -/
def hit (a : ℕ) (w : W) (d : ℕ) : Prop :=
  ∃ k < min (WordMoments.order a w d) (WordMoments.HZ w (a+w.length+1)).support.card,
    0 < IntegerTest.energy (WordMoments.HZ w (a+w.length+1)).support
      (WordMoments.HZ w (a+w.length+1)).coeff id d k

/-- Least common multiple of the positive orders detected by the energy test. -/
def T (a : ℕ) (w : W) := One.foldLcm (fun d => decide (hit a w d)) (a+w.length+1)

end PathPeriods.WordFull

namespace PathPeriods.Inversions

/-- Positions occupied by plus signs. -/
def plus : List Bool → List Nat
  | [] => []
  | true :: v => 0 :: (plus v).map Nat.succ
  | false :: v => (plus v).map Nat.succ

/-- Shift both positions by one to allow for a new initial sign. -/
def step (p : Nat × Nat) := (p.1 + 1, p.2 + 1)

/-- Pair the initial position with the successor of j. -/
def first (j : Nat) := (0, j+1)

/-- Each pair consists of a minus position and a strictly later plus position. -/
def pairs : List Bool → List (Nat × Nat)
  | [] => []
  | true :: v => (pairs v).map step
  | false :: v => (plus v).map first ++ (pairs v).map step

/-- Number of ordered minus-before-plus pairs. -/
def I (w : List Bool) : Nat := (pairs w).length

end PathPeriods.Inversions

namespace PathPeriods.SieveFallback

def samples : List (ℕ × List Bool) :=
  [(137,[false,false,false,false,false,false,false,true,true,true,true]),
    (91,[false,true,false,true,true,false,false,false,false,true,false,false,false,false,true,false]),
    (219,[false,true,false,false,false,false,true,true,true,false,false,true,false,true,false,false]),
    (124,[false,false,false,false,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false]),
    (318,[false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false]),
    (20,[false,true,true,true,true,true]),
    (14,[false,true,true,true,false,false]),
    (14,[false,true,false,true,false,false]),
    (32,[false,true,true,true,true,true,true,true,true,true]),
    (26,[false,true,true,true,true,true,true,true,false,false]),
    (29,[false,true,true,true,true,true,true,true,true,true,true,true,true]),
    (38,[false,true,true,true,true,true,true,true,true,true,true,true,false,false]),
    (53,[false,false,true,false,false,false,false,true,false,true,false,true,false,true,false,false]),
    (56,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (50,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false]),
    (53,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (68,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (65,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (80,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (74,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false]),
    (77,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (92,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (86,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false]),
    (89,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true])]

end PathPeriods.SieveFallback

namespace PathPeriods.SearchIndex
open Finset
open scoped Classical

def jumps : Bool → List Bool → Finset ℕ
  | _, [] => ∅
  | b, c::s => if c=b then jumps c s else insert s.length (jumps c s)

def runs : Bool → List Bool → ℕ
  | _, [] => 1
  | b, c::s => runs c s + if c=b then 0 else 1

def decode : ℕ → Bool → Finset ℕ → List Bool
  | 0,_,_ => []
  | n+1,b,A =>
    let c := if n ∈ A then !b else b
    c :: decode n c (A.erase n)

def choices (m : ℕ) : Finset (Finset ℕ) :=
  if m ≤ 16 then (range (m-1)).powerset
  else (range 3).biUnion fun j => powersetCard j (range (m-1))

def raw (m : ℕ) := (choices m).image (decode (m-1) false)

def skip (m : ℕ) := true :: List.replicate (m-2) false

def tails (m : ℕ) := (raw m).erase (skip m)

def band (m : ℕ) := (Icc (2*m+2) (14*m)) ×ˢ (tails m)

def domain := (range 34).biUnion fun i => band (i+3)

def eligible (a : ℕ) (v : List Bool) :=
  let m := v.length+1
  3 ≤ m ∧ m ≤ 36 ∧ 2*m+2 ≤ a ∧ a ≤ 14*m ∧
  (m ≤ 16 ∨ runs false v ≤ 3) ∧ Inversions.I (false::v) ≠ 1

end PathPeriods.SearchIndex

namespace PathPeriods.SearchRegion
open Word WordFull Polynomial Finset SearchIndex
open scoped Classical

def mono (m : ℕ) := List.replicate (m-1) true

def singles (m : ℕ) := Icc (2*m+2) (14*m) ×ˢ ({mono m} : Finset (List Bool))

def oneMinus := (range 34).biUnion fun i => singles (i+3)

def extras := ((SieveFallback.samples.map (fun p => (p.1,p.2.tail))).filter
  (fun p => p.2 != mono (p.2.length+1))).toFinset

def remaining := domain \ (oneMinus ∪ extras)

def loses (a : ℕ) (v : List Bool) :=
  T a (Word.weak (false::v)) < Word.D (signs a (Word.weak (false::v)))

def listed (a : ℕ) (v : List Bool) :=
  (a = 44 ∧ v = List.replicate 7 true) ∨ (a = 134 ∧ v = List.replicate 25 true)

def oldSingles := ((SieveFallback.samples.map (fun p => (p.1,p.2.tail))).filter
  (fun p => p.2 == mono (p.2.length+1))).toFinset

theorem verifyS_partition :
    domain.card = 14184328 ∧
    (∀ a v, (a,v) ∈ domain ↔ eligible a v) ∧
    oneMinus.card = 7922 ∧ extras.card = 13 ∧ remaining.card = 14176393 ∧
    (∀ a v, listed a v → eligible a v ∧ loses a v) ∧
    ((∀ a v, eligible a v → (loses a v ↔ listed a v)) ↔
      ∀ a v, (a,v) ∈ remaining → T a (Word.weak (false::v)) =
        Word.D (signs a (Word.weak (false::v)))) := by sorry

theorem verifyS_overlap :
    oldSingles.card = 11 ∧ oldSingles ⊆ oneMinus ∧
    (SieveFallback.samples.map (fun p => (p.1,p.2.tail))).toFinset = oldSingles ∪ extras ∧
    Disjoint oneMinus extras := by sorry

theorem verifyS_known :
    ∀ a v, (a,v) ∈ oneMinus ∪ extras → eligible a v ∧ (loses a v ↔ listed a v) := by sorry

end PathPeriods.SearchRegion
