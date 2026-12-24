module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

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

namespace PathPeriods.Single

variable {a m r d p j : ℕ}

/-- Move 2(r+1) to the right so that the congruence is valid also at r = 0, 1. -/
def Congruence (r d : ℕ) : Prop :=
  (r + 1) * r ≡ r * d + (r + 1) * 2 [MOD 2 * d]

/-- Arithmetic test for a missing supported order. -/
def Candidate (a m d : ℕ) : Prop :=
  1 < d ∧ a + m + 2 = 2 * d ∧ d ≠ m + 1 ∧ Congruence (m % d) d

/-- This test is decidable by integer arithmetic. -/
instance (a m d : ℕ) : Decidable (Candidate a m d) := by
  unfold Candidate Congruence
  infer_instance

/-- LCM of the supported orders. -/
def D (a m : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (d ≤ a ∨ d ≤ m ∨ a + 2 ≤ d)) (a + m + 1)

/-- LCM after removal of the candidate order. -/
def T (a m : ℕ) : ℕ :=
  One.foldLcm (fun d => decide ((d ≤ a ∨ d ≤ m ∨ a + 2 ≤ d) ∧ ¬Candidate a m d))
    (a + m + 1)

end PathPeriods.Single

namespace PathPeriods.Poles

open Polynomial
variable {K : Type*} [Field K] {d : ℕ} {ζ : K}

/-- One factor of the product Q. -/
def factor (K : Type*) [Field K] (j : ℕ) : K[X] := 1 - X ^ j

/-- The first r factors, indexed from 1. -/
def Q (K : Type*) [Field K] (r : ℕ) : K[X] :=
  ∏ j ∈ Finset.range r, factor K (j + 1)

end PathPeriods.Poles

namespace PathPeriods.SingleGaussian

open Polynomial hiding factor
open Poles
open scoped ComplexConjugate

/-- The Gaussian binomial with rectangle sides given by the two arguments. -/
def G : ℕ → ℕ → ℂ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, m+1 => G a (m+1) + X^(a+1) * G (a+1) m

end PathPeriods.SingleGaussian

namespace PathPeriods.Ramanujan

open scoped ArithmeticFunction.Moebius
open Finset Polynomial

/-- The Ramanujan sum at the difference of two exponents.
The congruence expresses divisibility of the signed difference without truncating it. -/
def value (d r t : ℕ) : ℤ :=
  ∑ f ∈ d.divisors with r ≡ t [MOD f], (f : ℤ) * μ (d / f)

end PathPeriods.Ramanujan

namespace PathPeriods.IntegerTest

open Polynomial Poles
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

open Polynomial hiding factor
open Poles SingleGaussian

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Use the same Pascal recursion over the integers. -/
def GZ : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | u+1, v+1 => GZ u (v+1) + X^(u+1) * GZ (u+1) v

end PathPeriods.ThreeNumerator

namespace PathPeriods.Word

open Polynomial SingleGaussian Poles
open scoped Classical

/-- A sign (true for plus) and its strictness bit. -/
abbrev W := List (Bool × Bool)

/-- Attach false to each sign so every inequality is weak. -/
def weak (w : List Bool) : W := w.map (fun s => (s,false))

/-- Prepend a weak plus chain of the indicated length. -/
def prepend (a : ℕ) (w : W) : W := List.replicate a (true,false) ++ w

/-- Complementing a minus edge imposes a plus edge with flipped strictness. -/
def P : ℕ → W → ℂ[X]
  | _, [] => 1
  | a, (true,b)::w => X^((a+1)*b.toNat) * P (a+1) w
  | a, (false,b)::w => G (a+1) (w.length+1) * P 0 w -
      X^((a+1)*(!b).toNat) * P (a+1) w

/-- An interval of d vertices with no incoming edge exists. -/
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

open Polynomial Word Poles SingleGaussian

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

open Polynomial hiding factor
open Word Poles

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

open Polynomial Poles Word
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

namespace PathPeriods.TripleValue
def fac (x : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (x^(n+1)-1)*fac x n
def g (x i j : Nat) := fac x (i+j) / (fac x i * fac x j)
end PathPeriods.TripleValue

namespace PathPeriods.TripleScreen
def phi (x p e : ℕ) := (x^(p^e)-1) / (x^(p^(e-1))-1)
end PathPeriods.TripleScreen

namespace PathPeriods.LongReversal
open Single

variable {a m d p j : ℕ}

theorem exact_multiple (h : d ∣ m) (hl : 0 < m) (hu : m < 2*d) : m = d := by sorry

theorem cutoff (hm : 3 ≤ m) (ha : 2*m+2 ≤ a) (hp : p.Prime)
    (h : Candidate a m (p^j)) : a = 5*m+4 := by sorry

theorem all_lengths (hm : 3 ≤ m) (ha : 2*m+2 ≤ a) :
    T a m < D a m ↔ a = 5*m+4 ∧ ∃ k : ℕ, 2 ≤ k ∧ m = 3^k-1 := by sorry

theorem ratio (hm : 3 ≤ m) (ha : 2*m+2 ≤ a) (h : T a m < D a m) :
    D a m = 3*T a m := by sorry

theorem scan (hm : 3 ≤ m) (hu : m ≤ 36) (ha : 2*m+2 ≤ a) :
    T a m < D a m ↔ (m = 8 ∧ a = 44) ∨ (m = 26 ∧ a = 134) := by sorry

end PathPeriods.LongReversal
namespace PathPeriods.PoleOutput
open Polynomial Word Poles SingleGaussian

def last : W := [(false,false)]

theorem cancel (a : ℕ) : P a last * Poles.factor ℂ 1 = Poles.factor ℂ (a+1) := by sorry

def den (a : ℕ) := Q ℂ a * Poles.factor ℂ 1 * Poles.factor ℂ (a+2)

theorem expansion (a : ℕ) : P a last * den a = 1 * Q ℂ (a+last.length+1) := by sorry

theorem all_orders {a d : ℕ} (hd : 0 < d) (ha : d ≤ a) : WordFull.hit a last d := by sorry

/-- Any list containing each pole order has exponentially many entries on
a family of inputs whose binary prefix lengths are k+1 bits. -/
theorem exponential (k : ℕ) (l : List ℕ) (h : ∀ d, WordFull.hit (2^k) last d → d ∈ l) :
    Nat.log 2 (2^k) + 1 = k+1 ∧ 2^k ≤ l.length := by sorry

end PathPeriods.PoleOutput
namespace PathPeriods.SieveFallback
open Polynomial TripleValue TripleScreen Word WordFull
open scoped Classical

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def orders : List (ℕ × ℕ) :=
  [(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,1),
    (3,2),(3,3),(3,4),(3,5),(5,1),(5,2),(5,3),(7,1),(7,2),
    (7,3),(11,1),(11,2),(13,1),(13,2),(17,1),(17,2),(19,1),(23,1),
    (29,1),(31,1),(37,1),(41,1),(43,1),(47,1),(53,1),(59,1),(61,1),
    (67,1),(71,1),(73,1),(79,1),(83,1),(89,1),(97,1),(101,1),(103,1),
    (107,1),(109,1),(113,1),(127,1),(131,1),(137,1),(139,1),(149,1),(151,1),
    (157,1),(163,1),(167,1),(173,1),(179,1),(181,1),(191,1),(193,1),(197,1),
    (199,1),(211,1),(223,1),(227,1),(229,1),(233,1),(239,1),(241,1),(251,1),
    (257,1),(263,1),(269,1),(271,1),(277,1),(281,1),(283,1),(293,1),(307,1),
    (311,1),(313,1),(317,1),(331,1),(337,1),(347,1),(349,1),(353,1)]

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

def val : ℕ → List Bool → ℕ
  | _,[] => 1
  | a,true::w => val (a+1) w
  | a,false::w => g 2 (a+1) (w.length+1)*val 0 w - 2^(a+1)*val (a+1) w

def probe (n v p e : ℕ) :=
  let d := p^e
  if d ≤ n ∧ v % ((phi 2 p e)^(n/d)) ≠ 0 then d else 1

def lower (n v : ℕ) :=
  orders.foldl (fun k t => Nat.lcm k (probe n v t.1 t.2)) 1

def side (A : ℕ) (a : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k prev => (A % (k+1) == 0) && prev) a

def suff (n A : ℕ) : List Bool → Bool
  | [] => A % n == 0
  | false::w => suff n A w
  | true::w => (A % (n-(w.length+1)) == 0) && suff n A w

def checked (a : ℕ) (w : List Bool) :=
  let n := a+w.length+1
  let A := lower n (val a w)
  decide (w.length+1 < a) && side A a && suff n A w

theorem phi_two (p e : ℕ) (hp : Nat.Prime p) (he : 0 < e) :
    ((phi 2 p e : ℕ):ℤ) = (cyclotomic (p^e) ℤ).eval 2 := by sorry

theorem actual (a : ℕ) (w : List Bool) :
    (WordPoly.PZ a (Word.weak w)).eval (2:ℤ) = (val a w:ℤ) := by sorry

theorem probe_dvd (a : ℕ) (s : List Bool) (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    probe (a+s.length+1) (val a s) p e ∣ T a (Word.weak s) := by sorry

theorem primes : orders.all (fun t => decide (t.1.Prime ∧ 0 < t.2)) = true := by sorry

theorem bound (a : ℕ) (s : List Bool) :
    lower (a+s.length+1) (val a s) ∣ T a (Word.weak s) := by sorry

theorem cover_prefix {A a : ℕ} (h : side A a) (d : ℕ) (hd : 0 < d) (ha : d ≤ a) : d ∣ A := by sorry

theorem cuts_dvd {A n : ℕ} {s : List Bool} (h : suff n A s) (j : ℕ)
    (hj : j ∈ cuts (Word.weak s)) : n-j ∣ A := by sorry

theorem sound {a : ℕ} {s : List Bool} (h : checked a s) :
    T a (Word.weak s) = Word.D (signs a (Word.weak s)) := by sorry

theorem kernel : samples.all (fun t => checked t.1 t.2) = true := by sorry

theorem fallback (a : ℕ) (s : List Bool) (h : (a,s) ∈ samples) :
    T a (Word.weak s) = Word.D (signs a (Word.weak s)) := by sorry

end PathPeriods.SieveFallback
