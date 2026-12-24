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

namespace PathPeriods.Fibres


/-- Fibres.word -/
def word (a b c : Nat) : List Bool :=
  List.replicate a true ++ (List.replicate b false ++ List.replicate c true)

end PathPeriods.Fibres

namespace PathPeriods.One


-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Lcm of the selected positive orders up to the inclusive bound. -/
def foldLcm (f : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => if f (n + 1) then Nat.lcm (foldLcm f n) (n + 1) else foldLcm f n

end PathPeriods.One

namespace PathPeriods.Poles

open Polynomial
variable {K : Type*} [Field K] {d : ℕ} {ζ : K}

/-- One factor of the product Q. -/
def factor (K : Type*) [Field K] (j : ℕ) : K[X] := 1 - X ^ j

/-- The first r factors, indexed from 1. -/
def Q (K : Type*) [Field K] (r : ℕ) : K[X] :=
  ∏ j ∈ Finset.range r, factor K (j + 1)

end PathPeriods.Poles

namespace PathPeriods.Reverse

open Fibres
open scoped Classical

/-- Change every direction, keeping the order of the edges fixed. -/
def dual (ss : List Bool) := ss.map Bool.not

/-- Change the order of the vertices, hence also the reading of every sign. -/
def flip (ss : List Bool) := dual ss.reverse

end PathPeriods.Reverse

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

/-- Denominator multiplicity for J = [0,c]. -/
def order (a m n c d : ℕ) := a / d + m / d + (n / d - (n - (c+1)) / d)

/-- IntegerTest.witness -/
def witness (a m n c d : ℕ) : Prop :=
  ∃ k < min (order a m n c d) s.card, 0 < energy s w e d k

/-- IntegerTest.instDecidableWitness -/
instance (a m n c d : ℕ) : Decidable (witness s w e a m n c d) := by
  unfold witness
  infer_instance

/-- IntegerTest.period -/
def period (a m n c : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (witness s w e a m n c d)) n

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

/-- ThreeNumerator.HZ -/
def HZ (a b c : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (c+1),
    (-1 : ℤ[X])^k * X^(k*(k+1)/2) * GZ (c-k) (b+k) *
      ∏ i ∈ (Finset.range (c+1)).erase k, (1 - X^(a+b+1+i))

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

/-- A folded Euler moment has positive energy before the denominator order is exhausted. -/
def hit (a : ℕ) (w : W) (d : ℕ) : Prop :=
  ∃ k < min (WordMoments.order a w d) (WordMoments.HZ w (a+w.length+1)).support.card,
    0 < IntegerTest.energy (WordMoments.HZ w (a+w.length+1)).support
      (WordMoments.HZ w (a+w.length+1)).coeff id d k

/-- Least common multiple of the positive orders detected by the energy test. -/
def T (a : ℕ) (w : W) := One.foldLcm (fun d => decide (hit a w d)) (a+w.length+1)

end PathPeriods.WordFull

namespace PathPeriods.ThreeFull

open Polynomial hiding factor
open Fibres ThreeNumerator Poles

/-- The period uses integer moments of the collected, specialized numerator. -/
def T (a b c : ℕ) : ℕ :=
  IntegerTest.period (HZ a b c).support (HZ a b c).coeff id a (b+c) (a+(b+c)+1) c

/-- Least common multiple of the connected ideal sizes. -/
def D (a b c : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (d ≤ max a (b+c) ∨ a+b+1 ≤ d)) (a+b+c+1)

end PathPeriods.ThreeFull

namespace PathPeriods.ScanCounts
def addUp (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + f i) n
end PathPeriods.ScanCounts

namespace PathPeriods.TripleValue
open Polynomial Word WordPoly SingleGaussian Poles Fibres
open scoped Classical

def poly (a b c : ℕ) := PZ 0 (weak (word a b c))

theorem as_sum (w : W) :
    ∃ (ι : Type) (s : Finset ι) (f : ι → ℕ),
      s.card ≤ (w.length+1).factorial ∧ PZ 0 w = ∑ i ∈ s, X ^ f i := by sorry

theorem coeff_bound (a b c i : ℕ) :
    ((poly a b c).coeff i).natAbs ≤ (a+b+c+1).factorial := by sorry

theorem eval_nonneg (a b c x : ℕ) : 0 ≤ (poly a b c).eval (x:ℤ) := by sorry

theorem leading (a j : ℕ) (w : W) : PZ j (prepend a w) = PZ (j+a) w := by sorry

theorem tail (a b c : ℕ) :
    poly a b c = PZ a (weak (List.replicate b false ++ List.replicate c true)) := by sorry

theorem start (a c : ℕ) : poly a 0 c = 1 := by sorry

theorem step (a b c : ℕ) :
    poly a (b+1) c = ThreeNumerator.GZ (a+1) (b+c+1) * poly 0 b c -
      X^(a+1) * poly (a+1) b c := by sorry

def fac (x : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (x^(n+1)-1)*fac x n

def g (x i j : Nat) := fac x (i+j) / (fac x i * fac x j)

def num (x c : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | b+1,a => g x (a+1) (b+c+1)*num x c b 0 - x^(a+1)*num x c b (a+1)

theorem fac_pos {x : ℕ} (hx : 1 < x) (n : ℕ) : 0 < fac x n := by sorry

theorem fac_eq {x : ℕ} (hx : 1 < x) (n : ℕ) :
    (Q ℂ n).eval (x:ℂ) = (-1)^n * (fac x n : ℂ) := by sorry

theorem gaussian {x : ℕ} (hx : 1 < x) (i j : ℕ) :
    (ThreeNumerator.GZ i j).eval (x:ℤ) = (g x i j : ℤ) := by sorry

theorem value {x : ℕ} (hx : 1 < x) (a b c : ℕ) :
    (poly a b c).eval (x:ℤ) = (num x c b a : ℤ) := by sorry

end PathPeriods.TripleValue
namespace PathPeriods.TripleScreen
open Polynomial TripleValue Fibres Word
open WordFull (T)

theorem length (a b c : ℕ) : 0 + (weak (word a b c)).length + 1 = a+b+c+1 := by sorry

theorem same (a b c : ℕ) : T 0 (weak (word a b c)) = ThreeFull.T a b c := by sorry

theorem multiple {d : ℕ} {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (k : ℕ) (f : ℤ[X]) (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (hm : k ≤ rootMultiplicity z (f.map (Int.castRingHom ℂ))) :
    cyclotomic d ℤ ^ k ∣ f := by sorry

theorem test_dvd (a b c d : ℕ) (hd : 0 < d)
    (hne : ¬ ((cyclotomic d ℤ).eval 5)^((a+b+c+1)/d) ∣ (num 5 c b a:ℤ)) :
    d ∣ ThreeFull.T a b c := by sorry

def phi (x p e : ℕ) := (x^(p^e)-1) / (x^(p^(e-1))-1)

theorem phi_eval (p e : ℕ) (hp : Nat.Prime p) (he : 0 < e) :
    ((phi 5 p e : ℕ):ℤ) = (cyclotomic (p^e) ℤ).eval 5 := by sorry

def powers : List (ℕ × ℕ) :=
  [(2,1),(3,1),(2,2),(5,1),(7,1),(2,3),(3,2),(11,1),(13,1),(2,4),(17,1),(19,1)]

def test (n v p e : ℕ) : ℕ :=
  let d := p^e
  if d ≤ n ∧ v % ((phi 5 p e)^(n/d)) ≠ 0 then d else 1

def L (n v : ℕ) := powers.foldl (fun k t => Nat.lcm k (test n v t.1 t.2)) 1

theorem bound (a b c : ℕ) : L (a+b+c+1) (num 5 c b a) ∣ ThreeFull.T a b c := by sorry

end PathPeriods.TripleScreen
namespace PathPeriods.TripleDigits
open Polynomial TripleValue

def base : ℕ := 2^128

/-- Signed coefficients of absolute value below B are detected by one
evaluation at B when comparing a difference with zero. -/
theorem unique {B : ℕ} (hB : 0 < B) (f : ℤ[X]) (hf : ∀ i, (f.coeff i).natAbs < B)
    (he : f.eval (B:ℤ) = 0) : f = 0 := by sorry

def encode : List ℤ → ℤ[X]
  | [] => 0
  | i::l => C i + X * encode l

def read : List ℤ → ℤ
  | [] => 0
  | i::l => i + (base:ℤ) * read l

def block (r : ℕ) : ℕ → ℤ[X]
  | 0 => 0
  | p+1 => block r p + X^(r*p)

def scale (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => scale r p + base^(r*p)

theorem eval_encode (l : List ℤ) : (encode l).eval (base:ℤ) = read l := by sorry

theorem eval_block (r p : ℕ) : (block r p).eval (base:ℤ) = (scale r p:ℤ) := by sorry

def small (l : List ℤ) := l.all (fun t => decide (t.natAbs ≤ 2^96))

theorem bounds (l : List ℤ) (h : small l) (j : ℕ) :
    ((encode l).coeff j).natAbs ≤ 2^96 := by sorry

theorem bounded (g : ℤ[X]) (M : ℕ) (hg : ∀ j, (g.coeff j).natAbs ≤ M) (r p j : ℕ) :
    ((block r p * g).coeff j).natAbs ≤ p*M := by sorry

def divisor (n p k : ℕ) : ℤ[X] :=
  block (p^k) p * (if 2*p^(k+1) ≤ n then block (2*p^k) p else 1)

def factor (n p k : ℕ) : ℕ :=
  scale (p^k) p * (if 2*p^(k+1) ≤ n then scale (2*p^k) p else 1)

theorem certify {a b c p k : ℕ} {l : List ℤ}
    (hn : a+b+c+1 ≤ 22) (hp : p ≤ 22) (hl : small l)
    (he : (num base c b a:ℤ) = (factor (a+b+c+1) p k : ℤ) * read l) :
    divisor (a+b+c+1) p k ∣ poly a b c := by sorry

end PathPeriods.TripleDigits
namespace PathPeriods.TripleLoss
open Polynomial TripleValue TripleDigits TripleScreen Word Fibres
open scoped Classical

theorem root (p k t : ℕ) (hp : p.Prime) {z : ℂ}
    (hz : IsPrimitiveRoot (z^t) (p^(k+1))) :
    (block (t*p^k) p |>.map (Int.castRingHom ℂ)).IsRoot z := by sorry

/-- If q divides d, the only possibilities are q and 2q. The second factor
supplies a second zero at primitive q-th roots and a first at order 2q. -/
theorem vanish {p k d n : ℕ} (hp : p.Prime) (hd : 0 < d) (hle : d ≤ n)
    (hm : p^(k+1) ∣ d) (hn : n < 3*p^(k+1)) (hc : n < 2*p^(k+1) ∨ Nat.Coprime 2 (p^(k+1)))
    {z : ℂ} (hz : IsPrimitiveRoot z d) (f : ℤ[X])
    (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hv : divisor n p k ∣ f) :
    n/d ≤ rootMultiplicity z (f.map (Int.castRingHom ℂ)) := by sorry

theorem collapse {a b c p k : ℕ} (hb : 1 ≤ b) (hp : p.Prime)
    (hm : p^(k+1) ∣ ThreeFull.D a b c)
    (hn : a+b+c+1 < 3*p^(k+1)) (hc : a+b+c+1 < 2*p^(k+1) ∨ Nat.Coprime 2 (p^(k+1)))
    (hv : divisor (a+b+c+1) p k ∣ poly a b c) :
    ThreeFull.T a b c < ThreeFull.D a b c := by sorry

end PathPeriods.TripleLoss
namespace PathPeriods.TripleCensus
open TripleValue TripleDigits TripleScreen ThreeFull ScanCounts

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

/-- Exponents here are one less than the prime-power exponents.
Every entry is checked. An absent or false certificate cannot lower the total. -/
def witness (a b c : ℕ) : ℕ × ℕ × List ℤ :=
  if (a == 1 && b == 2 && c == 2) then
    (2,1,[1,1,1,2,3,2,1,1,1])
  else
  if (a == 4 && b == 1 && c == 1) then
    (2,1,[1,1,1,1,2,1,1,1,1])
  else
  if (a == 5 && b == 1 && c == 1) then
    (3,0,[1,0,0,1,0,0,1])
  else
  if (a == 2 && b == 4 && c == 1) then
    (3,0,[1,0,1,2,1,1,2,1,1,1])
  else
  if (a == 6 && b == 1 && c == 1) then
    (5,0,[1,0,1,0,1,1,1,0,1,0,1])
  else
  if (a == 1 && b == 1 && c == 6) then
    (5,0,[1,0,0,1,1,1,1,0,1,0,1])
  else
  if (a == 1 && b == 6 && c == 1) then
    (5,0,[1,0,1,1,1,2,1,1,1,1,1])
  else
  if (a == 1 && b == 4 && c == 4) then
    (2,2,[1,1,2,4,6,9,12,14,17,19,22,24,25,24,22,19,17,14,12,9,6,4,2,1,1])
  else
  if (a == 3 && b == 2 && c == 6) then
    (2,2,[1,1,3,5,7,11,16,21,29,36,44,52,60,67,75,80,85,86,86,83,79,73,67,59,51,42,34,26,20,14,10,7,4,2,1])
  else
  if (a == 2 && b == 3 && c == 6) then
    (3,1,[1,1,3,4,8,10,16,20,28,33,41,47,56,62,69,72,76,75,75,70,68,62,57,48,41,33,26,20,14,11,7,5,2,1])
  else
  if (a == 3 && b == 4 && c == 4) then
    (2,2,[1,1,3,6,10,17,26,36,52,68,89,113,138,164,191,214,238,256,272,281,285,281,272,256,238,214,191,164,138,113,89,68,52,36,26,17,10,6,3,1,1])
  else
  if (a == 2 && b == 6 && c == 3) then
    (3,1,[1,1,3,4,9,12,19,23,32,39,50,58,69,76,85,88,93,92,94,89,86,77,70,59,50,40,32,25,18,13,8,5,2,1])
  else
  if (a == 10 && b == 1 && c == 1) then
    (7,0,[1,0,1,0,1,0,1,1,1,1,1,0,1,0,1,0,1])
  else
  if (a == 3 && b == 1 && c == 8) then
    (7,0,[1,0,1,1,1,2,3,3,4,4,5,4,7,5,7,6,7,5,6,5,5,4,4,3,3,1,2,1,1,0,1])
  else
  if (a == 3 && b == 8 && c == 1) then
    (7,0,[1,0,2,2,3,4,6,7,9,11,12,14,16,16,18,18,18,17,17,15,14,13,10,9,7,5,4,3,2,1,1])
  else
  if (a == 12 && b == 1 && c == 1) then
    (2,2,[1,1,2,2,2,2,2,2,3,3,4,4,4,3,3,2,2,2,2,2,2,1,1])
  else
  if (a == 4 && b == 1 && c == 9) then
    (2,2,[1,1,2,3,4,5,8,10,14,18,22,26,31,35,41,46,52,57,62,65,69,70,72,72,72,71,69,65,62,56,52,46,41,36,31,26,22,17,14,10,8,6,4,3,2,1,1])
  else
  if (a == 8 && b == 3 && c == 3) then
    (2,2,[1,1,3,6,10,16,25,35,52,70,95,124,160,199,247,297,355,413,478,540,607,667,727,778,827,861,892,907,915,907,892,861,827,778,727,667,607,540,478,413,355,297,247,199,160,124,95,70,52,35,25,16,10,6,3,1,1])
  else
  if (a == 5 && b == 3 && c == 6) then
    (3,1,[1,1,3,5,10,15,24,35,52,72,99,131,174,221,280,343,420,499,591,682,785,883,988,1083,1181,1263,1342,1402,1455,1485,1505,1500,1486,1447,1399,1329,1256,1165,1074,971,873,769,673,575,489,406,335,268,214,165,127,93,68,47,33,21,14,8,5,2,1])
  else
  if (a == 4 && b == 9 && c == 1) then
    (2,2,[1,1,3,5,8,12,18,24,34,44,57,71,88,104,124,142,162,180,199,213,228,237,245,248,249,244,238,226,213,196,179,159,141,121,103,85,69,54,42,31,23,16,11,7,4,2,1])
  else
  if (a == 14 && b == 1 && c == 1) then
    (3,1,[1,1,2,1,2,1,2,1,2,2,3,3,3,3,3,2,2,1,2,1,2,1,2,1,1])
  else
  if (a == 5 && b == 1 && c == 10) then
    (3,1,[1,1,2,2,4,5,7,9,13,17,22,26,33,38,47,53,64,71,84,91,104,111,123,129,140,145,154,157,163,163,167,163,163,156,154,145,141,129,123,111,104,91,83,71,64,54,47,38,33,26,22,16,13,9,8,5,4,2,2,1,1])
  else
  if (a == 9 && b == 2 && c == 5) then
    (3,1,[1,1,3,4,8,11,18,24,35,47,64,83,109,137,173,211,258,307,367,426,496,565,642,716,797,872,951,1022,1093,1153,1212,1255,1295,1318,1336,1336,1331,1308,1280,1237,1188,1127,1064,991,918,839,762,683,609,534,465,399,340,285,237,193,156,124,97,74,56,41,30,21,14,9,6,4,2,1])
  else
  if (a == 9 && b == 5 && c == 2) then
    (3,1,[1,1,3,5,10,15,24,34,51,71,99,131,175,224,287,357,442,535,644,759,890,1026,1174,1323,1482,1635,1792,1939,2083,2211,2330,2426,2508,2565,2602,2612,2602,2564,2507,2426,2328,2210,2081,1937,1788,1633,1476,1320,1168,1022,883,755,636,530,435,352,280,220,169,128,94,68,47,33,21,14,8,5,2,1])
  else
  if (a == 5 && b == 10 && c == 1) then
    (3,1,[1,1,3,4,8,11,17,23,33,44,59,75,96,119,147,176,210,245,285,324,367,407,450,488,527,560,591,615,635,648,655,654,647,633,614,588,558,523,486,445,404,361,320,279,241,205,172,142,115,92,72,55,41,30,22,15,10,6,4,2,1])
  else
  if (a == 1 && b == 8 && c == 8) then
    (2,3,[1,1,2,4,7,11,17,25,36,51,71,95,127,166,215,273,343,422,516,621,741,873,1020,1178,1351,1533,1724,1921,2123,2322,2522,2713,2897,3067,3226,3363,3484,3579,3650,3692,3709,3692,3650,3579,3484,3363,3226,3067,2897,2713,2522,2322,2123,1921,1724,1533,1351,1178,1020,873,741,621,516,422,343,273,215,166,127,95,71,51,36,25,17,11,7,4,2,1,1])
  else
  if (a == 12 && b == 3 && c == 3) then
    (7,0,[1,0,1,3,3,3,6,8,10,13,17,20,26,30,38,44,51,59,69,76,86,96,105,114,126,131,141,149,157,159,166,169,171,171,171,169,166,159,157,149,141,131,126,114,105,96,86,76,69,59,51,44,38,30,26,20,17,13,10,8,6,3,3,3,1,0,1])
  else
  if (a == 5 && b == 10 && c == 3) then
    (7,0,[1,0,1,3,4,5,8,13,18,24,34,44,59,75,97,121,150,184,223,266,316,371,431,495,568,639,717,798,882,962,1046,1128,1206,1279,1349,1412,1467,1511,1550,1575,1591,1594,1590,1570,1542,1504,1455,1398,1335,1264,1188,1108,1027,942,859,776,697,618,544,476,411,351,298,250,207,169,137,109,86,66,51,38,27,20,14,9,6,4,2,1,1])
  else
  if (a == 3 && b == 4 && c == 12) then
    (2,3,[1,1,3,6,11,18,30,45,68,99,140,193,264,351,462,598,765,962,1203,1480,1806,2178,2605,3080,3618,4206,4853,5552,6307,7103,7950,8826,9735,10659,11599,12528,13454,14345,15205,16010,16760,17427,18020,18511,18907,19190,19367,19418,19364,19184,18898,18498,18003,17404,16731,15977,15164,14297,13398,12465,11528,10584,9652,8737,7857,7006,6205,5449,4747,4098,3511,2976,2501,2080,1712,1392,1122,890,698,539,410,305,224,160,111,75,49,30,18,10,5,2,1])
  else
  if (a == 3 && b == 8 && c == 8) then
    (2,3,[1,1,3,6,11,19,33,52,82,125,185,267,383,533,735,996,1332,1753,2288,2941,3745,4716,5882,7260,8892,10783,12975,15482,18334,21535,25126,29087,33450,38198,43340,48840,54712,60888,67364,74075,80986,88009,95120,102200,109211,116049,122655,128913,134796,140171,145010,149218,152762,155550,157599,158821,159239,158821,157599,155550,152762,149218,145010,140171,134796,128913,122655,116049,109211,102200,95120,88009,80986,74075,67364,60888,54712,48840,43340,38198,33450,29087,25126,21535,18334,15482,12975,10783,8892,7260,5882,4716,3745,2941,2288,1753,1332,996,735,533,383,267,185,125,82,52,33,19,11,6,3,1,1])
  else
  if (a == 3 && b == 12 && c == 4) then
    (2,3,[1,1,3,6,11,19,32,49,75,111,160,224,311,418,557,729,942,1197,1508,1871,2299,2794,3362,4002,4727,5526,6410,7370,8410,9513,10690,11913,13187,14488,15812,17130,18444,19717,20947,22105,23184,24152,25015,25735,26320,26745,27017,27112,27053,26815,26422,25867,25173,24332,23382,22315,21165,19937,18663,17341,16013,14674,13356,12062,10818,9618,8491,7429,6448,5543,4727,3986,3333,2754,2253,1818,1453,1141,886,675,507,371,268,187,128,84,54,32,19,10,5,2,1])
  else
  if (a == 18 && b == 1 && c == 1) then
    (11,0,[1,0,1,0,1,0,1,0,1,0,1,1,1,1,1,1,1,1,1,0,1,0,1,0,1,0,1,0,1])
  else
  if (a == 7 && b == 1 && c == 12) then
    (11,0,[1,0,1,1,2,2,4,4,6,8,11,13,18,20,27,31,40,45,57,63,79,87,105,116,137,149,173,188,214,230,258,276,305,322,352,369,398,412,440,452,477,484,507,510,527,525,538,531,538,525,527,510,506,485,477,452,440,412,398,369,352,322,305,275,259,230,214,188,173,149,137,116,105,87,78,64,57,45,40,31,27,20,18,13,11,7,7,4,4,2,2,1,1,0,1])
  else
  if (a == 7 && b == 12 && c == 1) then
    (11,0,[1,0,2,2,4,5,9,11,17,22,31,40,54,67,88,109,137,167,206,245,297,349,413,479,558,636,730,823,928,1033,1150,1263,1388,1507,1633,1754,1878,1992,2109,2213,2314,2402,2485,2549,2609,2648,2679,2691,2693,2674,2648,2602,2547,2476,2397,2304,2206,2097,1984,1865,1744,1619,1497,1373,1253,1135,1023,914,813,716,628,545,471,402,342,287,240,198,162,131,105,83,65,50,38,28,21,15,11,7,5,3,2,1,1])
  else
  if (a == 5 && b == 8 && c == 8) then
    (2,3,[1,1,3,6,12,21,37,61,100,157,242,362,537,776,1110,1557,2160,2950,3991,5326,7041,9203,11924,15296,19465,24545,30719,38135,47010,57515,69907,84375,101210,120617,142902,168273,197045,229408,265668,305982,350614,399664,453347,511671,574774,642557,715048,792028,873412,958825,1048056,1140589,1236070,1333843,1433436,1534049,1635107,1735714,1835209,1932628,2027280,2118159,2204590,2285598,2360551,2428544,2489058,2541300,2584899,2619227,2644083,2659036,2664097,2659036,2644083,2619227,2584899,2541300,2489058,2428544,2360551,2285598,2204590,2118159,2027280,1932628,1835209,1735714,1635107,1534049,1433436,1333843,1236070,1140589,1048056,958825,873412,792028,715048,642557,574774,511671,453347,399664,350614,305982,265668,229408,197045,168273,142902,120617,101210,84375,69907,57515,47010,38135,30719,24545,19465,15296,11924,9203,7041,5326,3991,2950,2160,1557,1110,776,537,362,242,157,100,61,37,21,12,6,3,1,1])
  else (0,0,[])

def valid (a b c p k : ℕ) (l : List ℤ) : Bool :=
  let n := a+b+c+1
  let q := p^(k+1)
  decide (n ≤ 22 ∧ p ≤ 22 ∧ 1 ≤ b ∧ p.Prime ∧ q ∣ D a b c ∧ n < 3*q ∧
    (n < 2*q ∨ Nat.Coprime 2 q) ∧ small l = true ∧
    (num base c b a:ℤ) = (TripleDigits.factor n p k : ℤ) * read l)

/-- Failure to verify is charged more than the size of the entire census. -/
def score (a b c : ℕ) : ℕ :=
  if L (a+b+c+1) (num 5 c b a) = D a b c then 0 else
    let w := witness a b c
    if valid a b c w.1 w.2.1 w.2.2 then 1 else 1331

def total (f : ℕ → ℕ → ℕ → ℕ) :=
  addUp (fun i => addUp (fun j => addUp (fun k =>
    f (i+1-j-k) (j+1) (k+1)) (i+1-j)) (i+1)) 19

theorem checked : total score = 35 := by sorry

theorem correct (a b c : ℕ) (hs : score a b c < 1331) :
    score a b c = if T a b c < D a b c then 1 else 0 := by sorry

theorem as_sum (f : ℕ → ℕ → ℕ → ℕ) :
    total f = ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range (i+1), ∑ k ∈ Finset.range (i+1-j),
      f (i+1-j-k) (j+1) (k+1) := by sorry

theorem size : total (fun _ _ _ => 1) = 1330 := by sorry

/-- n=i+4, b=j+1, c=k+1, a=n−1−b−c. -/
theorem coordinates (a b c : ℕ) :
    (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a+b+c+1 ≤ 22) ↔
    ∃! t : ℕ × ℕ × ℕ, t.1 < 19 ∧ t.2.1 < t.1+1 ∧ t.2.2 < t.1+1-t.2.1 ∧
      (a,b,c) = (t.1+1-t.2.1-t.2.2,t.2.1+1,t.2.2+1) := by sorry

theorem count :
    (∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range (i+1), ∑ k ∈ Finset.range (i+1-j),
      if T (i+1-j-k) (j+1) (k+1) < D (i+1-j-k) (j+1) (k+1) then 1 else 0) = 35 := by sorry

theorem suffix (b c : ℕ) :
    let w := Word.weak (List.replicate b false ++ List.replicate c true)
    w.length = b+c ∧ Word.cuts w = Finset.range (c+1) := by sorry

theorem reverse (a b c : ℕ) :
    Reverse.flip (Reverse.dual (Fibres.word a b c)) = Fibres.word c b a := by sorry

end PathPeriods.TripleCensus
