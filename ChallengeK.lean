module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace PathPeriods.Reverse

open scoped Classical

/-- Vertices of a path with one more vertex than signs. -/
abbrev V (ss : List Bool) := Fin (ss.length+1)

/-- Directed cover edges. A plus points from the left endpoint to the right. -/
def edge (ss : List Bool) (i j : V ss) : Prop :=
  (i.val+1 = j.val ∧ ss[i.val]? = some true) ∨
  (j.val+1 = i.val ∧ ss[j.val]? = some false)

end PathPeriods.Reverse

namespace PathPeriods.SingleGaussian

open Polynomial hiding factor
open scoped ComplexConjugate

/-- The Gaussian binomial with rectangle sides given by the two arguments. -/
def G : ℕ → ℕ → ℂ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, m+1 => G a (m+1) + X^(a+1) * G (a+1) m

end PathPeriods.SingleGaussian

namespace PathPeriods.Word

open Polynomial SingleGaussian
open scoped Classical

/-- A sign (true for plus) and its strictness bit. -/
abbrev W := List (Bool × Bool)

/-- Complementing a minus edge imposes a plus edge with flipped strictness. -/
def P : ℕ → W → ℂ[X]
  | _, [] => 1
  | a, (true,b)::w => X^((a+1)*b.toNat) * P (a+1) w
  | a, (false,b)::w => G (a+1) (w.length+1) * P 0 w -
      X^((a+1)*(!b).toNat) * P (a+1) w

end PathPeriods.Word

namespace PathPeriods.StrictLimit

variable {E : List Bool → ℕ} {g : ℕ → ℕ} {s : ℕ}

/-- Auxiliary recursion over the signs. -/
def R (E : List Bool → ℕ) : List Bool → ℕ
  | [] => 1
  | false :: v => E v + R E v
  | true :: v => R E v

/-- Least common multiple of the connected ideal sizes. -/
def D (E : List Bool → ℕ) (g : ℕ → ℕ) : List Bool → ℤ
  | [] => 1
  | false :: v => (↑(g (v.length + 1) * E v) : ℤ) + D E g v
  | true :: v => -D E g v

end PathPeriods.StrictLimit

namespace PathPeriods.WordLimit

open Polynomial hiding factor
open Word
open StrictLimit

/-- Binomial factor at the shift s. -/
def g (s i : ℕ) := (s+i-1).choose i

end PathPeriods.WordLimit

namespace PathPeriods.WordExtension

open Word Reverse
open scoped Classical

/-- A linear extension assigns distinct ranks in the prescribed order on
the transitive closure of the directed path. Ranks begin at zero. -/
def extensions (s : List Bool) : Finset (Equiv.Perm (V s)) :=
  Finset.univ.filter fun f => ∀ i j, Relation.TransGen (edge s) i j → f i < f j

/-- Cardinality of the set of linear extensions after forgetting marks. -/
def E (w : W) := (extensions (w.map Prod.fst)).card

end PathPeriods.WordExtension

namespace PathPeriods.WordDescent

open Word
open scoped Classical

/-- One-based descent positions, read after reversing the vertex ranks. -/
def positions : W → Finset ℕ
  | [] => ∅
  | (true,_)::w => positions w
  | (false,_)::w => insert (w.length+1) (positions w)

/-- Entries start at zero, descent positions at one. -/
def desc (p : List ℕ) := (Finset.range p.length).filter fun i =>
  ∃ h : i < p.length, p[i] < p[i-1]'(by omega)

end PathPeriods.WordDescent

namespace PathPeriods.WordPermutation

open Word WordExtension WordDescent
open scoped Classical
variable {n : ℕ} {p : List ℕ}

/-- Permutations with precisely the specified descent set. -/
def perms (n : ℕ) (S : Finset ℕ) :=
  (List.range n).permutations.toFinset.filter (fun p => desc p = S)

end PathPeriods.WordPermutation

namespace PathPeriods.WordPascal

open Polynomial Word StrictLimit

/-- Shifted binomial coefficient. -/
def binom (k a : ℕ) : ℤ := ((a+k).choose k : ℤ)

/-- At q=1 the recursion is independent of strictness. -/
def f : List Bool → ℕ → ℤ
  | [], _ => 1
  | true::v, a => f v (a+1)
  | false::v, a => binom (v.length+1) (a+1) * f v 0 - f v (a+1)

/-- Value at zero of the recurrence for the sign word. -/
def E (v : List Bool) : ℕ := (f v 0).toNat

end PathPeriods.WordPascal

namespace PathPeriods.WordBinomial

open Polynomial

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- Falling factorial polynomial. -/
def fall : ℕ → ℂ[X]
  | 0 => 1
  | k+1 => (X-C (k : ℂ)) * fall k

/-- Polynomial obtained by dividing the falling factorial by k factorial. -/
def basis (k : ℕ) := fall k * C ((k.factorial : ℂ)⁻¹)

end PathPeriods.WordBinomial

namespace PathPeriods.WordDescentPoly

open Word WordDescent WordPermutation WordExtension WordBinomial Polynomial

-- Keep the separate matcher name used by this definition in its own module.
set_option bootstrap.genMatcherCode false in
/-- The binomial recursion of Diaz-Lopez, Harris, Insko, Omar and Sagan,
indexed by path words. Its permutation interpretation is proved below. -/
def d : W → ℂ[X]
  | [] => 1
  | (true,_)::w => d w
  | (false,_)::w => basis (w.length+1) * C (E w : ℂ) - d w

theorem verifyK_eval_prefix (w : W) (a : ℕ) :
    (d w).eval ((a+w.length+1 : ℕ) : ℂ) = (P a w).eval 1 := by sorry

theorem verifyK_at_size (w : W) : (d w).eval ((w.length+1 : ℕ) : ℂ) = (E w : ℂ) := by sorry

theorem verifyK_large (w : W) {n : ℕ} (hn : w.length < n) :
    (d w).eval (n : ℂ) = ((perms n (positions w)).card : ℂ) := by sorry

/-- Even if the word begins with redundant plus signs, the domain only
requires n positive and strictly larger than every descent position. -/
theorem verifyK_counts (w : W) {n : ℕ} (hn : 0 < n) (hs : ∀ i ∈ positions w, i < n) :
    (d w).eval (n : ℂ) = ((perms n (positions w)).card : ℂ) := by sorry

theorem verifyK_unique (w : W) (p : ℂ[X])
    (hp : ∀ n : ℕ, 0 < n → (∀ i ∈ positions w, i < n) →
      p.eval (n : ℂ) = ((perms n (positions w)).card : ℂ)) : p = d w := by sorry

theorem verifyK_depends {u v : W} (h : positions u = positions v) : d u = d v := by sorry

theorem verifyK_recurrence (w : W) (b : Bool) :
    d ((false,b)::w) =
      basis (w.length+1) * C ((d w).eval ((w.length+1 : ℕ) : ℂ)) - d w := by sorry

/-- The previously used Pascal count is the cardinality of actual
linear extensions on the transitive closure of the path. -/
theorem verifyK_pascal (s : List Bool) : WordPascal.E s = (extensions s).card := by sorry

theorem verifyK_negative {s : ℕ} (hs : 0 < s) (w : W) :
    (StrictLimit.D WordPascal.E (WordLimit.g s) (w.map Prod.fst) : ℂ) =
      (-1:ℂ)^w.length * (d w).eval (-(s : ℂ)) := by sorry

end PathPeriods.WordDescentPoly
