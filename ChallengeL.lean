module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

namespace PathPeriods.One

/-- LCM on the retained integers from 1 through n. -/
def foldLcm (f : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => if f (n + 1) then Nat.lcm (foldLcm f n) (n + 1) else foldLcm f n

end PathPeriods.One

namespace PathPeriods.Exceptional

/-- Number of vertices plus one. -/
def S (a k : Nat) : Nat := (a+2) + (k+2)

/-- Multiplicity in the unreduced denominator. -/
def W (a k d : Nat) : Nat :=
  a/d + k/d + (if d ∣ a+2 then 1 else 0) + (if d ∣ k+2 then 1 else 0) +
    (if d ∣ S a k - 1 then 1 else 0)

end PathPeriods.Exceptional

namespace PathPeriods.ExceptionalPeriod

open PathPeriods.Exceptional

/-- Orders at which the relation removes the only pole factor. -/
def Lost (a k d : ℕ) : Prop :=
  1 < d ∧ d ∣ S a k ∧ W a k d = 1

/-- Vertex denominator of the exceptional path. -/
def D (a k : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (0 < W a k d)) (S a k - 1)

/-- Least quasiperiod of the exceptional path. -/
def T (a k : ℕ) : ℕ :=
  One.foldLcm (fun d => decide ((if d ∣ S a k then 1 else 0) < W a k d)) (S a k - 1)

end PathPeriods.ExceptionalPeriod

namespace PathPeriods.BinaryPrefix

open Exceptional ExceptionalPeriod

/-- Lower endpoint of the bracket after the given number of bisections. -/
def bisect (d i : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | t+1, l, u =>
    let c := (l+u)/2
    if c^i ≤ d then bisect d i t c u else bisect d i t l c

variable {d i p t l u z a k : ℕ}

theorem bracket (lo : l^i ≤ d) (hi : d < u^i) (width : u ≤ l + 2^t) :
    (bisect d i t l u)^i ≤ d ∧ d < (bisect d i t l u + 1)^i := by sorry

/-- At most one bisection per bit of d. -/
def root (d i : ℕ) := bisect d i (Nat.log 2 d + 1) 0 (d+1)

theorem root_spec (hi : 0 < i) : (root d i)^i ≤ d ∧ d < (root d i + 1)^i := by sorry

theorem root_of_power (hi : 0 < i) (h : d = z^i) : root d i = z := by sorry

/-- The bounded search for the largest exponent of an exact power. -/
def exponent (d : ℕ) :=
  Nat.findGreatest (fun i => 0 < i ∧ 1 < root d i ∧ (root d i)^i = d) (Nat.log 2 d)

/-- Base for the largest exponent. -/
def base (d : ℕ) := root d (exponent d)

theorem eligible (hi : 0 < i) (hz : 1 < z) (h : d = z^i) :
    i ≤ exponent d ∧ i ≤ Nat.log 2 d := by sorry

theorem maximal (hd : 1 < d) :
    0 < exponent d ∧ exponent d ≤ Nat.log 2 d ∧ 1 < base d ∧ (base d)^(exponent d) = d := by sorry

theorem recover (hp : p.Prime) (hi : 0 < i) (h : d = p^i) : base d = p := by sorry

theorem prime_test (hd : 1 < d) :
    (base d).Prime ↔ ∃ p i : ℕ, p.Prime ∧ 0 < i ∧ d = p^i := by sorry

/-- All possible cancelled orders, whether or not they are prime powers. -/
def other (s : ℕ) := if s = 8 then 2 else s/3

theorem candidates (h : Lost a k d) : d = S a k / 2 ∨ d = other (S a k) := by sorry

/-- A residue test avoids enumerating factors of either long arm. -/
def missing (a k d : ℕ) : Bool := decide
  (1 < d ∧ d ∣ S a k ∧ (a+2)%d ≠ 0 ∧
    S a k / d = 2 + (if (a+2)%d = 1 then 1 else 0) +
      (if (a+2)%d = d-1 then 1 else 0))

theorem missing_iff : missing a k d = true ↔ Lost a k d := by sorry

/-- Each candidate gives at most one primality query. -/
def hit (test : ℕ → Bool) (a k d : ℕ) := missing a k d && test (base d)

/-- The two-candidate computation with primality as its only oracle. -/
def answer (test : ℕ → Bool) (a k : ℕ) : ℕ :=
  let u := S a k / 2
  let v := other (S a k)
  if hit test a k u then base u
  else if hit test a k v then base v
  else 1

variable {test : ℕ → Bool}

theorem hit_ratio (ok : ∀ n, test n = true ↔ n.Prime) (h : hit test a k d = true) :
    D a k / T a k = base d := by sorry

theorem hit_of_lost (ok : ∀ n, test n = true ↔ n.Prime) (hp : p.Prime)
    (hi : 0 < i) (hl : Lost a k (p^i)) : hit test a k (p^i) = true := by sorry

theorem correct (ok : ∀ n, test n = true ↔ n.Prime) (a k : ℕ) :
    answer test a k = D a k / T a k := by sorry

theorem query_bound (h : missing a k d = true) :
    d ≤ S a k ∧ base d ≤ d ∧ exponent d ≤ Nat.log 2 (S a k) := by sorry

/-- Only the two indicated bits of the oracle are needed. -/
theorem two_queries (ok : ∀ n, test n = true ↔ n.Prime) (a k : ℕ) :
    let d := S a k / 2
    let f := other (S a k)
    let first := base d
    let second := base f
    D a k / T a k =
      if missing a k d && test first then first
      else if missing a k f && test second then second
      else 1 := by sorry

/-- Bit envelope for the powers compared by bisection. The endpoints
are at most d+1, and only exponents up to the binary logarithm are tried. -/
theorem power_bound (hz : z ≤ d+1) (hi : i ≤ Nat.log 2 d) :
    z^i ≤ 2^((Nat.log 2 d + 1) * Nat.log 2 d) := by sorry

end PathPeriods.BinaryPrefix
