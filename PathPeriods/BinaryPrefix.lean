module

public import Mathlib.Data.Nat.Log
public import PathPeriods.ExceptionalPeriod

@[expose] public section

/-!
The two primality queries in the exceptional branch of the binary-prefix
algorithm. All root extractions use bisection with fuel fixed in advance.
-/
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
    (bisect d i t l u)^i ≤ d ∧ d < (bisect d i t l u + 1)^i := by
  induction t generalizing l u with
  | zero =>
    simp only [bisect, pow_zero] at *
    exact ⟨lo, hi.trans_le (Nat.pow_le_pow_left width _)⟩
  | succ t ih =>
    rw [pow_succ] at width
    simp only [bisect]
    split
    next h => exact ih h hi (by omega)
    next h => exact ih lo (lt_of_not_ge h) (by omega)

/-- At most one bisection per bit of d. -/
def root (d i : ℕ) := bisect d i (Nat.log 2 d + 1) 0 (d+1)

theorem root_spec (hi : 0 < i) : (root d i)^i ≤ d ∧ d < (root d i + 1)^i := by
  apply bracket
  · simp [Nat.zero_pow hi]
  · exact Nat.lt_succ_self d |>.trans_le (Nat.le_self_pow hi.ne' _)
  · have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) d
    omega

theorem root_of_power (hi : 0 < i) (h : d = z^i) : root d i = z := by
  obtain ⟨hl,hu⟩ := root_spec (d := d) hi
  rw [h] at hl hu ⊢
  have h₁ := (Nat.pow_le_pow_iff_left hi.ne').mp hl
  have h₂ : ¬ root (z^i) i + 1 ≤ z := fun e => hu.not_ge (Nat.pow_le_pow_left e _)
  omega

/-- The bounded search for the largest exponent of an exact power. -/
def exponent (d : ℕ) :=
  Nat.findGreatest (fun i => 0 < i ∧ 1 < root d i ∧ (root d i)^i = d) (Nat.log 2 d)

def base (d : ℕ) := root d (exponent d)

theorem eligible (hi : 0 < i) (hz : 1 < z) (h : d = z^i) :
    i ≤ exponent d ∧ i ≤ Nat.log 2 d := by
  have hi' : i ≤ Nat.log 2 d :=
    Nat.le_log_of_pow_le (by decide) (h ▸ Nat.pow_le_pow_left hz i)
  refine ⟨Nat.le_findGreatest hi' ?_,hi'⟩
  rw [root_of_power hi h]
  exact ⟨hi,hz,h.symm⟩

theorem maximal (hd : 1 < d) :
    0 < exponent d ∧ exponent d ≤ Nat.log 2 d ∧ 1 < base d ∧ (base d)^(exponent d) = d := by
  have h₁ : d = d^1 := (pow_one _).symm
  have h := (eligible (by decide) hd h₁).2
  have hr := root_of_power (by decide) h₁
  have e : 0 < exponent d ∧ 1 < base d ∧ (base d)^(exponent d) = d := by
    unfold base exponent
    apply Nat.findGreatest_spec (P := fun i => 0 < i ∧ 1 < root d i ∧ (root d i)^i = d) h
    rw [hr,pow_one]
    exact ⟨by decide,hd,rfl⟩
  exact ⟨e.1,Nat.findGreatest_le _,e.2⟩

theorem recover (hp : p.Prime) (hi : 0 < i) (h : d = p^i) : base d = p := by
  have hd : 1 < d := h.symm ▸ Nat.one_lt_pow hi.ne' hp.one_lt
  obtain ⟨he,_,hb,hb'⟩ := maximal hd
  have hdvd : p ∣ base d := hp.dvd_of_dvd_pow (by
    rw [hb',h]
    exact dvd_pow_self p hi.ne')
  have hle := Nat.le_of_dvd (by omega : 0 < base d) hdvd
  have hexp : exponent d ≤ i := (Nat.pow_le_pow_iff_right hp.one_lt).mp
    ((Nat.pow_le_pow_left hle _).trans_eq (hb'.trans h))
  rw [le_antisymm hexp (eligible hi hp.one_lt h).1] at hb'
  exact (Nat.pow_left_inj hi.ne').mp (hb'.trans h)

theorem prime_test (hd : 1 < d) :
    (base d).Prime ↔ ∃ p i : ℕ, p.Prime ∧ 0 < i ∧ d = p^i := by
  refine ⟨fun h => ⟨_,_,h,(maximal hd).1,(maximal hd).2.2.2.symm⟩,?_⟩
  rintro ⟨p,i,hp,hi,h⟩
  rwa [recover hp hi h]


/-- All possible cancelled orders, whether or not they are prime powers. -/
def other (s : ℕ) := if s = 8 then 2 else s/3

theorem candidates (h : Lost a k d) : d = S a k / 2 ∨ d = other (S a k) := by
  have hc := (cancellation_cases a k h.1).mp h.2
  unfold other
  split <;> omega

/-- A residue test avoids enumerating factors of either long arm. -/
def missing (a k d : ℕ) : Bool := decide
  (1 < d ∧ d ∣ S a k ∧ (a+2)%d ≠ 0 ∧
    S a k / d = 2 + (if (a+2)%d = 1 then 1 else 0) +
      (if (a+2)%d = d-1 then 1 else 0))

theorem missing_iff : missing a k d = true ↔ Lost a k d := by
  rw [missing,decide_eq_true_eq,Lost]
  by_cases h : 1 < d
  · rw [cancellation a k h]
  · simp [h]

/-- Each candidate gives at most one primality query. -/
def hit (test : ℕ → Bool) (a k d : ℕ) := missing a k d && test (base d)

def answer (test : ℕ → Bool) (a k : ℕ) : ℕ :=
  let u := S a k / 2
  let v := other (S a k)
  if hit test a k u then base u
  else if hit test a k v then base v
  else 1

variable {test : ℕ → Bool}

theorem hit_ratio (ok : ∀ n, test n = true ↔ n.Prime) (h : hit test a k d = true) :
    D a k / T a k = base d := by
  rw [hit,Bool.and_eq_true,missing_iff,ok] at h
  apply (ratio_eq_prime_iff h.2).mpr
  exact ⟨exponent d,(maximal h.1.1).1,by rw [(maximal h.1.1).2.2.2]; exact h.1⟩

theorem hit_of_lost (ok : ∀ n, test n = true ↔ n.Prime) (hp : p.Prime)
    (hi : 0 < i) (hl : Lost a k (p^i)) : hit test a k (p^i) = true := by
  rw [hit,Bool.and_eq_true,missing_iff,ok,recover hp hi rfl]
  exact ⟨hl,hp⟩

theorem correct (ok : ∀ n, test n = true ↔ n.Prime) (a k : ℕ) :
    answer test a k = D a k / T a k := by
  unfold answer
  dsimp only
  split
  next h => exact (hit_ratio ok h).symm
  next h =>
    split
    next g => exact (hit_ratio ok g).symm
    next g =>
      apply Eq.symm
      apply ratio_eq_one_iff.mpr
      rintro ⟨p,i,hp,hi,hl⟩
      have hh := hit_of_lost ok hp hi hl
      rcases candidates hl with h₁|h₂
      · rw [h₁] at hh
        exact h hh
      · rw [h₂] at hh
        exact g hh

theorem query_bound (h : missing a k d = true) :
    d ≤ S a k ∧ base d ≤ d ∧ exponent d ≤ Nat.log 2 (S a k) := by
  have hl := missing_iff.mp h
  have hle := Nat.le_of_dvd (by unfold S; omega : 0 < S a k) hl.2.1
  obtain ⟨hi,he,_,hp⟩ := maximal hl.1
  exact ⟨hle,(Nat.le_self_pow hi.ne' _).trans_eq hp,he.trans (Nat.log_mono_right hle)⟩


/-- Only the two indicated bits of the oracle are needed. -/
theorem two_queries (ok : ∀ n, test n = true ↔ n.Prime) (a k : ℕ) :
    let d := S a k / 2
    let f := other (S a k)
    let first := base d
    let second := base f
    D a k / T a k =
      if missing a k d && test first then first
      else if missing a k f && test second then second
      else 1 := by
  rw [← correct ok]
  rfl

/-- Bit envelope for the powers compared by bisection. The endpoints
are at most d+1, and only exponents up to the binary logarithm are tried. -/
theorem power_bound (hz : z ≤ d+1) (hi : i ≤ Nat.log 2 d) :
    z^i ≤ 2^((Nat.log 2 d + 1) * Nat.log 2 d) := by
  have h : d < 2^(Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by decide) d
  refine (Nat.pow_le_pow_left (hz.trans h) i).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hi)

end PathPeriods.BinaryPrefix
