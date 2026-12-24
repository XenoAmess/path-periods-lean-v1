module

public import PathPeriods.WordArray
public import PathPeriods.StrictLimit

@[expose] public section
noncomputable section

namespace PathPeriods.WordSub

open Word WordCut Polynomial

/-- Clear the monomials in H(q,q^(-s) Z). -/
def neg (s : ℕ) (w : W) : Polynomial ℂ[X] :=
  ∑ j ∈ cuts w, C (A w j * X^(s+j)) *
    ∏ i ∈ (cuts w).erase j, (C (X^(s+i)) - X)

/-- Clear the monomials in H(q,q^t) for t nonnegative. -/
def pos (t : ℕ) (w : W) : ℂ[X] :=
  ∑ j ∈ cuts w, A w j * X^j *
    ∏ i ∈ (cuts w).erase j, (X^i - X^t)

def block (b : Bool) (u : List Bool) : W := u.map (fun e => (b,e))

def mass (u : List Bool) : ℕ := (u.map Bool.toNat).sum

def InFirst (w : W) : Prop :=
  ∃ (b : Bool) (u : List Bool), w = (false,b)::(true,b)::block false u

def InSecond (w : W) : Prop :=
  ∃ (b : Bool) (u : List Bool), w = (false,b)::block true u ∧
    2 * ((!b).toNat + mass u) = u.length+1

def Root (w : W) (t : ℤ) : Prop :=
  if t < 0 then (neg t.natAbs w).eval 1 = 0 else pos t.toNat w = 0

theorem block_length (b : Bool) (u : List Bool) : (block b u).length = u.length := by
  simp [block]

theorem neg_eval (s : ℕ) (w : W) (x : ℂ[X]) :
    (neg s w).eval x = ∑ j ∈ cuts w, A w j * X^(s+j) *
      ∏ i ∈ (cuts w).erase j, (X^(s+i) - x) := by
  simp only [neg, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]

end PathPeriods.WordSub
