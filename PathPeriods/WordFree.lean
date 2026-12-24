module

public import PathPeriods.WordSecond

@[expose] public section
noncomputable section

namespace PathPeriods.WordFree

open Word WordSub WordSecond Polynomial SingleGaussian

/-- Each marked edge in an increasing block contributes its shifted position. -/
theorem chain (a : ℕ) (u : List Bool) :
    P a (block true u) = X^(weight u + a * mass u) := by
  induction u generalizing a with
  | nil => simp [block,P,weight,mass]
  | cons b u ih =>
    rw [show block true (b::u) = (true,b)::block true u by rfl,
      P, ih, ← pow_add, weight,
      show mass (b::u) = b.toNat + mass u by simp [mass]]
    congr 1
    ring

/-- Remove the forbidden joining edge from the product of the two chain series. -/
theorem numerator (a : ℕ) (b : Bool) (u : List Bool) :
    P a ((false,b)::block true u) =
      X^(weight u) * (G (a+1) (u.length+1) - X^((a+1)*((!b).toNat+mass u))) := by
  rw [P, block_length, chain, chain, Nat.zero_mul, Nat.add_zero, pow_add, Nat.mul_add,
    pow_add, mul_sub]
  ring

theorem cuts_eq (b : Bool) (u : List Bool) :
    cuts ((false,b)::block true u) = Finset.range (u.length+1) := by
  rw [cuts]
  induction u with
  | nil => simp [block, cuts]
  | cons e u ih =>
    rw [show block true (e::u) = (true,e)::block true u by rfl, cuts, ih,
      block_length, List.length_cons, ← Finset.range_add_one]

end PathPeriods.WordFree
