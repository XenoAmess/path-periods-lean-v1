module

public import PathPeriods.WordSub

@[expose] public section
noncomputable section

namespace PathPeriods.WordSecond

open Word WordSub Polynomial Poles

def tri (m : ℕ) := m*(m+1)/2

def slots (m : ℕ) : Polynomial ℂ[X] :=
  ∏ i ∈ Finset.range m, (C (X^(i+1)) - X)

def balance (m h : ℕ) : Polynomial ℂ[X] :=
  C (X^((m+1)*h)) * slots m - C (Q ℂ m * X^tri m) * X^h

def weight : List Bool → ℕ
  | [] => 0
  | b::u => b.toNat + mass u + weight u

def relation (W : Polynomial ℂ[X]) (m h B : ℕ) : Prop :=
  C (X^((m+1)*h)) * (C (X^(m+1)) - X) * W =
    C (X^(m+1)*X^B) * balance m h

end PathPeriods.WordSecond
