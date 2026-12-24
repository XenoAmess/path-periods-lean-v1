module

public import PathPeriods.Word
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section

namespace PathPeriods.IdealCount

open scoped Classical
open Geometry Polynomial

variable {V : Type} [Fintype V]

/-- An edge with σ i j = true is strict. Values outside I are set to zero.
Only inequalities between members of I are imposed. -/
def Fits (E : V → V → Prop) (σ : V → V → Bool) (I : Finset V) (x : V → ℕ) : Prop :=
  (∀ i, i ∉ I → x i = 0) ∧
  ∀ i j, E i j → i ∈ I → j ∈ I → x j + (σ i j).toNat ≤ x i

def labels (E : V → V → Prop) (σ : V → V → Bool) (I : Finset V) (N : ℕ) :
    Finset (V → ℕ) :=
  (Fintype.piFinset (fun _ : V => Finset.range (N+1))).filter
    (fun x => Fits E σ I x ∧ (∑ i, x i) = N)

theorem mem_labels {E : V → V → Prop} {σ : V → V → Bool} {I : Finset V}
    {N : ℕ} {x : V → ℕ} :
    x ∈ labels E σ I N ↔ Fits E σ I x ∧ (∑ i, x i) = N := by
  rw [labels, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  intro i
  rw [Finset.mem_range, ← h.2]
  exact Nat.lt_succ_of_le (Finset.single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

def F (E : V → V → Prop) (σ : V → V → Bool) (I : Finset V) : PowerSeries ℂ :=
  PowerSeries.mk fun N => ((labels E σ I N).card : ℂ)

def allowed (E : V → V → Prop) (σ : V → V → Bool) (I J : Finset V) : Prop :=
  Ideal E J ∧ ∀ i j, E i j → i ∈ I → j ∈ I → σ i j = true → i ∈ J

def subs (E : V → V → Prop) (σ : V → V → Bool) (I : Finset V) :=
  (I.powerset.erase I).filter (allowed E σ I)

def Reg (z : ℂ) (S : PowerSeries ℂ) : Prop :=
  ∃ p q : ℂ[X], q.eval z ≠ 0 ∧ S * (q : PowerSeries ℂ) = (p : PowerSeries ℂ)

end PathPeriods.IdealCount
