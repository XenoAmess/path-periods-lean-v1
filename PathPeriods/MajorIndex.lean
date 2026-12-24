module

public import PathPeriods.MajorFibre

@[expose] public section
noncomputable section

namespace PathPeriods.MajorIndex

open MajorOrder MajorChain Poles Polynomial
open scoped Classical

variable {V : Type} [Fintype V] {R : V → V → Prop} {ω : V → ℕ} {n : ℕ}

def enumerator (R : V → V → Prop) (ω : V → ℕ) (n : ℕ) : ℂ[X] :=
  ∑ e ∈ extns R (n+1), X ^ maj ω e

/-- The classical major-index formula for every nonempty labelled poset.
R can be the cover relation. Its transitive closure defines the extensions. -/
theorem formula (hn : Fintype.card V = n+1) (hω : Function.Injective ω)
    (hR : ∀ i, ¬ R i i) :
    IdealCount.F R (mark ω) Finset.univ * (Q ℂ (n+1) : PowerSeries ℂ) =
      (enumerator R ω n : PowerSeries ℂ) := by
  rw [MajorFibre.sum hn hω hR,Finset.sum_mul,enumerator]
  change _ = Polynomial.coeToPowerSeries.ringHom (∑ e ∈ extns R (n+1), X ^ maj ω e)
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he := WordSeries.series 0 (chain ω e)
  rw [length,Nat.zero_add,numerator] at he
  exact he

theorem degree (R : V → V → Prop) (ω : V → ℕ) (n : ℕ) :
    (enumerator R ω n).natDegree ≤ (n+1).choose 2 := by
  apply natDegree_sum_le_of_forall_le
  intro e _
  rw [natDegree_X_pow]
  exact bound ω e

theorem proper (R : V → V → Prop) (ω : V → ℕ) (n : ℕ) :
    (enumerator R ω n).natDegree < (Q ℂ (n+1)).natDegree := by
  apply lt_of_le_of_lt (degree R ω n)
  have h (m : ℕ) : (m+1).choose 2 = (Q ℂ m).natDegree := by
    induction m with
    | zero => simp [Q]
    | succ m ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right,ih,SingleGaussian.degree_Q_step,add_comm]
  rw [h,SingleGaussian.degree_Q_step]
  omega

theorem value (R : V → V → Prop) (ω : V → ℕ) (n : ℕ) :
    (enumerator R ω n).eval 1 = ((extns R (n+1)).card : ℂ) := by
  simp [enumerator,eval_finsetSum]

end PathPeriods.MajorIndex
