module

public import PathPeriods.MajorOrder

@[expose] public section
noncomputable section

namespace PathPeriods.MajorChain

open MajorOrder Word WordSub WordPrefix Polynomial

variable {V : Type} {n : ℕ} {ω : V → ℕ}

/-- A descent after index i in a zero-based list contributes i+1. -/
def maj (ω : V → ℕ) (e : Fin (n+1) ≃ V) : ℕ :=
  ∑ i : Fin n, if ω (e i.succ) < ω (e i.castSucc) then i.val+1 else 0

def desc (ω : V → ℕ) (e : Fin (n+1) ≃ V) (i : Fin n) : Bool :=
  mark ω (e i.castSucc) (e i.succ)

def chain (ω : V → ℕ) (e : Fin (n+1) ≃ V) := block true (List.ofFn (desc ω e))

theorem length (ω : V → ℕ) (e : Fin (n+1) ≃ V) : (chain ω e).length = n := by
  simp [chain,block]

theorem fits_bits (b : Fin n → Bool) (v : Fin (n+1) → ℕ) :
    Fits (block true (List.ofFn b)) (List.ofFn v) ↔
      ∀ i : Fin n, v i.succ + (b i).toNat ≤ v i.castSucc := by
  induction n with
  | zero => simp [block,Fits]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f:=v)]
    rw [show block true (b 0 :: List.ofFn fun i => b i.succ) =
      (true,b 0) :: block true (List.ofFn fun i => b i.succ) from rfl]
    have he := ih (fun i => b i.succ) (fun i => v i.succ)
    rw [List.ofFn_succ (f:=fun i : Fin (n+1) => v i.succ)] at he ⊢
    rw [Fits,he,Fin.forall_fin_succ]
    rfl

theorem sorted (hω : Function.Injective ω) (e : Fin (n+1) ≃ V) (x : V → ℕ) :
    Fits (chain ω e) (List.ofFn (x ∘ e)) ↔ StrictMono (key ω x ∘ e) := by
  rw [chain,fits_bits,Fin.strictMono_iff_lt_succ]
  refine forall_congr' fun i => (compare_iff x hω (e.injective.ne ?_)).symm
  exact ne_of_lt Fin.castSucc_lt_succ

theorem cost_sum (a : ℕ) (b : Fin n → Bool) :
    cost a (List.ofFn b) = ∑ i : Fin n, (a+i.val+1)*(b i).toNat := by
  induction n generalizing a with
  | zero => simp [cost]
  | succ n ih =>
    rw [List.ofFn_succ,cost,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,show ∀ i : ℕ, a+1+i=a+(i+1) from
      fun i => by omega]

theorem index (ω : V → ℕ) (e : Fin (n+1) ≃ V) :
    cost 0 (List.ofFn (desc ω e)) = maj ω e := by
  rw [cost_sum,maj]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ω (e i.succ) < ω (e i.castSucc) <;> simp [desc,mark,h]

theorem numerator (ω : V → ℕ) (e : Fin (n+1) ≃ V) :
    P 0 (chain ω e) = X ^ maj ω e := by
  simpa only [List.append_nil,P,mul_one,index,chain] using
    WordPrefix.numerator 0 (List.ofFn (desc ω e)) []

theorem bound (ω : V → ℕ) (e : Fin (n+1) ≃ V) : maj ω e ≤ (n+1).choose 2 := by
  calc
    _ ≤ ∑ i : Fin n, (i.val+1) := Finset.sum_le_sum fun i _ => by split <;> omega
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i+1) n,Finset.sum_add_distrib,
        Finset.sum_range_id,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one,
        Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_two_right,add_comm]

end PathPeriods.MajorChain
