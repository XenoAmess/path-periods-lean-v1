module

public import PathPeriods.GaussianCensus

@[expose] public section

namespace PathPeriods.GaussianTotal
open GaussianCensus Finset

def countUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => countUp f n + f n

theorem sum_range (f : ℕ → ℕ) (n : ℕ) : countUp f n = ∑ x ∈ range n, f x := by
  induction n with
  | zero => simp [countUp]
  | succ n ih => rw [countUp,Finset.sum_range_succ,ih]

/-- M,r,d are one-based and K starts at zero. -/
def row (test : ℕ → Bool) (M : ℕ) :=
  countUp (fun i => countUp (fun K => countUp
    (fun j => (test (order M (i+1) K (j+1))).toNat) (M+(i+1)+3))
      (M*(i+1)+4)) M

def total (test : ℕ → Bool) := countUp (fun i => row test (i+1)) 12

theorem coordinates (test : ℕ → Bool) :
    total test = ∑ i ∈ range 12, ∑ j ∈ range (i+1),
      ∑ K ∈ range ((i+1)*(j+1)+4), ∑ k ∈ range (i+1+(j+1)+3),
        (test (order (i+1) (j+1) K (k+1))).toNat := by
  simp only [total,row,sum_range]

theorem interpretation (test : ℕ → Bool) (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ M r K d, 1 ≤ M → M ≤ 12 → 1 ≤ r → r ≤ M → K ≤ M*r+3 →
      1 ≤ d → d ≤ M+r+3 → f M r K d = order M r K d) :
    total test = ∑ i ∈ range 12, ∑ j ∈ range (i+1),
      ∑ K ∈ range ((i+1)*(j+1)+4), ∑ k ∈ range (i+1+(j+1)+3),
        (test (f (i+1) (j+1) K (k+1))).toNat := by
  rw [coordinates]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    sum_congr rfl fun K hK => sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hi hj hK hk
  rw [h _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem cases : total (fun _ => true) = 71877 := by decide +kernel

theorem singles : total (fun n => n == 1) = 784 := by decide +kernel

theorem doubles : total (fun n => n == 2) = 14 := by decide +kernel

end PathPeriods.GaussianTotal
