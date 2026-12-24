module

public import PathPeriods.MarkedCensus

@[expose] public section
namespace PathPeriods.MarkedTotal

open Word WordField MarkedCensus Polynomial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem total : (rows 7).length = 10922 ∧ (rows 7).countP hit = 152 := by
  decide +kernel

theorem roots :
    ∃ l : List W, l.Nodup ∧ l.length = 152 ∧
      ∀ w : W, w ∈ l ↔ w ∈ rows 7 ∧ ∃ t : ℤ, (H w).eval (q^t) = 0 := by
  refine ⟨(rows 7).filter hit,(nodup 7).filter _,?_,?_⟩
  · rw [← List.countP_eq_length_filter,total.2]
  · intro w
    rw [List.mem_filter]
    refine and_congr_right fun h => ?_
    simp only [criterion h]
    simp

end PathPeriods.MarkedTotal
