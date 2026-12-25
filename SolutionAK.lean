module

public import PathPeriods.JoinM36A490N15
public import PathPeriods.CombineAK2

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyAK_band :
    ∀ a v, eligible a v → 36 ≤ v.length+1 → v.length+1 ≤ 36 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=36 := by omega
  rw [he]
  exact row36a74n431 a (by omega) (by omega)

end PathPeriods.SearchBatch
