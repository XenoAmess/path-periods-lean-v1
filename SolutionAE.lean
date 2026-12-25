module

public import PathPeriods.CombineAE1

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyAE_band :
    ∀ a v, eligible a v → 30 ≤ v.length+1 → v.length+1 ≤ 30 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=30 := by omega
  rw [he]
  exact row30a62n359 a (by omega) (by omega)

end PathPeriods.SearchBatch
