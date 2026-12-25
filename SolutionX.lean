module

public import PathPeriods.CombineX1

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyX_band :
    ∀ a v, eligible a v → 15 ≤ v.length+1 → v.length+1 ≤ 15 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=15 := by omega
  rw [he]
  exact row15a32n179 a (by omega) (by omega)

end PathPeriods.SearchBatch
