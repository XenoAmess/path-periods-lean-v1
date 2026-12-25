module

public import PathPeriods.CombineAJ1

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyAJ_band :
    ∀ a v, eligible a v → 35 ≤ v.length+1 → v.length+1 ≤ 35 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=35 := by omega
  rw [he]
  exact row35a72n419 a (by omega) (by omega)

end PathPeriods.SearchBatch
