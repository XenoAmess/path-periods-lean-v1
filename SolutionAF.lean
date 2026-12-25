module

public import PathPeriods.CombineAF1

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyAF_band :
    ∀ a v, eligible a v → 31 ≤ v.length+1 → v.length+1 ≤ 31 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=31 := by omega
  rw [he]
  exact row31a64n371 a (by omega) (by omega)

end PathPeriods.SearchBatch
