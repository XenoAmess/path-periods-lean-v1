module

public import PathPeriods.CombineAH1

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyAH_band :
    ∀ a v, eligible a v → 33 ≤ v.length+1 → v.length+1 ≤ 33 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=33 := by omega
  rw [he]
  exact row33a68n395 a (by omega) (by omega)

end PathPeriods.SearchBatch
