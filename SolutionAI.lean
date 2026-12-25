module

public import PathPeriods.CombineAI1

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyAI_band :
    ∀ a v, eligible a v → 34 ≤ v.length+1 → v.length+1 ≤ 34 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=34 := by omega
  rw [he]
  exact row34a70n407 a (by omega) (by omega)

end PathPeriods.SearchBatch
