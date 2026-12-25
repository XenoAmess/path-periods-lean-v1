module

public import PathPeriods.CombineAB1

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyAB_band :
    ∀ a v, eligible a v → 16 ≤ v.length+1 → v.length+1 ≤ 16 → 178 ≤ a → a < 225 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1 h2 h3
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=16 := by omega
  rw [he]
  exact row16a178n47 a (by omega) (by omega)

end PathPeriods.SearchBatch
