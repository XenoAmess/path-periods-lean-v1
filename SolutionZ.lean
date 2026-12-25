module

public import PathPeriods.CombineZ1

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyZ_band :
    ∀ a v, eligible a v → 16 ≤ v.length+1 → v.length+1 ≤ 16 → 34 ≤ a → a < 115 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1 h2 h3
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=16 := by omega
  rw [he]
  exact row16a34n81 a (by omega) (by omega)

end PathPeriods.SearchBatch
