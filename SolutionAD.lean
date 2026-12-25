module

public import PathPeriods.CombineAD1

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyAD_band :
    ∀ a v, eligible a v → 28 ≤ v.length+1 → v.length+1 ≤ 29 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=28 ∨ v.length+1=29 := by omega
  rcases he with e|e
  · rw [e];exact row28a58n335 a (by omega) (by omega)
  · rw [e];exact row29a60n347 a (by omega) (by omega)

end PathPeriods.SearchBatch
