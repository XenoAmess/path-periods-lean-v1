module

public import PathPeriods.CombineAC1

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyAC_band :
    ∀ a v, eligible a v → 25 ≤ v.length+1 → v.length+1 ≤ 27 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=25 ∨ v.length+1=26 ∨ v.length+1=27 := by omega
  rcases he with e|e|e
  · rw [e];exact row25a52n299 a (by omega) (by omega)
  · rw [e];exact row26a54n311 a (by omega) (by omega)
  · rw [e];exact row27a56n323 a (by omega) (by omega)

end PathPeriods.SearchBatch
