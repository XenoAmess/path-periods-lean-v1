module

public import PathPeriods.JoinM17A36N36
public import PathPeriods.CombineW2

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyW_band :
    ∀ a v, eligible a v → 17 ≤ v.length+1 → v.length+1 ≤ 20 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=17 ∨ v.length+1=18 ∨ v.length+1=19 ∨ v.length+1=20 := by omega
  rcases he with e|e|e|e
  · rw [e];exact row17a36n203 a (by omega) (by omega)
  · rw [e];exact row18a38n215 a (by omega) (by omega)
  · rw [e];exact row19a40n227 a (by omega) (by omega)
  · rw [e];exact row20a42n239 a (by omega) (by omega)

end PathPeriods.SearchBatch
