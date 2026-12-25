module

public import PathPeriods.CombineY1
public import PathPeriods.CombineY2

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyY_band :
    ∀ a v, eligible a v → 21 ≤ v.length+1 → v.length+1 ≤ 24 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=21 ∨ v.length+1=22 ∨ v.length+1=23 ∨ v.length+1=24 := by omega
  rcases he with e|e|e|e
  · rw [e];exact row21a44n251 a (by omega) (by omega)
  · rw [e];exact row22a46n263 a (by omega) (by omega)
  · rw [e];exact row23a48n275 a (by omega) (by omega)
  · rw [e];exact row24a50n287 a (by omega) (by omega)

end PathPeriods.SearchBatch
