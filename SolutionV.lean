module

public import PathPeriods.WideA
public import PathPeriods.JoinM14A30N16
public import PathPeriods.CombineV3

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion

theorem verifyV_band :
    ∀ a v, eligible a v → 13 ≤ v.length+1 → v.length+1 ≤ 14 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=13 ∨ v.length+1=14 := by omega
  rcases he with e|e
  · rw [e];exact BatchThirteen.row13a28n155 a (by omega) (by omega)
  · rw [e];exact row14a30n167 a (by omega) (by omega)

end PathPeriods.SearchBatch
