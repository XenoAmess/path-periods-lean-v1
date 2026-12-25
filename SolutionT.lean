module

public import PathPeriods.SmallT
public import PathPeriods.CubeT

@[expose] public section
noncomputable section

namespace PathPeriods.BatchSmall
open PathBatch SearchIndex SearchRegion

theorem verifyT_short :
    ∀ a v, eligible a v → v.length+1 ≤ 5 → (loses a v ↔ listed a v) := by
  intro a v hv hn
  apply classifies hv
  obtain ⟨hl,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=3 ∨ v.length+1=4 ∨ v.length+1=5 := by omega
  rcases he with e|e|e
  · rw [e];exact row3a8n35 a (by omega) (by omega)
  · rw [e];exact row4a10n47 a (by omega) (by omega)
  · rw [e];exact row5a12n59 a (by omega) (by omega)

theorem verifyT_block :
    ∀ v, eligible 221 v → v.length+1=16 → [false,true,false,true] <:+ v →
      (loses 221 v ↔ listed 221 v) := by
  intro v hv he hs
  exact part_classify hv he hs pilot

end PathPeriods.BatchSmall
