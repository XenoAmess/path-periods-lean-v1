module

public import PathPeriods.MidA
public import PathPeriods.MidB
public import PathPeriods.MidC
public import PathPeriods.MidD
public import PathPeriods.TopSlice

@[expose] public section
noncomputable section

namespace PathPeriods.BatchMid
open PathBatch SearchIndex SearchRegion

theorem verifyU_band :
    ∀ a v, eligible a v → 6 ≤ v.length+1 → v.length+1 ≤ 12 →
      (loses a v ↔ listed a v) := by
  intro a v hv h0 h1
  apply classifies hv
  obtain ⟨_,_,ha,hb,_,_⟩ := hv
  have he : v.length+1=6 ∨ v.length+1=7 ∨ v.length+1=8 ∨ v.length+1=9 ∨ v.length+1=10 ∨ v.length+1=11 ∨ v.length+1=12 := by omega
  rcases he with e|e|e|e|e|e|e
  · rw [e];exact row6a14n71 a (by omega) (by omega)
  · rw [e];exact row7a16n83 a (by omega) (by omega)
  · rw [e];exact row8a18n95 a (by omega) (by omega)
  · rw [e];exact row9a20n107 a (by omega) (by omega)
  · rw [e];exact row10a22n119 a (by omega) (by omega)
  · rw [e];exact row11a24n131 a (by omega) (by omega)
  · rw [e];exact row12a26n143 a (by omega) (by omega)

theorem verifyU_edge :
    ∀ v, eligible 504 v → v.length+1=36 → (loses 504 v ↔ listed 504 v) := by
  intro v hv he
  apply classifies hv
  rw [he]
  exact BatchTop.row36a504n1 _ (by decide) (by decide)

end PathPeriods.BatchMid
