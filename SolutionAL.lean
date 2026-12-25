module

public import PathPeriods.SearchRegion

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open SearchIndex SearchRegion

theorem verifyAL_partition :
    (∀ a v, eligible a v → (loses a v ↔ listed a v)) ↔
    (∀ a v, eligible a v → v.length+1 ≤ 5 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 6 ≤ v.length+1 → v.length+1 ≤ 12 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 13 ≤ v.length+1 → v.length+1 ≤ 14 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 15 ≤ v.length+1 → v.length+1 ≤ 15 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 16 ≤ v.length+1 → v.length+1 ≤ 16 → 34 ≤ a → a < 115 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 16 ≤ v.length+1 → v.length+1 ≤ 16 → 115 ≤ a → a < 178 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 16 ≤ v.length+1 → v.length+1 ≤ 16 → 178 ≤ a → a < 225 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 17 ≤ v.length+1 → v.length+1 ≤ 20 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 21 ≤ v.length+1 → v.length+1 ≤ 24 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 25 ≤ v.length+1 → v.length+1 ≤ 27 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 28 ≤ v.length+1 → v.length+1 ≤ 29 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 30 ≤ v.length+1 → v.length+1 ≤ 30 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 31 ≤ v.length+1 → v.length+1 ≤ 31 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 32 ≤ v.length+1 → v.length+1 ≤ 32 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 33 ≤ v.length+1 → v.length+1 ≤ 33 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 34 ≤ v.length+1 → v.length+1 ≤ 34 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 35 ≤ v.length+1 → v.length+1 ≤ 35 → (loses a v ↔ listed a v)) ∧
    (∀ a v, eligible a v → 36 ≤ v.length+1 → v.length+1 ≤ 36 → (loses a v ↔ listed a v)) := by
  constructor
  · intro h
    exact ⟨fun a v hv _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ _ _ => h a v hv,
      fun a v hv _ _ _ _ => h a v hv,
      fun a v hv _ _ _ _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ => h a v hv,
      fun a v hv _ _ => h a v hv⟩
  rintro ⟨hT,hU,hV,hX,hZ,hAA,hAB,hW,hY,hAC,hAD,hAE,hAF,hAG,hAH,hAI,hAJ,hAK⟩ a v hv
  have hbound := hv
  obtain ⟨hl,hu,ha,hb,_,_⟩ := hbound
  by_cases cT : v.length+1 ≤ 5
  · exact hT a v hv (by omega)
  by_cases cU : v.length+1 ≤ 12
  · exact hU a v hv (by omega) (by omega)
  by_cases cV : v.length+1 ≤ 14
  · exact hV a v hv (by omega) (by omega)
  by_cases cX : v.length+1 ≤ 15
  · exact hX a v hv (by omega) (by omega)
  by_cases cZ : v.length+1 ≤ 16 ∧ a < 115
  · exact hZ a v hv (by omega) (by omega) (by omega) (by omega)
  by_cases cAA : v.length+1 ≤ 16 ∧ a < 178
  · exact hAA a v hv (by omega) (by omega) (by omega) (by omega)
  by_cases cAB : v.length+1 ≤ 16 ∧ a < 225
  · exact hAB a v hv (by omega) (by omega) (by omega) (by omega)
  by_cases cW : v.length+1 ≤ 20
  · exact hW a v hv (by omega) (by omega)
  by_cases cY : v.length+1 ≤ 24
  · exact hY a v hv (by omega) (by omega)
  by_cases cAC : v.length+1 ≤ 27
  · exact hAC a v hv (by omega) (by omega)
  by_cases cAD : v.length+1 ≤ 29
  · exact hAD a v hv (by omega) (by omega)
  by_cases cAE : v.length+1 ≤ 30
  · exact hAE a v hv (by omega) (by omega)
  by_cases cAF : v.length+1 ≤ 31
  · exact hAF a v hv (by omega) (by omega)
  by_cases cAG : v.length+1 ≤ 32
  · exact hAG a v hv (by omega) (by omega)
  by_cases cAH : v.length+1 ≤ 33
  · exact hAH a v hv (by omega) (by omega)
  by_cases cAI : v.length+1 ≤ 34
  · exact hAI a v hv (by omega) (by omega)
  by_cases cAJ : v.length+1 ≤ 35
  · exact hAJ a v hv (by omega) (by omega)
  exact hAK a v hv (by omega) (by omega)

theorem verifyAL_losses :
    (∀ a v, eligible a v → (loses a v ↔ listed a v)) ↔
    {p : ℕ × List Bool | eligible p.1 p.2 ∧ loses p.1 p.2} =
      {((44 : ℕ),List.replicate 7 true),((134 : ℕ),List.replicate 25 true)} := by
  constructor
  · intro h
    ext ⟨a,v⟩
    simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨he,hx⟩
      exact (h a v he).mp hx
    · intro hl
      have he : eligible a v := by
        rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold eligible <;> decide +kernel
      exact ⟨he,(h a v he).mpr hl⟩
  · intro h a v he
    have e := Set.ext_iff.mp h (a,v)
    simpa only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq,
      he,true_and,listed] using e

theorem verifyAL_line :
    ∀ a v, listed a v → a = 5 * (v.length+1) + 4 := by
  rintro a v (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl

end PathPeriods.SearchBatch
