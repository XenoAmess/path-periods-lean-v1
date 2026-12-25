module

public import SolutionT
public import SolutionU
public import SolutionV
public import SolutionX
public import SolutionZ
public import SolutionAA
public import SolutionAB
public import SolutionW
public import SolutionY
public import SolutionAC
public import SolutionAD
public import SolutionAE
public import SolutionAF
public import SolutionAG
public import SolutionAH
public import SolutionAI
public import SolutionAJ
public import SolutionAK
public import SolutionAL

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open SearchIndex SearchRegion

theorem all_pairs :
    ∀ a v, eligible a v → (loses a v ↔ listed a v) :=
  verifyAL_partition.mpr ⟨BatchSmall.verifyT_short,
    BatchMid.verifyU_band,
    SearchBatch.verifyV_band,
    SearchBatch.verifyX_band,
    SearchBatch.verifyZ_band,
    SearchBatch.verifyAA_band,
    SearchBatch.verifyAB_band,
    SearchBatch.verifyW_band,
    SearchBatch.verifyY_band,
    SearchBatch.verifyAC_band,
    SearchBatch.verifyAD_band,
    SearchBatch.verifyAE_band,
    SearchBatch.verifyAF_band,
    SearchBatch.verifyAG_band,
    SearchBatch.verifyAH_band,
    SearchBatch.verifyAI_band,
    SearchBatch.verifyAJ_band,
    SearchBatch.verifyAK_band⟩

theorem exactly_two :
    {p : ℕ × List Bool | eligible p.1 p.2 ∧ loses p.1 p.2} =
      {((44 : ℕ),List.replicate 7 true),((134 : ℕ),List.replicate 25 true)} :=
  verifyAL_losses.mp all_pairs

theorem on_line (a : ℕ) (v : List Bool) (he : eligible a v) (h : loses a v) :
    a = 5 * (v.length+1) + 4 :=
  verifyAL_line a v ((all_pairs a v he).mp h)

end PathPeriods.SearchBatch
