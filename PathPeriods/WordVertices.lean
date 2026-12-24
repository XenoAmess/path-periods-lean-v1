module

public import PathPeriods.WordGeometry
public import PathPeriods.Inversions
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

noncomputable section

namespace PathPeriods.WordVertices

open Geometry Reverse WordGeometry

variable {s : List Bool} {l j : ℕ}

/-- The one-based interval from l+1 to j has zero-based support [l,j-1]. -/
theorem interval_iff :
    (l,j) ∈ (Inversions.intervals s).toFinset ↔
      l < j ∧ j ≤ s.length + 1 ∧ Ideal (edge s) (segment s l (j-1)) := by
  rw [List.mem_toFinset, Inversions.intervals_mem]
  refine and_congr_right fun h => and_congr_right fun hj => ?_
  rw [segment_ideal (by omega) (by omega), show j-1 = s.length ↔ j = s.length+1 by omega]

private theorem nonempty (h : l < j) (hj : j ≤ s.length+1) :
    (segment s l (j-1)).Nonempty :=
  ⟨⟨l,by omega⟩, (mem_segment _).mpr ⟨le_rfl, by change l ≤ j-1; omega⟩⟩

/-- Map an admissible interval to its normalized indicator in the closed slice. -/
def toVertex (s : List Bool) (p : (Inversions.intervals s).toFinset) :
    {x : V s → ℝ // Vertex (edge s) x} :=
  ⟨normalized (segment s p.val.1 (p.val.2-1)), by
    obtain ⟨h,hj,hi⟩ := interval_iff.mp p.property
    exact normalized_vertex (nonempty h hj) hi
      (connected_segment (Nat.le_sub_one_of_lt h) (Nat.sub_le_iff_le_add.mpr hj))⟩

theorem support (s : List Bool) (p : (Inversions.intervals s).toFinset) :
    supp (toVertex s p).val = segment s p.val.1 (p.val.2-1) := by
  obtain ⟨h,hj,_⟩ := interval_iff.mp p.property
  have hpos : (0 : ℝ) < (segment s p.val.1 (p.val.2-1)).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (nonempty h hj))
  ext i
  rw [mem_supp]
  by_cases hi : i ∈ segment s p.val.1 (p.val.2-1) <;> simp [toVertex,normalized,hi,hpos]

private theorem endpoints {a b : ℕ} (h : l < j) (hj : j ≤ s.length+1)
    (hab : a < b) (he : segment s l (j-1) = segment s a (b-1)) : a ≤ l ∧ j ≤ b := by
  have sub (i : V s) (hi : l ≤ i.val ∧ i.val ≤ j-1) : a ≤ i.val ∧ i.val ≤ b-1 := by
    rw [← mem_segment, ← he, mem_segment]
    exact hi
  have h₁ : a ≤ l := (sub ⟨l,by omega⟩ ⟨le_rfl,by change l ≤ j-1; omega⟩).1
  have h₂ : j-1 ≤ b-1 := (sub ⟨j-1,by omega⟩ ⟨by change l ≤ j-1; omega,le_rfl⟩).2
  omega

theorem bijective (s : List Bool) : Function.Bijective (toVertex s) := by
  constructor
  · intro p q he
    have hs := congrArg (fun x => supp x.val) he
    rw [support, support] at hs
    obtain ⟨hp,hp',_⟩ := interval_iff.mp p.property
    obtain ⟨hq,hq',_⟩ := interval_iff.mp q.property
    obtain ⟨h₁,h₂⟩ := endpoints hp hp' hq hs
    obtain ⟨h₃,h₄⟩ := endpoints hq hq' hp hs.symm
    exact Subtype.ext (Prod.ext (le_antisymm h₃ h₁) (le_antisymm h₂ h₄))
  · rintro ⟨x,hx⟩
    obtain ⟨l,r,hlr,hr,he⟩ := exists_segment (support_nonempty hx.1) (vertex_connected hx)
    have hi := support_ideal hx.1.1
    rw [he] at hi
    refine ⟨⟨(l,r+1),interval_iff.mpr ⟨by omega,by omega,hi⟩⟩,Subtype.ext ?_⟩
    change normalized (segment s l r) = x
    rw [← he, ← vertex_normalized hx]

theorem count (s : List Bool) :
    Nat.card {x : V s → ℝ // Vertex (edge s) x} = s.length + 1 + Inversions.I s := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective s)), Nat.card_eq_finsetCard,
    List.toFinset_card_of_nodup (Inversions.intervals_nodup s), Inversions.intervals_length]

end PathPeriods.WordVertices
