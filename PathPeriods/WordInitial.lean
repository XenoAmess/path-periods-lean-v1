module

public import PathPeriods.WordCoefficient
public import PathPeriods.WordVertices
public import PathPeriods.WordRankCount

@[expose] public section
noncomputable section

namespace PathPeriods.WordInitial

open Word Inversions Polynomial

theorem number (w : W) : (cuts w).card = (w.map Prod.fst).count true + 1 := by
  induction w with
  | nil => simp [cuts]
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    have hn : w.length+1 ∉ cuts w := fun h => Nat.not_succ_le_self _ (WordCut.le h)
    cases s <;> simp [cuts,hn,ih]

theorem initial (a : ℕ) (w : W) (r : ℕ) :
    (0,r) ∈ intervals ((prepend a w).map Prod.fst) ↔
    (0 < r ∧ r ≤ a) ∨ ∃ j ∈ cuts w, r+j = a+w.length+1 := by
  rw [intervals_mem]
  simp only [prepend,List.map_append,List.map_replicate,List.length_append,
    List.length_replicate,List.length_map,true_or,true_and]
  by_cases hr : 0 < r ∧ r ≤ a
  · rw [List.getElem?_append_left (by simp; omega),List.getElem?_replicate,
      ite_eq_left (by omega)]
    simp [hr.1,hr.2,show r ≤ a+w.length+1 by omega]
  rw [or_iff_right hr]
  by_cases hr' : a < r
  · rw [List.getElem?_append_right (by simp; omega),List.length_replicate,List.getElem?_map]
    have he := WordCoefficient.locations w (r-1-a)
    constructor
    · rintro ⟨_,hu,hh⟩
      refine ⟨w.length-(r-1-a),(he.mpr ?_).2,by omega⟩
      rcases hh with h|h
      · exact Or.inl (by omega)
      · obtain ⟨⟨s,b⟩,hi,hs⟩ := Option.map_eq_some_iff.mp h
        exact Or.inr ⟨b,by simpa [show s = true from hs] using hi⟩
    · rintro ⟨j,hj,h⟩
      have := WordCut.le hj
      refine ⟨by omega,by omega,?_⟩
      have he' := he.mp ⟨by omega,by rwa [show w.length-(r-1-a) = j by omega]⟩
      rcases he' with he'|⟨b,hb⟩
      · exact Or.inl (by omega)
      · right
        simp [hb]
  · constructor
    · rintro ⟨h,_⟩
      omega
    · rintro ⟨j,hj,h⟩
      have := WordCut.le hj
      omega

theorem other (a : ℕ) (w : W) {l r : ℕ} (hl : 0 < l)
    (h : (l,r) ∈ intervals ((prepend a w).map Prod.fst)) :
    r-l ≤ w.length := by
  rw [intervals_mem] at h
  simp only [prepend,List.map_append,List.map_replicate,List.length_append,
    List.length_replicate,List.length_map] at h
  have hh := h.2.2.1.resolve_left hl.ne'
  by_contra! hbad
  rw [List.getElem?_append_left (by simp; omega),List.getElem?_replicate,
    ite_eq_left (by omega)] at hh
  contradiction

theorem specialize (b : Bool) (w : W) :
    (WordSub.neg 0 ((false,b)::w)).map (evalRingHom (1:ℂ)) =
      C (WordExtension.E w : ℂ) * (1-X)^((w.map Prod.fst).count true) := by
  rw [WordRankCount.specialize,number,Nat.add_sub_cancel]

end PathPeriods.WordInitial
