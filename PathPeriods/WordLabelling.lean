module

public import PathPeriods.MajorIndex

@[expose] public section
noncomputable section

namespace PathPeriods.WordLabelling

open Word MajorOrder Reverse WordExtension
open scoped Classical

abbrev Vertex (w : W) := V (w.map Prod.fst)

def Compatible (w : W) (ω : Vertex w → ℕ) :=
  ∀ i j, edge (w.map Prod.fst) i j → mark ω i j = WordVector.marks w i j

/-- Reverse the direction of exactly the strict edges to order the labels. -/
def flip (e : Bool × Bool) := if e.2 then !e.1 else e.1

def transport (w : W) : Vertex w ≃ V (w.map flip) :=
  finCongr (by simp)

theorem compatible (w : W) (f : Equiv.Perm (V (w.map flip)))
    (hf : f ∈ extensions (w.map flip)) :
    Compatible w (fun i => (f (transport w i)).val) := by
  have h (i j : Vertex w) (he : edge (w.map flip) (transport w i) (transport w j)) :
      (f (transport w i)).val < (f (transport w j)).val :=
    (Finset.mem_filter.mp hf).2 _ _ (.single he)
  intro i j hij
  rcases hij with ⟨ha,hs⟩|⟨ha,hs⟩
  · rw [List.getElem?_map] at hs
    obtain ⟨⟨s,b⟩,hb,hs⟩ := Option.map_eq_some_iff.mp hs
    change s = true at hs
    subst s
    rw [WordVector.marks,min_eq_left (by omega),hb]
    cases b
    · have ht := h i j (.inl ⟨ha,by
        change (w.map flip)[i.val]? = _
        rw [List.getElem?_map,hb]; rfl⟩)
      simp [mark,not_lt_of_ge ht.le]
    · have ht := h j i (.inr ⟨ha,by
        change (w.map flip)[i.val]? = _
        rw [List.getElem?_map,hb]; rfl⟩)
      simp [mark,ht]
  · rw [List.getElem?_map] at hs
    obtain ⟨⟨s,b⟩,hb,hs⟩ := Option.map_eq_some_iff.mp hs
    change s = false at hs
    subst s
    rw [WordVector.marks,min_eq_right (by omega),hb]
    cases b
    · have ht := h i j (.inr ⟨ha,by
        change (w.map flip)[j.val]? = _
        rw [List.getElem?_map,hb]; rfl⟩)
      simp [mark,not_lt_of_ge ht.le]
    · have ht := h j i (.inl ⟨ha,by
        change (w.map flip)[j.val]? = _
        rw [List.getElem?_map,hb]; rfl⟩)
      simp [mark,ht]

theorem exists_labels (w : W) :
    ∃ f : Vertex w ≃ Fin (w.length+1), Compatible w (fun i => (f i).val) := by
  have hp := WordRankCount.positive (weak (w.map flip))
  have he : (weak (w.map flip)).map Prod.fst = w.map flip := by simp [weak,Function.comp_def]
  unfold E at hp
  rw [he] at hp
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hp
  exact ⟨((transport w).trans f).trans (finCongr (by simp)),compatible w f hf⟩

theorem series (w : W) {ω : Vertex w → ℕ} (h : Compatible w ω) :
    F 0 w = IdealCount.F (edge (w.map Prod.fst)) (mark ω) Finset.univ := by
  rw [WordVector.series]
  apply PowerSeries.ext
  intro N
  have he : IdealCount.labels (edge (w.map Prod.fst)) (WordVector.marks w) Finset.univ N =
      IdealCount.labels (edge (w.map Prod.fst)) (mark ω) Finset.univ N := by
    ext x
    rw [IdealCount.mem_labels,IdealCount.mem_labels]
    unfold IdealCount.Fits
    constructor
    · rintro ⟨⟨hz,hf⟩,hs⟩
      exact ⟨⟨hz,fun i j hij => by rw [h i j hij]; exact hf i j hij⟩,hs⟩
    · rintro ⟨⟨hz,hf⟩,hs⟩
      exact ⟨⟨hz,fun i j hij => by rw [← h i j hij]; exact hf i j hij⟩,hs⟩
  rw [IdealCount.F,IdealCount.F,PowerSeries.coeff_mk,PowerSeries.coeff_mk,he]

theorem numerator (w : W) {ω : Vertex w → ℕ} (hi : Function.Injective ω)
    (h : Compatible w ω) :
    P 0 w = MajorIndex.enumerator (edge (w.map Prod.fst)) ω w.length := by
  have he := WordSeries.series 0 w
  rw [Nat.zero_add,series w h,MajorIndex.formula (n:=w.length) (by simp [Vertex,V]) hi
    (fun i => by simp [edge])] at he
  exact Polynomial.coe_injective ℂ he.symm

end PathPeriods.WordLabelling
