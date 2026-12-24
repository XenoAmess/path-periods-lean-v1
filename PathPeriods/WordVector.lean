module

public import PathPeriods.IdealCount

@[expose] public section

noncomputable section

namespace PathPeriods.WordVector

open scoped Classical
open Reverse

/-- Either orientation of an edge uses the strictness bit at its left endpoint. -/
def marks (w : Word.W) (i j : V (w.map Prod.fst)) : Bool :=
  (w[min i.val j.val]?.map Prod.snd).getD false

private def Edges (w : Word.W) (x : V (w.map Prod.fst) → ℕ) : Prop :=
  ∀ i j, edge (w.map Prod.fst) i j → x j + (marks w i j).toNat ≤ x i

private theorem shift_edge (s b : Bool) (w : Word.W) (i j : V (w.map Prod.fst)) :
    edge (((s,b) :: w).map Prod.fst) i.succ j.succ ↔ edge (w.map Prod.fst) i j := by
  simp only [edge, List.map_cons, Fin.val_succ, Nat.succ.injEq, List.getElem?_cons_succ]

private theorem shift_mark (s b : Bool) (w : Word.W) (i j : V (w.map Prod.fst)) :
    marks ((s,b) :: w) i.succ j.succ = marks w i j := by
  simp only [marks, Fin.val_succ, Nat.succ_min_succ, List.getElem?_cons_succ]

private theorem edges_cons (s b : Bool) (w : Word.W)
    (x : V (((s,b) :: w).map Prod.fst) → ℕ) :
    Edges ((s,b) :: w) x ↔
      (if s then x ((0 : V (w.map Prod.fst)).succ) + b.toNat ≤ x 0
        else x 0 + b.toNat ≤ x ((0 : V (w.map Prod.fst)).succ)) ∧
        Edges w (fun i => x i.succ) := by
  constructor
  · intro h
    constructor
    · cases s
      · exact h ((0 : V (w.map Prod.fst)).succ) 0 (.inr ⟨rfl,rfl⟩)
      · exact h 0 ((0 : V (w.map Prod.fst)).succ) (.inl ⟨rfl,rfl⟩)
    · intro i j hij
      have ht := h i.succ j.succ ((shift_edge s b w i j).mpr hij)
      rw [shift_mark] at ht
      exact ht
  · rintro ⟨h,ht⟩ i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [edge]
    · rename_i j
      intro hij
      have hj : j = (0 : V (w.map Prod.fst)) ∧ s = true := by
        simpa [edge, Fin.ext_iff] using hij
      obtain ⟨rfl,rfl⟩ := hj
      exact h
    · rename_i i
      intro hij
      have hi : i = (0 : V (w.map Prod.fst)) ∧ s = false := by
        simpa [edge, Fin.ext_iff] using hij
      obtain ⟨rfl,rfl⟩ := hi
      exact h
    · rename_i i j
      rw [shift_edge, shift_mark]
      exact ht i j

private theorem fits_edges (w : Word.W) (x : V (w.map Prod.fst) → ℕ) :
    Word.Fits w (List.ofFn x) ↔ Edges w x := by
  induction w with
  | nil => simp [Word.Fits, Edges, edge, V]
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    rw [edges_cons, ← ih]
    simp only [List.ofFn_succ, Word.Fits]

theorem fits_iff (w : Word.W) (x : V (w.map Prod.fst) → ℕ) :
    Word.Fits w (List.ofFn x) ↔
      IdealCount.Fits (edge (w.map Prod.fst)) (marks w) Finset.univ x := by
  rw [fits_edges]
  simp [IdealCount.Fits, Edges]

theorem mem_ofFn (w : Word.W) (N : ℕ) (x : V (w.map Prod.fst) → ℕ) :
    List.ofFn x ∈ Word.labels w N ↔
      x ∈ IdealCount.labels (edge (w.map Prod.fst)) (marks w) Finset.univ N := by
  rw [Word.labels, Finset.mem_filter, Count.mem_box, IdealCount.mem_labels,
    fits_iff, ← Fin.sum_ofFn x]
  refine ⟨And.right, ?_⟩
  rintro ⟨hf,rfl⟩
  exact ⟨⟨by simp, fun _ hx => List.le_sum_of_mem hx⟩, hf, rfl⟩

def vector {w : Word.W} {N : ℕ} (l : ↥(Word.labels w N)) :
    V (w.map Prod.fst) → ℕ :=
  fun i => l.val[i.val]'(by
    have hl := (Count.mem_box.mp (Finset.mem_filter.mp l.property).1).1
    rw [hl]
    simpa only [List.length_map] using i.isLt)

theorem ofFn_vector {w : Word.W} {N : ℕ} (l : ↥(Word.labels w N)) :
    List.ofFn (vector l) = l.val := by
  apply List.ext_getElem
  · have hl := (Count.mem_box.mp (Finset.mem_filter.mp l.property).1).1
    rw [List.length_ofFn, List.length_map, hl]
  · intro i hi hi'
    rw [List.getElem_ofFn]
    rfl

/-- Reading the list at vertex indices and tabulating the vector are inverse at every weight. -/
def labelEquiv (w : Word.W) (N : ℕ) :
    ↥(Word.labels w N) ≃
      ↥(IdealCount.labels (edge (w.map Prod.fst)) (marks w) Finset.univ N) where
  toFun l := ⟨vector l, (mem_ofFn w N _).mp (by rw [ofFn_vector]; exact l.property)⟩
  invFun x := ⟨List.ofFn x.val, (mem_ofFn w N _).mpr x.property⟩
  left_inv l := Subtype.ext (ofFn_vector l)
  right_inv x := Subtype.ext (List.ofFn_injective (ofFn_vector _))

theorem series (w : Word.W) :
    Word.F 0 w = IdealCount.F (edge (w.map Prod.fst)) (marks w) Finset.univ := by
  apply PowerSeries.ext
  intro N
  rw [Word.F, IdealCount.F, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have h := Fintype.card_congr (labelEquiv w N)
  rw [Fintype.card_coe, Fintype.card_coe] at h
  exact congrArg (fun n : ℕ => (n : ℂ)) h

theorem fits_weak (s : List Bool) (l : List ℕ) :
    Word.Fits (Word.weak s) l ↔ Fibres.Fits s l := by
  induction s generalizing l with
  | nil =>
    match l with
    | [] | [_] | _ :: _ :: _ => rfl
  | cons e s ih =>
    match l with
    | [] | [_] => rfl
    | x :: y :: t =>
      change Word.Fits ((e,false) :: Word.weak s) _ ↔ _
      rw [Word.Fits, Fibres.Fits, ih]
      rfl

theorem weak (s : List Bool) :
    Quasi.seq (Word.F 0 (Word.weak s)) = counts s := by
  funext N
  rw [Quasi.seq, Word.F, PowerSeries.coeff_mk, counts]
  have hl : (Word.weak s).length = s.length := by simp [Word.weak]
  simp only [Word.prepend, List.replicate_zero, List.nil_append, Word.labels, labels, hl, fits_weak]

end PathPeriods.WordVector
