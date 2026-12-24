module

public import PathPeriods.ShuffleSum
public import PathPeriods.TiedSlice

@[expose] public section
noncomputable section

namespace PathPeriods.WordJoin

open Word WordLabelling ChainGaps ChainAttach MajorOrder
open scoped Classical

private theorem shift {a : ℕ} (u : Fin (a+1) → ℕ) (z : ℕ) :
    good u z 0 ↔ after u z 0 ≤ u 0 ∧ good (fun i : Fin a => u i.succ) z 0 := by
  have he (i : Fin a) : after u z i.succ = after (fun j : Fin a => u j.succ) z i := by
    unfold after
    simp only [Fin.val_succ]
    split <;> split
    · rfl
    · omega
    · omega
    · rfl
  rw [good,Fin.forall_fin_succ]
  simp only [he,Pi.zero_apply,Nat.add_zero,good]

theorem prefix_iff {a : ℕ} (w : W) (u : Fin a → ℕ) (x : ℕ) (l : List ℕ) :
    Fits (prepend a w) (List.ofFn u ++ x::l) ↔ good u x 0 ∧ Fits w (x::l) := by
  induction a with
  | zero => simp [good,prepend]
  | succ a ih =>
    rw [WordRank.next,List.ofFn_succ,List.cons_append,shift]
    cases a with
    | zero =>
      simp [after,Fits,good,prepend]
    | succ m =>
      have he := ih (fun i => u i.succ)
      rw [List.ofFn_succ (f:=fun i : Fin (m+1) => u i.succ),List.cons_append] at he ⊢
      rw [Fits,he]
      simp [after,and_assoc]

def readRow {a : ℕ} {w : W} (p : Fin a ⊕ Vertex w → ℕ) :=
  List.ofFn (p ∘ Sum.inl) ++ List.ofFn (p ∘ Sum.inr)

variable {a : ℕ} {w : W} {ω : Vertex w → ℕ}

theorem mem (h : Compatible w ω) (N : ℕ) (p : Fin a ⊕ Vertex w → ℕ) :
    p ∈ IdealCount.labels (attach a 0 (Reverse.edge (w.map Prod.fst)))
      (mark (label a ω)) Finset.univ N ↔
      readRow (w:=w) p ∈ labels (prepend a w) N := by
  rw [IdealCount.mem_labels,WordConditional.mem_full,ChainAttach.fits,readRow,List.sum_append,
    List.sum_ofFn,List.sum_ofFn,Fintype.sum_sum_type]
  have he : IdealCount.Fits (Reverse.edge (w.map Prod.fst)) (mark ω) Finset.univ (p ∘ Sum.inr) ↔
      Fits w (List.ofFn (p ∘ Sum.inr)) := by
    rw [WordVector.fits_iff]
    simp only [IdealCount.Fits]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun hij => by rw [h i j hij]
  rw [he,List.ofFn_succ (f:=p ∘ Sum.inr),prefix_iff]
  rfl

theorem inj {p q : Fin a ⊕ Vertex w → ℕ}
    (h : readRow (w:=w) p = readRow (w:=w) q) : p=q := by
  obtain ⟨hl,hr⟩ := List.append_inj h (by simp)
  funext i
  cases i with
  | inl i => exact congrFun (List.ofFn_injective hl) i
  | inr i => exact congrFun (List.ofFn_injective hr) i

private theorem of_length {l : List ℕ} {n : ℕ} (hl : l.length = n) :
    ∃ f : Fin n → ℕ, List.ofFn f = l := by
  subst n
  exact ⟨l.get,l.ofFn_get⟩

theorem onto (a : ℕ) (w : W) {l : List ℕ} (h : Fits (prepend a w) l) :
    ∃ p : Fin a ⊕ Vertex w → ℕ, readRow (w:=w) p = l := by
  have hl := WordConditional.fits_length h
  simp only [prepend,List.length_append,List.length_replicate] at hl
  obtain ⟨u,hu⟩ := of_length (l:=l.take a) (n:=a) (by rw [List.length_take]; omega)
  obtain ⟨v,hv⟩ := of_length (l:=l.drop a) (n:=(w.map Prod.fst).length+1)
    (by rw [List.length_drop,List.length_map]; omega)
  refine ⟨Sum.elim u v,?_⟩
  change List.ofFn u ++ List.ofFn v = l
  rw [hu,hv,List.take_append_drop]

theorem series (h : Compatible w ω) (a : ℕ) :
    F a w = IdealCount.F (attach a 0 (Reverse.edge (w.map Prod.fst)))
      (mark (label a ω)) Finset.univ := by
  apply PowerSeries.ext
  intro N
  rw [F,IdealCount.F,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  symm
  apply congrArg (fun n : ℕ => (n : ℂ))
  apply Finset.card_bij (fun p _ => readRow (w:=w) p)
  · exact fun _ hp => (mem h N _).mp hp
  · exact fun _ _ _ _ he => inj he
  · intro l hl
    obtain ⟨p,rfl⟩ := onto a w (WordConditional.mem_full.mp hl).1
    exact ⟨p,(mem h N _).mpr hl,rfl⟩

end PathPeriods.WordJoin
