module

public import PathPeriods.ExceptionalGeometry
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section

namespace PathPeriods.ExceptionalIdeals

open Geometry ExceptionalGeometry

/-- The two lists of short intervals, two overlapping intervals, valley, full path. -/
abbrev Idx (a k : ℕ) := Fin a ⊕ Fin k ⊕ Bool ⊕ Bool
variable {a k : ℕ}

abbrev pre (j : Fin a) : Idx a k := .inl j
abbrev suf (j : Fin k) : Idx a k := .inr (.inl j)
abbrev lhs : Idx a k := .inr (.inr (.inl false))
abbrev rhs : Idx a k := .inr (.inr (.inl true))
abbrev valley : Idx a k := .inr (.inr (.inr false))
abbrev whole : Idx a k := .inr (.inr (.inr true))

/-- Inclusive endpoints in the one-based convention of the paper. -/
def ends : Idx a k → ℕ × ℕ
  | .inl j => (1,j.val+1)
  | .inr (.inl j) => (a+2+k+1-j.val,a+2+k+1)
  | .inr (.inr (.inl false)) => (1,a+2)
  | .inr (.inr (.inl true)) => (a+2,a+2+k+1)
  | .inr (.inr (.inr false)) => (a+2,a+2)
  | .inr (.inr (.inr true)) => (1,a+2+k+1)

def gen (i : Idx a k) := PathGeometry.segment a 2 k (ends i).1 (ends i).2

theorem mem (i : Idx a k) (v : V a k) :
    v ∈ gen i ↔ (ends i).1 ≤ v.val+1 ∧ v.val+1 ≤ (ends i).2 :=
  PathGeometry.mem_segment _

theorem bounds (i : Idx a k) :
    1 ≤ (ends i).1 ∧ (ends i).1 ≤ (ends i).2 ∧ (ends i).2 ≤ a+2+k+1 ∧
    ((ends i).1 = 1 ∨ (ends i).1 = a+2 ∨ a+4 ≤ (ends i).1) ∧
    ((ends i).2 ≤ a ∨ (ends i).2 = a+2 ∨ (ends i).2 = a+2+k+1) := by
  rcases i with j|j|b|b <;> try cases b
  all_goals simp [ends]
  all_goals omega

def Good (I : Finset (V a k)) : Prop :=
  I.Nonempty ∧ Ideal (edge a k) I ∧ Connected (edge a k) I

theorem good (i : Idx a k) : Good (gen i) := by
  obtain ⟨hl,hlr,hr,hi⟩ := bounds i
  refine ⟨⟨⟨(ends i).1-1,by omega⟩,(mem i _).mpr (by simp only; omega)⟩,
    (segment_ideal hl hlr hr).mpr hi,(connected_iff _).mpr ?_⟩
  exact PathGeometry.connected_segment hl hlr hr

theorem subset (i j : Idx a k) :
    gen i ⊆ gen j ↔ (ends j).1 ≤ (ends i).1 ∧ (ends i).2 ≤ (ends j).2 := by
  obtain ⟨hl,hlr,hr,_⟩ := bounds i
  constructor
  · intro h
    have aux (v : V a k) := fun hv => (mem j v).mp (h ((mem i v).mpr hv))
    have h₁ := aux ⟨(ends i).1-1,by omega⟩ (by simp only; omega)
    have h₂ := aux ⟨(ends i).2-1,by omega⟩ (by simp only; omega)
    simp only at h₁ h₂
    omega
  · intro h v hv
    rw [mem] at hv ⊢
    omega

theorem injective : Function.Injective (gen (a:=a) (k:=k)) := by
  intro i j h
  have e := (subset i j).mp h.subset
  have f := (subset j i).mp h.symm.subset
  have he : ends i = ends j :=
    Prod.ext (by omega) (by omega)
  clear e f h
  rcases i with x|x|b|b <;> try cases b
  all_goals rcases j with y|y|c|c <;> try cases c
  all_goals simp only [ends,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq] at he ⊢
  all_goals omega

theorem exhaustive {I : Finset (V a k)} (h : Good I) : ∃ i : Idx a k, gen i = I := by
  obtain ⟨l,r,hl,hlr,hr,hi⟩ := PathGeometry.exists_segment h.1 ((connected_iff I).mp h.2.2)
  have hh := h.2.1
  rw [hi,segment_ideal hl hlr hr] at hh
  suffices ∃ i : Idx a k, ends i = (l,r) by
    obtain ⟨i,he⟩ := this
    exact ⟨i,by rw [gen,he,hi]⟩
  rcases hh with ⟨h|h|h,g|g|g⟩
  · exact ⟨pre ⟨r-1,by omega⟩,Prod.ext (by simp [ends,h]) (by simp [ends]; omega)⟩
  · exact ⟨lhs,by simp [ends,h,g]⟩
  · exact ⟨whole,by simp [ends,h,g]⟩
  · omega
  · exact ⟨valley,by simp [ends,h,g]⟩
  · exact ⟨rhs,by simp [ends,h,g]⟩
  · omega
  · omega
  · refine ⟨suf ⟨a+2+k+1-l,by omega⟩,?_⟩
    simp only [ends,Prod.mk.injEq]
    omega

def equiv (a k : ℕ) : Idx a k ≃ {I : Finset (V a k) // Good I} :=
  Equiv.ofBijective (fun i => ⟨gen i,good i⟩) (by
    constructor
    · exact fun _ _ h => injective (congrArg Subtype.val h)
    · rintro ⟨I,hI⟩
      obtain ⟨i,hi⟩ := exhaustive hI
      exact ⟨i,Subtype.ext hi⟩)

def size : Idx a k → ℕ
  | .inl j => j.val+1
  | .inr (.inl j) => j.val+1
  | .inr (.inr (.inl false)) => a+2
  | .inr (.inr (.inl true)) => k+2
  | .inr (.inr (.inr false)) => 1
  | .inr (.inr (.inr true)) => a+2+k+1

/-- A size-preserving enumeration, even if several sizes coincide. -/
theorem cardinality (i : Idx a k) : (gen i).card = size i := by
  obtain ⟨hl,_,hr,_⟩ := bounds i
  rw [gen,PathGeometry.segment_card hl hr,Intervals.block_length]
  rcases i with x|x|b|b <;> try cases b
  all_goals simp only [size,ends]; omega

theorem sizes (a k : ℕ) :
    ∃ e : Idx a k ≃ {I : Finset (V a k) // Good I}, ∀ i, (e i).val.card = size i :=
  ⟨equiv a k,cardinality⟩

theorem union_inter (a k : ℕ) :
    gen (a:=a) (k:=k) lhs ∪ gen rhs = gen whole ∧
    gen (a:=a) (k:=k) lhs ∩ gen rhs = gen valley := by
  constructor <;> ext v <;>
    simp only [Finset.mem_union,Finset.mem_inter,mem,lhs,rhs,whole,valley,ends] <;> omega

def Cross (i j : Idx a k) : Prop :=
  (gen i ∩ gen j).Nonempty ∧ ¬ gen i ⊆ gen j ∧ ¬ gen j ⊆ gen i

private theorem crossing {i j : Idx a k} (h : Cross i j) :
    (i = lhs ∧ j = rhs) ∨ (i = rhs ∧ j = lhs) := by
  obtain ⟨⟨v,hv⟩,hs,ht⟩ := h
  rw [Finset.mem_inter,mem,mem] at hv
  rw [subset] at hs ht
  rcases i with x|x|b|b <;> try cases b
  all_goals rcases j with y|y|c|c <;> try cases c
  all_goals simp only [ends] at hv hs ht
  all_goals first | omega | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩

theorem cross_iff (i j : Idx a k) :
    Cross i j ↔ (i = lhs ∧ j = rhs) ∨ (i = rhs ∧ j = lhs) := by
  have h : Cross (a:=a) (k:=k) lhs rhs := by
    rw [Cross,(union_inter a k).2,subset,subset]
    refine ⟨(good _).1,?_,?_⟩ <;> simp only [ends] <;> omega
  refine ⟨crossing,?_⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact h
  · exact ⟨by rw [Finset.inter_comm]; exact h.1,h.2.2,h.2.1⟩

end PathPeriods.ExceptionalIdeals
