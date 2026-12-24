module

public import PathPeriods.WordRankSplit

@[expose] public section
noncomputable section

namespace PathPeriods.WordExtension

open Word WordRank Reverse
open scoped Classical

/-- A linear extension assigns distinct ranks in the prescribed order on
the transitive closure of the directed path. Ranks begin at zero. -/
def extensions (s : List Bool) : Finset (Equiv.Perm (V s)) :=
  Finset.univ.filter fun f => ∀ i j, Relation.TransGen (edge s) i j → f i < f j

def E (w : W) := (extensions (w.map Prod.fst)).card

def Respects (s : List Bool) (f : V s → ℕ) :=
  ∀ i j, edge s i j → f i < f j

private theorem head (s : List Bool) (b : Bool) (f : V (b::s) → ℕ) :
    Respects (b::s) f ↔
      (if b then f 0 < f ((0 : V s).succ) else f ((0 : V s).succ) < f 0) ∧
        Respects s (fun i => f i.succ) := by
  have step (i j : V s) : edge (b::s) i.succ j.succ ↔ edge s i j := by
    simp [edge]
  constructor
  · intro h
    constructor
    · cases b
      · exact h _ _ (.inr ⟨rfl,rfl⟩)
      · exact h _ _ (.inl ⟨rfl,rfl⟩)
    · exact fun i j hij => h _ _ ((step i j).mpr hij)
  · rintro ⟨h,h'⟩ i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [edge] at hij
    · rename_i j
      have hj : j = (0 : V s) ∧ b = true := by
        simp [edge] at hij
        exact hij
      obtain ⟨rfl,rfl⟩ := hj
      exact h
    · rename_i i
      have hi : i = (0 : V s) ∧ b = false := by
        simp [edge] at hij
        exact hij
      obtain ⟨rfl,rfl⟩ := hi
      exact h
    · exact h' _ _ ((step _ _).mp hij)

theorem order (w : W) (f : V (w.map Prod.fst) → ℕ) (hf : Function.Injective f) :
    Accept w (List.ofFn f) ↔ Respects (w.map Prod.fst) f := by
  induction w with
  | nil => simp [Accept,Respects,edge,V]
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    have ht : Function.Injective (fun i : V (w.map Prod.fst) => f i.succ) :=
      hf.comp (Fin.succ_injective _)
    have ne : f 0 ≠ f ((0 : V (w.map Prod.fst)).succ) := hf.ne (by simp)
    change _ ↔ Respects (s :: w.map Prod.fst) f
    rw [head,← ih (fun i => f i.succ) ht]
    simp only [List.ofFn_succ,Accept]
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    rw [lt_iff_le_and_ne,and_iff_left ne]

def row {s : List Bool} (f : Equiv.Perm (V s)) := List.ofFn fun i => (f i).val

theorem mem_ext {w : W} {f : Equiv.Perm (V (w.map Prod.fst))} :
    f ∈ extensions (w.map Prod.fst) ↔ Accept w (row f) := by
  rw [extensions,Finset.mem_filter,and_iff_right (Finset.mem_univ _),row,
    order w (fun i => (f i).val) (Fin.val_injective.comp f.injective)]
  constructor
  · exact fun h i j hij => h i j (.single hij)
  · intro h i j hij
    induction hij with
    | single he => exact h _ _ he
    | tail _ he ih => exact lt_trans ih (h _ _ he)

theorem row_inj {s : List Bool} {f g : Equiv.Perm (V s)} (h : row f = row g) : f = g :=
  Equiv.ext fun i => Fin.ext (congrFun (List.ofFn_injective h) i)

theorem row_image {s : List Bool} (f : Equiv.Perm (V s)) :
    (row f).Nodup ∧ (row f).toFinset = Finset.range (s.length+1) := by
  refine ⟨List.nodup_ofFn.mpr (Fin.val_injective.comp f.injective),?_⟩
  ext x
  rw [row,List.mem_toFinset,List.mem_ofFn,Finset.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact (f i).isLt
  · intro hx
    exact ⟨f.symm ⟨x,hx⟩,by simp⟩

private theorem as_fn {l : List ℕ} {n : ℕ} (h : l.length = n) :
    ∃ f : Fin n → ℕ, List.ofFn f = l := by
  subst n
  exact ⟨l.get,l.ofFn_get⟩

theorem row_surj {s : List Bool} {l : List ℕ} (hn : l.Nodup)
    (he : l.toFinset = Finset.range (s.length+1)) :
    ∃ f : Equiv.Perm (V s), row f = l := by
  have hl : l.length = s.length+1 := by
    rw [← List.toFinset_card_of_nodup hn,he,Finset.card_range]
  obtain ⟨g,rfl⟩ := as_fn hl
  have hg (i : V s) : g i < s.length+1 := Finset.mem_range.mp
    (he ▸ List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  let f : V s → V s := fun i => ⟨g i,hg i⟩
  have hi : Function.Injective f := fun _ _ hij =>
    (List.nodup_ofFn.mp hn) (congrArg Fin.val hij)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),rfl⟩

theorem card (w : W) : E w = (ranks (Finset.range (w.length+1)) w).card := by
  unfold E
  rw [show w.length+1 = (w.map Prod.fst).length+1 by simp]
  apply Finset.card_bij (fun f _ => row f)
  · exact fun f hf => mem.mpr ⟨(row_image f).1,(row_image f).2,mem_ext.mp hf⟩
  · exact fun _ _ _ _ h => row_inj h
  · intro l h
    obtain ⟨hn,he,hw⟩ := mem.mp h
    obtain ⟨f,rfl⟩ := row_surj (s:=w.map Prod.fst) hn he
    exact ⟨f,mem_ext.mpr hw,rfl⟩

end PathPeriods.WordExtension
