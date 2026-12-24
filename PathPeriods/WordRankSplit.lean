module

public import PathPeriods.WordRank

@[expose] public section
noncomputable section

namespace PathPeriods.WordRankSplit

open Word WordRank
open scoped Classical

/-- Choose the ranks of the right block and order just that block.
The left block is forced to be increasing. -/
def pairs (S : Finset ℕ) (w : W) :=
  (S.powersetCard (w.length+1)).sigma fun T => ranks T w

def merge (S : Finset ℕ) (u : Σ _ : Finset ℕ, List ℕ) :=
  (S \ u.1).sort (· ≤ ·) ++ u.2

def both (S : Finset ℕ) (a : ℕ) (b : Bool) (w : W) :=
  ranks S (prepend a ((false,b)::w)) ∪ ranks S (prepend (a+1) w)

theorem mem_both {S : Finset ℕ} {a : ℕ} {b : Bool} {w : W} {p q : List ℕ}
    (hp : p.length = a+1) :
    p++q ∈ both S a b w ↔ (p++q).Nodup ∧ (p++q).toFinset = S ∧
      p.Pairwise (· ≤ ·) ∧ Accept w q := by
  rw [both,Finset.mem_union,mem,mem,← alternatives a b w q hp]
  tauto

theorem disjoint (S : Finset ℕ) (a : ℕ) (b : Bool) (w : W) :
    Disjoint (ranks S (prepend a ((false,b)::w))) (ranks S (prepend (a+1) w)) :=
  Finset.disjoint_left.mpr fun l h k =>
    exclusive a b w l (mem.mp h).2.2 (mem.mp k).2.2

variable {a : ℕ} {S : Finset ℕ} {w : W} {u v : Σ _ : Finset ℕ, List ℕ}

private theorem size (h : S.card = a+w.length+2) (hu : u ∈ pairs S w) :
    ((S \ u.1).sort (· ≤ ·)).length = a+1 := by
  obtain ⟨ht,hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hu).1
  rw [Finset.length_sort,Finset.card_sdiff_of_subset ht,h,hc]
  omega

theorem into (b : Bool) (h : S.card = a+w.length+2) (hu : u ∈ pairs S w) :
    merge S u ∈ both S a b w := by
  rw [merge,mem_both (size h hu)]
  obtain ⟨ht,hl⟩ := Finset.mem_sigma.mp hu
  have hs := (Finset.mem_powersetCard.mp ht).1
  obtain ⟨hn,he,hw⟩ := mem.mp hl
  refine ⟨List.nodup_append.mpr ⟨Finset.sort_nodup _ _,hn,?_⟩,?_,Finset.pairwise_sort _ _,hw⟩
  · intro x hx y hy eq
    subst y
    have hi := List.mem_toFinset.mpr hy
    rw [he] at hi
    have hj := List.mem_toFinset.mpr hx
    rw [Finset.sort_toFinset] at hj
    exact (Finset.mem_sdiff.mp hj).2 hi
  · rw [List.toFinset_append,Finset.sort_toFinset,he,Finset.sdiff_union_of_subset hs]

theorem inj (h : S.card = a+w.length+2) (hu : u ∈ pairs S w) (hv : v ∈ pairs S w)
    (eq : merge S u = merge S v) : u = v := by
  have he := (List.append_inj eq ((size h hu).trans (size h hv).symm)).2
  have eu := (mem.mp (Finset.mem_sigma.mp hu).2).2.1
  have ev := (mem.mp (Finset.mem_sigma.mp hv).2).2.1
  have ht := eu.symm.trans ((congrArg List.toFinset he).trans ev)
  exact Sigma.ext ht (heq_of_eq he)

theorem onto (b : Bool) (h : S.card = a+w.length+2) {l : List ℕ}
    (hl : l ∈ both S a b w) : ∃ u ∈ pairs S w, merge S u = l := by
  have hn : l.Nodup ∧ l.toFinset = S := by
    rcases Finset.mem_union.mp hl with hm|hm <;> exact ⟨(mem.mp hm).1,(mem.mp hm).2.1⟩
  have hl' : l.length = a+w.length+2 := by
    rw [← List.toFinset_card_of_nodup hn.1,hn.2,h]
  let p := l.take (a+1)
  let q := l.drop (a+1)
  have ep : p.length = a+1 := by simp [p,hl',Nat.min_eq_left (show a+1 ≤ a+w.length+2 by omega)]
  have eq : p ++ q = l := List.take_append_drop _ _
  rw [← eq,mem_both ep] at hl
  obtain ⟨nd,he,hs,hw⟩ := hl
  obtain ⟨dp,dq,hd⟩ := List.nodup_append.mp nd
  rw [List.toFinset_append] at he
  have sub : q.toFinset ⊆ S := he ▸ Finset.subset_union_right
  refine ⟨⟨q.toFinset,q⟩,Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨sub,?_⟩,
    mem.mpr ⟨dq,rfl,hw⟩⟩,?_⟩
  · exact (List.toFinset_card_of_nodup dq).trans (length hw)
  · have ec : S \ q.toFinset = p.toFinset := by
      ext x
      rw [← he,Finset.mem_sdiff,Finset.mem_union]
      simp only [List.mem_toFinset]
      exact ⟨fun h => h.1.resolve_right h.2,fun hx => ⟨Or.inl hx,fun hy => hd x hx x hy rfl⟩⟩
    change (S \ q.toFinset).sort (· ≤ ·) ++ q = l
    rw [ec,(List.toFinset_sort _ dp).mpr hs,eq]

theorem count (b : Bool) (h : S.card = a+w.length+2) :
    (ranks S (prepend a ((false,b)::w))).card + (ranks S (prepend (a+1) w)).card =
      ∑ T ∈ S.powersetCard (w.length+1), (ranks T w).card := by
  rw [← Finset.card_union_of_disjoint (disjoint S a b w),← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun u _ => merge S u)
  · exact fun _ hu => into b h hu
  · exact fun _ hu _ hv => inj h hu hv
  · intro l hl
    obtain ⟨u,hu,he⟩ := onto b h hl
    exact ⟨u,hu,he⟩

end PathPeriods.WordRankSplit
