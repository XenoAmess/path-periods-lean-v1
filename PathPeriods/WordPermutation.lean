module

public import PathPeriods.WordDescent

@[expose] public section
noncomputable section

namespace PathPeriods.WordPermutation

open Word WordRank WordExtension WordDescent
open scoped Classical

def perms (n : ℕ) (S : Finset ℕ) :=
  (List.range n).permutations.toFinset.filter (fun p => desc p = S)

def Perm (n : ℕ) (p : List ℕ) := p.Nodup ∧ p.toFinset = Finset.range n

variable {n : ℕ} {p : List ℕ}

theorem mem_perms {S : Finset ℕ} :
    p ∈ perms n S ↔ Perm n p ∧ desc p = S := by
  rw [perms,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
  refine and_congr_left' ?_
  constructor
  · intro hp
    exact ⟨hp.nodup_iff.mpr List.nodup_range, Finset.ext fun x => by
      rw [List.mem_toFinset,hp.mem_iff,List.mem_range,Finset.mem_range]⟩
  · rintro ⟨hn,he⟩
    exact (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr fun x => by
      rw [← List.mem_toFinset,he,Finset.mem_range,List.mem_range]

theorem size (hp : Perm n p) : p.length = n := by
  rw [← List.toFinset_card_of_nodup hp.1,hp.2,Finset.card_range]

theorem lt (hp : Perm n p) : ∀ x ∈ p, x < n := fun _ hx =>
  Finset.mem_range.mp (hp.2 ▸ List.mem_toFinset.mpr hx)

theorem closed (hp : Perm n p) : Perm n (rc n p) := by
  constructor
  · rw [rc,List.nodup_reverse,List.nodup_map_iff_inj_on hp.1]
    intro x hx y hy he
    have := lt hp x hx
    have := lt hp y hy
    omega
  · ext x
    rw [List.mem_toFinset,rc,List.mem_reverse,List.mem_map,Finset.mem_range]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have := lt hp y hy
      omega
    · intro hx
      refine ⟨n-1-x,?_,by omega⟩
      rw [← List.mem_toFinset,hp.2,Finset.mem_range]
      omega

theorem involution (hp : Perm n p) : rc n (rc n p) = p := by
  rw [rc,rc,List.map_reverse,List.reverse_reverse,List.map_map]
  conv_rhs => rw [← List.map_id (l:=p)]
  apply List.map_congr_left
  intro x hx
  have := lt hp x hx
  simp only [Function.comp_apply,id_eq]
  omega

/-- Reverse and complement the rank permutation. -/
theorem count (w : W) :
    E w = (perms (w.length+1) (positions w)).card := by
  rw [card]
  apply Finset.card_bij (fun l _ => rc (w.length+1) l)
  · intro l hl
    obtain ⟨hn,he,hw⟩ := mem.mp hl
    have hm : Perm (w.length+1) l := ⟨hn,he⟩
    exact mem_perms.mpr ⟨closed hm,(reverse_complement w (size hm) (lt hm)).mp hw⟩
  · intro l hl q hq he
    have h1 := mem.mp hl
    have h2 := mem.mp hq
    have hh := congrArg (rc (w.length+1)) he
    rwa [involution (p:=l) (n:=w.length+1) ⟨h1.1,h1.2.1⟩,
      involution (p:=q) (n:=w.length+1) ⟨h2.1,h2.2.1⟩] at hh
  · intro p hp
    obtain ⟨hm,hd⟩ := mem_perms.mp hp
    have hu := closed hm
    refine ⟨rc (w.length+1) p,mem.mpr ⟨hu.1,hu.2,?_⟩,involution hm⟩
    rw [reverse_complement w (size hu) (lt hu),involution hm,hd]

end PathPeriods.WordPermutation
