module

public import PathPeriods.Geometry
public import PathPeriods.Intervals
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace PathPeriods.PathGeometry

open Geometry Intervals

abbrev V (a b c : ℕ) := Fin (a+b+c+1)

/-- Edge positions are one-based. The underlying vertices start at zero. -/
def edge (a b c : ℕ) (i j : V a b c) : Prop :=
  (i.val+1 = j.val ∧ ¬ minus a b (i.val+1)) ∨
  (j.val+1 = i.val ∧ minus a b (j.val+1))

variable {a b c l r : ℕ}

def segment (a b c l r : ℕ) : Finset (V a b c) :=
  Finset.univ.filter (fun i => l ≤ i.val+1 ∧ i.val+1 ≤ r)

theorem mem_segment (i : V a b c) :
    i ∈ segment a b c l r ↔ l ≤ i.val+1 ∧ i.val+1 ≤ r := by simp [segment]

theorem segment_card (hl : 1 ≤ l) (hr : r ≤ a+b+c+1) :
    (segment a b c l r).card = (block l r).length := by
  rw [← List.toFinset_card_of_nodup (block_nodup l r)]
  apply Finset.card_bij (fun i _ => i.val+1)
  · intro i hi
    rw [List.mem_toFinset, block_mem]
    exact (mem_segment i).mp hi
  · intro i _ j _ hij
    exact Fin.ext (Nat.succ.inj hij)
  · intro i hi
    rw [List.mem_toFinset, block_mem,inside] at hi
    exact ⟨⟨i-1, by omega⟩, (mem_segment _).mpr (by simp; omega), by simp; omega⟩

theorem segment_ideal (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ a+b+c+1) :
    Ideal (edge a b c) (segment a b c l r) ↔ ideal a b c l r := by
  rw [endpoints hl hlr hr]
  constructor
  · intro h
    constructor
    · by_contra! ht
      let i : V a b c := ⟨l-2, by omega⟩
      let j : V a b c := ⟨l-1, by omega⟩
      have hij : edge a b c i j := .inl ⟨by simp [i,j]; omega, by
        rw [show i.val+1 = l-1 by simp [i]; omega]
        exact ht.2⟩
      have hh := (mem_segment i).mp (h i j hij ((mem_segment j).mpr (by simp [j]; omega)))
      simp [i] at hh
      omega
    · by_contra! ht
      let i : V a b c := ⟨r, by omega⟩
      let j : V a b c := ⟨r-1, by omega⟩
      have hij : edge a b c i j := .inr ⟨by simp [i,j]; omega, by
        rw [show j.val+1 = r by simp [j]; omega]
        exact ht.2⟩
      have hh := (mem_segment i).mp (h i j hij ((mem_segment j).mpr (by simp [j]; omega)))
      simp [i] at hh
  · intro h i j he hj
    rw [mem_segment] at hj ⊢
    unfold edge minus at he
    unfold minus at h
    omega

theorem connected_segment (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ a+b+c+1) :
    Connected (edge a b c) (segment a b c l r) := by
  intro P hp
  let u : V a b c := ⟨l-1, by omega⟩
  have go (n : ℕ) (hn : n < a+b+c+1) (h₁ : l ≤ n+1) (h₂ : n+1 ≤ r) :
      P u ↔ P ⟨n,hn⟩ := by
    induction n with
    | zero =>
      rw [show u = (⟨0,hn⟩ : V a b c) by apply Fin.ext; simp [u]; omega]
    | succ n ih =>
      by_cases he : l = n+2
      · rw [show u = (⟨n+1,hn⟩ : V a b c) by apply Fin.ext; simp [u]; omega]
      let i : V a b c := ⟨n,by omega⟩
      let j : V a b c := ⟨n+1,hn⟩
      have hi : i ∈ segment a b c l r := (mem_segment _).mpr (by simp [i]; omega)
      have hj : j ∈ segment a b c l r := (mem_segment _).mpr (by simp [j]; omega)
      apply (ih (by omega) (by omega) (by omega)).trans
      by_cases h : minus a b (n+1)
      · exact (hp j i (.inr ⟨rfl,h⟩) hj hi).symm
      · exact hp i j (.inl ⟨rfl,h⟩) hi hj
  intro i hi j hj h
  rw [mem_segment] at hi hj
  exact (go j.val j.isLt hj.1 hj.2).mp ((go i.val i.isLt hi.1 hi.2).mpr h)

theorem exists_segment {I : Finset (V a b c)} (hne : I.Nonempty)
    (hc : Connected (edge a b c) I) :
    ∃ l r, 1 ≤ l ∧ l ≤ r ∧ r ≤ a+b+c+1 ∧ I = segment a b c l r := by
  let i := I.min' hne
  let j := I.max' hne
  have hi : i ∈ I := I.min'_mem hne
  have hj : j ∈ I := I.max'_mem hne
  have hij : i.val ≤ j.val := I.min'_le j hj
  refine ⟨i.val+1,j.val+1, by omega,by omega,by omega,?_⟩
  ext k
  rw [mem_segment]
  constructor
  · intro hk
    have h₁ : i.val ≤ k.val := I.min'_le k hk
    have h₂ : k.val ≤ j.val := I.le_max' k hk
    omega
  · intro h
    by_contra hn
    have left (u : V a b c) (hu : u ∈ I) : u.val ≠ k.val :=
      fun he => hn (Fin.ext he ▸ hu)
    have h₀ := left i hi
    have hcut : ∀ u v, edge a b c u v → u ∈ I → v ∈ I →
        (u.val < k.val ↔ v.val < k.val) := by
      intro u v huv hu hv
      have h₁ := left u hu
      have h₂ := left v hv
      unfold edge at huv
      omega
    have hh := hc (fun u => u.val < k.val) hcut i hi j hj (by omega)
    omega

theorem clears_iff {d : ℕ} :
    (∀ x : V a b c → ℝ, Vertex (edge a b c) x → Clears d x) ↔
    (∀ k, hasSize a b c k → k ∣ d) := by
  rw [clears_vertices_iff]
  constructor
  · rintro h k ⟨l,r,hl,hlr,hr,hi,rfl⟩
    have hne : (segment a b c l r).Nonempty := by
      exact ⟨⟨l-1,by omega⟩, (mem_segment _).mpr (by simp; omega)⟩
    rw [← segment_card hl hr]
    exact h _ hne ((segment_ideal hl hlr hr).mpr hi) (connected_segment hl hlr hr)
  · intro h I hne hi hc
    obtain ⟨l,r,hl,hlr,hr,rfl⟩ := exists_segment hne hc
    exact h _ ⟨l,r,hl,hlr,hr,(segment_ideal hl hlr hr).mp hi,(segment_card hl hr).symm⟩

end PathPeriods.PathGeometry
