module

public import PathPeriods.Word

@[expose] public section

namespace PathPeriods.WordGeometry

open Geometry Reverse

variable {s : List Bool} {l r k : ℕ}

/-- A closed interval of vertices in the zero-based coordinates of the sign list. -/
def segment (s : List Bool) (l r : ℕ) : Finset (V s) :=
  Finset.univ.filter (fun i => l ≤ i.val ∧ i.val ≤ r)

theorem mem_segment (i : V s) :
    i ∈ segment s l r ↔ l ≤ i.val ∧ i.val ≤ r := by simp [segment]

theorem segment_card (hr : r ≤ s.length) :
    (segment s l r).card = r+1-l := by
  rw [← Intervals.block_length, ← List.toFinset_card_of_nodup (Intervals.block_nodup l r)]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    rw [List.mem_toFinset, Intervals.block_mem]
    exact (mem_segment i).mp hi
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    rw [List.mem_toFinset, Intervals.block_mem, Intervals.inside] at hi
    exact ⟨⟨i, by omega⟩, (mem_segment _).mpr hi, rfl⟩

private theorem sign_cases {i : ℕ} (h : i < s.length) :
    s[i]? = some false ∨ s[i]? = some true := by
  rw [List.getElem?_eq_getElem h]
  cases s[i] <;> simp

/-- An interval is an ideal exactly when each existing boundary edge points out. -/
theorem segment_ideal (hlr : l ≤ r) (hr : r ≤ s.length) :
    Ideal (edge s) (segment s l r) ↔
      (l = 0 ∨ s[l-1]? = some false) ∧ (r = s.length ∨ s[r]? = some true) := by
  constructor
  · intro h
    constructor
    · by_cases hl : l = 0
      · exact .inl hl
      rcases sign_cases (s := s) (i := l-1) (by omega) with hf | ht
      · exact .inr hf
      let i : V s := ⟨l-1, by omega⟩
      let j : V s := ⟨l, by omega⟩
      have he : edge s i j := .inl ⟨by simp [i,j]; omega,ht⟩
      have hh := (mem_segment i).mp (h i j he ((mem_segment j).mpr ⟨le_rfl,hlr⟩))
      change l ≤ l-1 ∧ _ at hh
      omega
    · by_cases heq : r = s.length
      · exact .inl heq
      rcases sign_cases (s := s) (i := r) (by omega) with hf | ht
      · let i : V s := ⟨r+1, by omega⟩
        let j : V s := ⟨r, by omega⟩
        have he : edge s i j := .inr ⟨rfl,hf⟩
        have hh := (mem_segment i).mp (h i j he ((mem_segment j).mpr ⟨hlr,le_rfl⟩))
        change _ ∧ r+1 ≤ r at hh
        omega
      · exact .inr ht
  · rintro ⟨hl,hr'⟩ i j (⟨he,ht⟩ | ⟨he,hf⟩) hj
    · rw [mem_segment] at hj ⊢
      by_contra h
      have hleft := hl.resolve_left (by omega)
      rw [show l-1 = i.val by omega, ht] at hleft
      contradiction
    · rw [mem_segment] at hj ⊢
      by_contra h
      have hright := hr'.resolve_left (by omega)
      rw [show r = j.val by omega, hf] at hright
      contradiction

theorem connected_segment (hlr : l ≤ r) (hr : r ≤ s.length) :
    Connected (edge s) (segment s l r) := by
  intro P hp
  let u : V s := ⟨l, by omega⟩
  have go (n : ℕ) (hn : n < s.length+1) (h₁ : l ≤ n) (h₂ : n ≤ r) :
      P u ↔ P ⟨n,hn⟩ := by
    induction n with
    | zero =>
      rw [show u = (⟨0,hn⟩ : V s) by apply Fin.ext; simp [u]; omega]
    | succ n ih =>
      by_cases he : l = n+1
      · rw [show u = (⟨n+1,hn⟩ : V s) by apply Fin.ext; exact he]
      let i : V s := ⟨n,by omega⟩
      let j : V s := ⟨n+1,hn⟩
      have hi : i ∈ segment s l r := (mem_segment _).mpr (by simp [i]; omega)
      have hj : j ∈ segment s l r := (mem_segment _).mpr ⟨h₁,h₂⟩
      apply (ih (by omega) (by omega) (by omega)).trans
      rcases sign_cases (s := s) (i := n) (by omega) with hf | ht
      · exact (hp j i (.inr ⟨rfl,hf⟩) hj hi).symm
      · exact hp i j (.inl ⟨rfl,ht⟩) hi hj
  intro i hi j hj h
  rw [mem_segment] at hi hj
  exact (go j.val j.isLt hj.1 hj.2).mp ((go i.val i.isLt hi.1 hi.2).mpr h)

theorem exists_segment {I : Finset (V s)} (hne : I.Nonempty)
    (hc : Connected (edge s) I) :
    ∃ l r, l ≤ r ∧ r ≤ s.length ∧ I = segment s l r := by
  let i := I.min' hne
  let j := I.max' hne
  have hi : i ∈ I := I.min'_mem hne
  have hj : j ∈ I := I.max'_mem hne
  refine ⟨i.val,j.val,I.min'_le j hj,by omega,?_⟩
  ext k
  rw [mem_segment]
  constructor
  · exact fun hk => ⟨I.min'_le k hk, I.le_max' k hk⟩
  · intro h
    by_contra hn
    have avoid (u : V s) (hu : u ∈ I) : u.val ≠ k.val :=
      fun he => hn (Fin.ext he ▸ hu)
    have hcut : ∀ u v, edge s u v → u ∈ I → v ∈ I →
        (u.val < k.val ↔ v.val < k.val) := by
      intro u v huv hu hv
      have h₁ := avoid u hu
      have h₂ := avoid v hv
      unfold edge at huv
      omega
    have h₀ := avoid i hi
    have hh := hc (fun u => u.val < k.val) hcut i hi j hj (by omega)
    omega

theorem size_iff (s : List Bool) (k : ℕ) :
    Word.size s k ↔ ∃ I : Finset (V s),
      I.Nonempty ∧ Ideal (edge s) I ∧ Connected (edge s) I ∧ I.card = k := by
  constructor
  · rintro ⟨l,r,hlr,hr,hl,hr',rfl⟩
    exact ⟨segment s l r, ⟨⟨l, by omega⟩, (mem_segment _).mpr ⟨le_rfl,hlr⟩⟩,
      (segment_ideal hlr hr).mpr ⟨hl,hr'⟩, connected_segment hlr hr, segment_card hr⟩
  · rintro ⟨I,hne,hi,hc,rfl⟩
    obtain ⟨l,r,hlr,hr,rfl⟩ := exists_segment hne hc
    obtain ⟨hl,hr'⟩ := (segment_ideal hlr hr).mp hi
    exact ⟨l,r,hlr,hr,hl,hr',(segment_card hr).symm⟩

theorem size_iff_vertex (s : List Bool) (k : ℕ) :
    Word.size s k ↔ ∃ x : V s → ℝ, Vertex (edge s) x ∧ (supp x).card = k := by
  rw [size_iff]
  constructor
  · rintro ⟨I,hne,hi,hc,rfl⟩
    refine ⟨normalized I, normalized_vertex hne hi hc, congrArg Finset.card ?_⟩
    ext i
    have hpos : (0 : ℝ) < I.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    rw [mem_supp]
    by_cases h : i ∈ I
    · simp [normalized,h,hpos]
    · simp [normalized,h]
  · rintro ⟨x,hx,rfl⟩
    exact ⟨supp x, support_nonempty hx.1, support_ideal hx.1.1, vertex_connected hx, rfl⟩

theorem size_bounds (h : Word.size s k) : 0 < k ∧ k ≤ s.length+1 := by
  obtain ⟨l,r,hlr,hr,_,_,rfl⟩ := h
  omega

theorem size_full (s : List Bool) : Word.size s (s.length+1) :=
  ⟨0,s.length,Nat.zero_le _,le_rfl,.inl rfl,.inl rfl,rfl⟩

theorem D_pos (s : List Bool) : 0 < Word.D s := One.fold_pos _ _

theorem D_dvd_iff (s : List Bool) (t : ℕ) :
    Word.D s ∣ t ↔ ∀ k, Word.size s k → k ∣ t := by
  rw [Word.D, One.fold_dvd_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun h k hk => h k (size_bounds hk).1 (size_bounds hk).2 hk,
    fun h k _ _ hk => h k hk⟩

theorem size_dvd_D (h : Word.size s k) : k ∣ Word.D s :=
  (D_dvd_iff s _).mp (dvd_refl _) k h

theorem clears (s : List Bool) (t : ℕ) : Reverse.ClearsAll s t ↔ Word.D s ∣ t := by
  rw [ClearsAll, clears_vertices_iff, D_dvd_iff]
  constructor
  · intro h k hk
    obtain ⟨I,hne,hi,hc,rfl⟩ := (size_iff s k).mp hk
    exact h I hne hi hc
  · exact fun h I hne hi hc => h _ ((size_iff s _).mpr ⟨I,hne,hi,hc,rfl⟩)

theorem D_flip (s : List Bool) : Word.D (Reverse.flip s) = Word.D s := by
  have h (d : ℕ) : Word.D (Reverse.flip s) ∣ d ↔ Word.D s ∣ d := by
    rw [← clears, ← clears, Reverse.clears_iff]
  exact Nat.dvd_antisymm ((h _).mpr (dvd_refl _)) ((h _).mp (dvd_refl _))

end PathPeriods.WordGeometry
