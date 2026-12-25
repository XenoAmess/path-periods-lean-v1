module

public import PathPeriods.BatchRange

@[expose] public section
noncomputable section

namespace PathPeriods.PathBatch
open SearchIndex SearchRegion

/-- A fixed initial segment of minuses. -/
def delay : ℕ → Tree → Tree
  | 0,t => t
  | i+1,t => .put false (delay i t)

/-- Among k+d+1 positions, the first plus occurs in positions 0 through d. -/
def early (k : ℕ) : ℕ → Tree
  | 0 => .put true (few k true 1)
  | d+1 => .cat (.put false (early k d)) (.put true (few (k+d+1) true 1))

theorem delay_length {t : Tree} {k : ℕ} (ht : Same t k) (u : ℕ) :
    Same (delay u t) (k+u) := by
  induction u with
  | zero => exact ht
  | succ u ih => exact ih.put false

theorem early_length (k d : ℕ) : Same (early k d) (k+d+1) := by
  induction d with
  | zero => exact (few_length _ _ _).put true
  | succ d ih => exact (ih.put false).cat ((few_length _ _ _).put true)

theorem delay_mem {v : List Bool} {t : Tree} (u : ℕ) :
    v ∈ words (delay u t) ↔ ∃ y ∈ words t, v = List.replicate u false ++ y := by
  induction u generalizing v with
  | zero => simp [delay]
  | succ u ih =>
    rw [delay,words,List.mem_map,List.replicate_succ]
    constructor
    · rintro ⟨z,h,rfl⟩
      obtain ⟨y,hy,rfl⟩ := ih.mp h
      exact ⟨y,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,ih.mpr ⟨y,hy,rfl⟩,rfl⟩

theorem split_few {v : List Bool} (k d : ℕ) (hv : v ∈ words (few (k+d+1) false 2)) :
    v ∈ words (early k d) ∨ v ∈ words (delay (d+1) (few k false 2)) := by
  induction d generalizing v with
  | zero =>
    rw [few,words,List.mem_append] at hv
    exact hv.symm
  | succ d ih =>
    rw [few,words,List.mem_append] at hv
    rw [early,words,List.mem_append]
    rcases hv with h|h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact (ih hy).elim (fun e => .inl (.inl (List.mem_map_of_mem e)))
        (fun e => .inr (List.mem_map_of_mem e))
    · exact .inl (.inr h)

def After (m a u k : ℕ) :=
  ∀ v ∈ words (delay u (few k false 2)), v ≠ mono m → v ≠ skip m → Equal a v

theorem after_end (a u k : ℕ) (ha : k+u+2 < a) (hn : a+(k+u+1)+1 ≤ 541)
    (h : passes a (k+u+1) (delay u (few k false 2)) = true) : After (k+u+1) a u k :=
  fun _ hv hm hs => period (delay_length (few_length _ _ _) _) hv ha hn hm hs h

theorem after_step (a u k d : ℕ) (ha : k+d+1+u+2 < a)
    (hn : a+(k+d+1+u+1)+1 ≤ 541)
    (h : passes a (k+d+1+u+1) (delay u (early k d)) = true)
    (rest : After (k+d+1+u+1) a (u+(d+1)) k) : After (k+d+1+u+1) a u (k+d+1) := by
  intro v hv hm hs
  obtain ⟨y,hy,rfl⟩ := (delay_mem u).mp hv
  rcases split_few k d hy with he|he
  · exact period (delay_length (early_length _ _) u) ((delay_mem u).mpr ⟨y,he,rfl⟩)
      ha hn hm hs h
  · obtain ⟨z,hz,rfl⟩ := (delay_mem (d+1)).mp he
    apply rest _ _ hm hs
    rw [delay_mem]
    exact ⟨z,hz,by rw [List.replicate_add u (d+1),List.append_assoc]⟩

theorem after_row (a k : ℕ) (hk : 16 < k+1) (h : After (k+1) a 0 k) :
    Block (k+1) a 1 := by
  intro i hl hu
  rw [show i=a by omega]
  intro v he hm hs hr
  apply h _ _ hm hs
  have hv := few_mem v false 2 (hr.resolve_left (not_le.mpr hk))
  rw [show v.length=k by omega] at hv
  exact hv

end PathPeriods.PathBatch
