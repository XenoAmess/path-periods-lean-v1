module

public import PathPeriods.BatchPeriod

@[expose] public section
noncomputable section

namespace PathPeriods.PathBatch
open SearchIndex SearchRegion Word WordFull

def fixed : List Bool → Tree
  | [] => .tip
  | b::s => .put b (fixed s)

def free (s : List Bool) : ℕ → Tree
  | 0 => fixed s
  | k+1 => .cat (.put false (free s k)) (.put true (free s k))

def few : ℕ → Bool → ℕ → Tree
  | 0,_,_ => .tip
  | k+1,b,0 => .put b (few k b 0)
  | k+1,b,r+1 => .cat (.put b (few k b (r+1))) (.put (!b) (few k (!b) r))

theorem fixed_eq (s : List Bool) : words (fixed s) = [s] := by
  induction s <;> simp [fixed,words, *]

theorem free_length (s : List Bool) (k : ℕ) : Same (free s k) (s.length+k) := by
  induction k with
  | zero => simp [Same,free,fixed_eq]
  | succ k ih => exact (ih.put false).cat (ih.put true)

theorem free_mem (u s : List Bool) : u++s ∈ words (free s u.length) := by
  induction u with
  | nil => simp [free,fixed_eq]
  | cons b u ih =>
    rw [List.length_cons,free,words,List.cons_append]
    cases b
    · exact List.mem_append_left _ (List.mem_map_of_mem ih)
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem few_length (k : ℕ) (b : Bool) (r : ℕ) : Same (few k b r) k := by
  induction k generalizing b r with
  | zero => exact Same.tip
  | succ k ih =>
    cases r with
    | zero => exact (ih _ _).put b
    | succ r => exact ((ih b (r+1)).put b).cat ((ih (!b) r).put (!b))

theorem few_mem (v : List Bool) (b : Bool) (r : ℕ) (h : runs b v ≤ r+1) :
    v ∈ words (few v.length b r) := by
  induction v generalizing b r with
  | nil => simp [words,few]
  | cons c v ih =>
    rw [runs] at h
    rw [List.length_cons]
    have hn : 0 < runs c v := by rw [run_count];omega
    by_cases he : c=b
    · subst c
      have e := ih b r (by simp_all)
      cases r with
      | zero => exact List.mem_map_of_mem e
      | succ r => exact List.mem_append_left _ (List.mem_map_of_mem e)
    · rw [ite_eq_right he] at h
      obtain ⟨d,rfl⟩ : ∃ d, r=d+1 := ⟨r-1,by omega⟩
      have hc : c = !b := by cases b <;> cases c <;> simp_all
      subst c
      exact List.mem_append_right _ (List.mem_map_of_mem (ih _ d (by omega)))

def Equal (a : ℕ) (v : List Bool) :=
  T a (Word.weak (false::v)) = Word.D (signs a (Word.weak (false::v)))

def Part (m a : ℕ) (s : List Bool) :=
  ∀ v : List Bool, v.length+1=m → v ≠ mono m → v ≠ skip m → s <:+ v → Equal a v

theorem free_part {a k : ℕ} {s : List Bool} (ha : s.length+k+2 < a)
    (hn : a+(s.length+k+1)+1 ≤ 541) (h : passes a (s.length+k+1) (free s k) = true) :
    Part (s.length+k+1) a s := by
  rintro v hlen hm hs ⟨u,rfl⟩
  rw [List.length_append] at hlen
  have he := free_mem u s
  rw [show u.length=k by omega] at he
  exact period (free_length s k) he ha hn hm hs h

theorem combine {m a : ℕ} {s : List Bool} (hl : s.length+1 < m)
    (f : Part m a (false::s)) (t : Part m a (true::s)) : Part m a s := by
  rintro v hlen hm hs ⟨u,rfl⟩
  rw [List.length_append] at hlen
  have hu : u ≠ [] := by intro he; simp [he] at hlen;omega
  obtain ⟨u',b,rfl⟩ := (show ∃ u' b, u = u'++[b] from ⟨_,_,(List.dropLast_append_getLast hu).symm⟩)
  cases b
  · exact f _ (by rw [List.length_append]; exact hlen) hm hs ⟨u',by simp⟩
  · exact t _ (by rw [List.length_append]; exact hlen) hm hs ⟨u',by simp⟩

def Row (m a : ℕ) :=
  ∀ v : List Bool, v.length+1=m → v ≠ mono m → v ≠ skip m →
    (m ≤ 16 ∨ runs false v ≤ 3) → Equal a v

theorem finish {m a : ℕ} (h : Part m a []) : Row m a :=
  fun v e f g _ => h v e f g ⟨v,by simp⟩

theorem few_row {a k : ℕ} (hk : 16 < k+1) (ha : k+2 < a) (hn : a+(k+1)+1 ≤ 541)
    (h : passes a (k+1) (few k false 2) = true) : Row (k+1) a := by
  intro v hlen hm hs hr
  have he := few_mem v false 2 (hr.resolve_left (not_le.mpr hk))
  rw [show v.length=k by omega] at he
  exact period (few_length k false 2) he ha hn hm hs h

attribute [local irreducible] oneMinus

theorem classifies {v : List Bool} {a : ℕ} (hv : eligible a v)
    (hr : Row (v.length+1) a) : loses a v ↔ listed a v := by
  by_cases h : (a,v) ∈ oneMinus
  · exact known (a:=a) (v:=v) h
  obtain ⟨hl,hu,ha,hb,r,he⟩ := hv
  have hm : v ≠ mono (v.length+1) :=
    fun g => h ((single_iff a v).mpr ⟨_,hl,hu,ha,hb,g⟩)
  have hn : v ≠ skip (v.length+1) := by
    intro g
    exact he ((WordClassification.shape v).mpr ⟨v.length+1-2,g⟩)
  have ht := hr v rfl hm hn r
  unfold Equal at ht
  exact iff_of_false (by unfold loses; rw [ht];exact lt_irrefl _)
    (fun q => h (listed_in (a:=a) (v:=v) q))

end PathPeriods.PathBatch
