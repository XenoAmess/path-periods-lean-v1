module

public import PathPeriods.WordSample

@[expose] public section
noncomputable section

namespace PathPeriods.PathBatch
open Packed WordSample

inductive Tree where
  | tip
  | put (b : Bool) (child : Tree)
  | cat (l r : Tree)

def words : Tree → List (List Bool)
  | .tip => [[]]
  | .put b c => (words c).map (b :: ·)
  | .cat l r => words l ++ words r

def count : Tree → ℕ
  | .tip => 1
  | .put _ c => count c
  | .cat l r => count l + count r

def dep : Tree → ℕ
  | .tip => 0
  | .put _ c => dep c + 1
  | .cat l _ => dep l

def Same (t : Tree) (m : ℕ) := ∀ v ∈ words t, v.length = m

variable {t l r : Tree} {m a x w : ℕ}

theorem Same.tip : Same .tip 0 := by simp [Same,words]

theorem Same.put (h : Same t m) (b : Bool) : Same (.put b t) (m+1) := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  simp [h _ hu]

theorem Same.cat (hl : Same l m) (hr : Same r m) : Same (.cat l r) m := by
  intro v hv
  exact (List.mem_append.mp hv).elim (hl _) (hr _)

theorem len (t : Tree) : (words t).length = count t := by
  induction t <;> simp_all [words,count]

theorem depth (h : Same t m) : dep t = m := by
  induction t generalizing m with
  | tip => exact h [] (by simp [words])
  | put b t ih =>
    have he : Same t (m-1) := by
      intro v hv
      have hh := h (b::v) (List.mem_map_of_mem hv)
      simp only [List.length_cons] at hh
      omega
    rw [dep,ih he]
    have hn : 0 < count t := by
      clear ih h he
      induction t <;> simp_all [count]
    have hl : 0 < (words t).length := by rw [len]; exact hn
    have hh := h (b :: (words t)[0]) (List.mem_map_of_mem (List.getElem_mem hl))
    simp only [List.length_cons] at hh
    omega
  | cat l r ih _ => exact ih (fun v hv => h v (List.mem_append_left _ hv))

def dup (w z : ℕ) : Tree → ℕ
  | .tip => z
  | .put _ c => dup w z c
  | .cat l r => dup w z l + (dup w z r <<< (w*count l))

def mark (w z : ℕ) : Tree → ℕ → ℕ
  | .tip,_ => 0
  | .put b c,0 => if b then dup w z c else 0
  | .put _ c,j+1 => mark w z c j
  | .cat l r,j => mark w z l j + (mark w z r j <<< (w*count l))

def matchWord (w z : ℕ) : Tree → List Bool → ℕ
  | .tip,[] => z
  | .tip,_::_ => 0
  | .put _ _,[] => 0
  | .put b c,d::s => if b=d then matchWord w z c s else 0
  | .cat l r,s => matchWord w z l s + (matchWord w z r s <<< (w*count l))

def row (w x : ℕ) : Tree → ℕ → ℕ
  | .tip,_ => 1
  | .put true c,u => row w x c (u+1)
  | .put false c,u => TripleValue.g x (u+1) (dep c+1) * row w x c 0 -
      x^(u+1)*row w x c (u+1)
  | .cat l r,u => row w x l u + (row w x r u <<< (w*count l))

theorem pack_zero {α : Type} (l : List α) : pack w l (fun _ => 0) = 0 := by
  induction l <;> simp [pack, *]

theorem dup_eq (w z : ℕ) (t : Tree) : dup w z t = pack w (words t) (fun _ => z) := by
  induction t with
  | tip => simp [words,pack,dup]
  | put b t ih => rw [words,mapping,dup,ih]
  | cat l r hl hr => rw [words,join,dup,hl,hr,len]

theorem mark_eq (w z j : ℕ) (t : Tree) :
    mark w z t j = pack w (words t) (fun v => if v[j]? = some true then z else 0) := by
  induction t generalizing j with
  | tip => simp [mark,words,pack]
  | put b t ih =>
    rw [words,mapping]
    cases j with
    | zero => cases b <;> simp [mark,dup_eq,pack_zero]
    | succ j => simp [mark,ih]
  | cat l r hl hr => rw [words,join,mark,hl,hr,len]

theorem match_eq (w z : ℕ) (s : List Bool) (t : Tree) :
    matchWord w z t s = pack w (words t) (fun v => if v=s then z else 0) := by
  induction t generalizing s with
  | tip => cases s <;> simp [matchWord,words,pack]
  | put b t ih =>
    rw [words,mapping]
    cases s with
    | nil => simp [matchWord,pack_zero]
    | cons c s =>
      by_cases h : b=c <;> simp [matchWord,h,ih,pack_zero]
  | cat l r hl hr => rw [words,join,matchWord,hl,hr,len]

theorem row_eq (hx : 1 < x) (h : Same t m) :
    row w x t a = pack w (words t) (V x a) := by
  induction t generalizing m a with
  | tip => simp [row,words,pack,V]
  | put b t ih =>
    have he : Same t (m-1) := by
      intro v hv
      have hh := h (b::v) (List.mem_map_of_mem hv)
      simp only [List.length_cons] at hh
      omega
    rw [words,mapping]
    cases b with
    | true => rw [row,ih he]; simp only [V]
    | false =>
      rw [row,ih he,ih he,scale,scale,minus]
      · exact Packed.congr fun v hv => by rw [V,depth he,he v hv]
      · intro v hv
        rw [depth he,← he v hv]
        exact subtract hx a v
  | cat l r hl hr =>
    have h1 : Same l m := fun v hv => h v (List.mem_append_left _ hv)
    have h2 : Same r m := fun v hv => h v (List.mem_append_right _ hv)
    rw [words,join,row,hl h1,hr h2,len]

end PathPeriods.PathBatch
