module

public import PathPeriods.WordRankCount

@[expose] public section
noncomputable section

namespace PathPeriods.WordDescent

open Word WordRank
open scoped Classical

/-- One-based descent positions, read after reversing the vertex ranks. -/
def positions : W → Finset ℕ
  | [] => ∅
  | (true,_)::w => positions w
  | (false,_)::w => insert (w.length+1) (positions w)

theorem bounds {w : W} {i : ℕ} (hi : i ∈ positions w) : 0 < i ∧ i ≤ w.length := by
  induction w with
  | nil => simp [positions] at hi
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    cases s
    · rw [positions,Finset.mem_insert] at hi
      rcases hi with rfl|hi
      · simp
      · exact ⟨(ih hi).1,Nat.le_succ_of_le (ih hi).2⟩
    · exact ⟨(ih hi).1,Nat.le_succ_of_le (ih hi).2⟩

theorem index (w : W) (k : ℕ) (hk : k < w.length) :
    w.length-k ∈ positions w ↔ w[k].1 = false := by
  induction w generalizing k with
  | nil => simp at hk
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    cases k with
    | zero =>
      have hn : w.length+1 ∉ positions w := fun h => Nat.not_succ_le_self _ (bounds h).2
      cases s <;> simp [positions,hn]
    | succ k =>
      rw [List.length_cons,Nat.succ_lt_succ_iff] at hk
      have hn : w.length-k ≠ w.length+1 := by omega
      have he := ih k hk
      cases s <;> simp [positions,hn,he]

theorem shift (a : ℕ) (w : W) : positions (prepend a w) = positions w := by
  induction a with
  | zero => rfl
  | succ a ih => rw [next,positions,ih]

theorem local_iff (w : W) (l : List ℕ) (hl : l.length = w.length+1) :
    Accept w l ↔ ∀ k : ℕ, ∀ hk : k < w.length,
      (w[k].1 = false ↔ l[k+1]'(by omega) < l[k]'(by omega)) := by
  induction w generalizing l with
  | nil =>
    match l with
    | [] | _::_::_ => simp at hl
    | [_] => simp [Accept]
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    match l with
    | [] | [_] => simp at hl
    | x::y::zs =>
      have ht : (y::zs).length = w.length+1 := by simpa using hl
      rw [Accept,ih _ ht]
      constructor
      · rintro ⟨he,hw⟩ k hk
        cases k with
        | zero => cases s <;> simp_all only [List.getElem_cons_zero,List.getElem_cons_succ,
            Bool.false_eq_true,ite_false,ite_true,Bool.true_eq_false,false_iff,not_lt]
        | succ k => exact hw k (Nat.lt_of_succ_lt_succ hk)
      · intro h
        have h0 := h 0 (by simp)
        refine ⟨?_,fun k hk => h (k+1) (Nat.succ_lt_succ hk)⟩
        cases s <;> simpa using h0

/-- Entries start at zero, descent positions at one. -/
def desc (p : List ℕ) := (Finset.range p.length).filter fun i =>
  ∃ h : i < p.length, p[i] < p[i-1]'(by omega)

theorem mem_desc {p : List ℕ} {i : ℕ} (h : i < p.length) :
    i ∈ desc p ↔ p[i] < p[i-1]'(by omega) := by
  simp [desc,h]

def rc (n : ℕ) (l : List ℕ) := (l.map fun x => n-1-x).reverse

theorem rc_desc {n : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < n) (k : ℕ)
    (hk : k+1 < l.length) :
    l.length-1-k ∈ desc (rc n l) ↔ l[k+1] < l[k]'(by omega) := by
  have h1 : l.length-1-k < (rc n l).length := by simp only [rc,List.length_reverse,List.length_map]; omega
  rw [mem_desc h1]
  simp only [rc,List.getElem_reverse,List.getElem_map,List.length_map]
  have ha : l.length-1-(l.length-1-k) = k := by omega
  have hb : l.length-1-(l.length-1-k-1) = k+1 := by omega
  have h0 := h _ (List.getElem_mem (l:=l) (n:=k) (by omega))
  have h2 := h _ (List.getElem_mem (l:=l) hk)
  simp only [ha,hb]
  omega

theorem reverse_complement (w : W) {l : List ℕ} {n : ℕ}
    (hl : l.length = w.length+1) (h : ∀ x ∈ l, x < n) :
    Accept w l ↔ desc (rc n l) = positions w := by
  rw [local_iff w l hl]
  have he (k : ℕ) (hk : k < w.length) :
      w.length-k ∈ desc (rc n l) ↔ l[k+1]'(by omega) < l[k]'(by omega) := by
    have hs := rc_desc h k (by omega)
    rwa [show l.length-1-k = w.length-k by omega] at hs
  constructor
  · intro ha
    ext i
    by_cases hi : 0 < i ∧ i ≤ w.length
    · have hk : w.length-i < w.length := by omega
      have heq := (he _ hk).trans ((ha _ hk).symm.trans (index w _ hk).symm)
      rwa [Nat.sub_sub_self hi.2] at heq
    · have hn : i ∉ positions w := fun h' => hi (bounds h')
      have hd : i ∉ desc (rc n l) := by
        intro hd
        obtain ⟨_,hlt,hlt'⟩ := Finset.mem_filter.mp hd
        have ht : (rc n l).length = w.length+1 := by simp [rc,hl]
        obtain rfl : i = 0 := by omega
        exact lt_irrefl _ hlt'
      simp [hn,hd]
  · intro ha k hk
    rw [← index w k hk,← ha,he k hk]

end PathPeriods.WordDescent
