module

public import Std

@[expose] public section

/-!
Inversions and connected ideals of an oriented path. The signs true and
false mean plus and minus, respectively. Positions in a word start at zero.
-/

namespace PathPeriods.Inversions

private theorem map_nodup {α β : Type} {l : List α} {f : α → β}
    (h : l.Nodup) (hi : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp (fun {x y} hxy he => hxy (hi x y he)) h

/-- Positions occupied by plus signs. -/
def plus : List Bool → List Nat
  | [] => []
  | true :: v => 0 :: (plus v).map Nat.succ
  | false :: v => (plus v).map Nat.succ

theorem plus_nodup (w : List Bool) : (plus w).Nodup := by
  induction w with
  | nil => simp [plus]
  | cons b v ih =>
    have h := map_nodup (f := Nat.succ) ih (fun _ _ => Nat.succ.inj)
    cases b <;> simp [plus,h]

theorem plus_mem {i : Nat} {w : List Bool} :
    i ∈ plus w ↔ w[i]? = some true := by
  induction w generalizing i with
  | nil => simp [plus]
  | cons b v ih =>
    cases b <;> cases i <;> simp [plus,ih]

theorem plus_length (w : List Bool) : (plus w).length = w.count true := by
  induction w with
  | nil => simp [plus]
  | cons b v ih => cases b <;> simp [plus,ih]

def step (p : Nat × Nat) := (p.1 + 1, p.2 + 1)
def first (j : Nat) := (0, j+1)

/-- Each pair consists of a minus position and a strictly later plus position. -/
def pairs : List Bool → List (Nat × Nat)
  | [] => []
  | true :: v => (pairs v).map step
  | false :: v => (plus v).map first ++ (pairs v).map step

theorem pairs_nodup (w : List Bool) : (pairs w).Nodup := by
  induction w with
  | nil => simp [pairs]
  | cons b v ih =>
    have hs := map_nodup (f := step) ih (by
      rintro ⟨x,y⟩ ⟨u,v⟩ he
      simpa [step] using he)
    cases b with
    | true => exact hs
    | false =>
      rw [pairs, List.nodup_append]
      refine ⟨map_nodup (plus_nodup _) (by simp [first]),hs,?_⟩
      intro x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      simp [first,step]

theorem pairs_mem {w : List Bool} {i j : Nat} :
    (i,j) ∈ pairs w ↔ i < j ∧ w[i]? = some false ∧ w[j]? = some true := by
  induction w generalizing i j with
  | nil => simp [pairs]
  | cons b v ih =>
    cases b <;> cases i <;> cases j <;>
      simp [pairs,first,plus_mem,step,List.mem_map,Prod.exists,ih]

def I (w : List Bool) : Nat := (pairs w).length

theorem I_nil : I [] = 0 := rfl

theorem I_plus (v : List Bool) : I (true :: v) = I v := by simp [I,pairs]

theorem I_minus (v : List Bool) : I (false :: v) = v.count true + I v := by
  simp [I,pairs,plus_length]

theorem I_trailing (k : Nat) : I (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,I_minus,List.count_replicate,ih]

theorem I_initial (a : Nat) (v : List Bool) :
    I (List.replicate a true ++ v) = I v := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ,I_plus,ih]

theorem no_plus {v : List Bool} (h : v.count true = 0) :
    v = List.replicate v.length false := by
  apply List.eq_replicate_of_mem
  rintro (_|_) hb
  · rfl
  · exact False.elim (List.count_eq_zero.mp h hb)

theorem I_one_first_minus {v : List Bool} (h : I (false :: v) = 1) :
    ∃ k, v = true :: List.replicate k false := by
  rw [I_minus] at h
  have hp : v.count true ≠ 0 := by
    intro hz
    have he : I v = 0 := by rw [no_plus hz,I_trailing]
    omega
  cases v with
  | nil => exact False.elim (hp rfl)
  | cons b u =>
    cases b with
    | false =>
      rw [I_minus] at h
      simp only [List.count_cons_of_ne (show false ≠ true by decide)] at h hp
      omega
    | true =>
      rw [List.count_cons_self] at h
      exact ⟨u.length,congrArg (List.cons true) (no_plus (by omega))⟩

/-- Exactly one minus-before-plus pair, allowing empty initial and final runs. -/
theorem I_one_iff (w : List Bool) :
    I w = 1 ↔ ∃ a k, w = List.replicate a true ++ false :: true :: List.replicate k false := by
  constructor
  · intro h
    induction w with
    | nil => simp [I_nil] at h
    | cons b v ih =>
      cases b with
      | false =>
        obtain ⟨k,rfl⟩ := I_one_first_minus h
        exact ⟨0,k,rfl⟩
      | true =>
        obtain ⟨a,k,he⟩ := ih ((I_plus v) ▸ h)
        exact ⟨a+1,k,by rw [List.replicate_succ, List.cons_append,he]⟩
  · rintro ⟨a,k,rfl⟩
    rw [I_initial, I_minus, I_plus,I_trailing,List.count_cons_self]
    simp [List.count_replicate]

theorem I_append_plus (w : List Bool) : I (w ++ [true]) = I w + w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [I_plus,I_minus,List.count_append,ih] <;> omega

theorem signs_partition (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

/-- Pair (i,j) encodes the one-based vertices i+1 through j. The two
extra signs encode the open boundary conditions at the ends of the path. -/
def intervals (w : List Bool) := pairs (false :: (w ++ [true]))

theorem intervals_nodup (w : List Bool) : (intervals w).Nodup := pairs_nodup _

theorem intervals_length (w : List Bool) : (intervals w).length = w.length + 1 + I w := by
  change I (false :: (w ++ [true])) = _
  rw [I_minus,I_append_plus,List.count_append]
  have h := signs_partition w
  simp
  omega

theorem left_boundary (w : List Bool) (i : Nat) :
    (false :: (w ++ [true]))[i]? = some false ↔ i = 0 ∨ w[i-1]? = some false := by
  cases i with
  | zero => simp
  | succ i =>
    rw [List.getElem?_cons_succ]
    by_cases h : i < w.length
    · simp [List.getElem?_append_left h]
    · have h' : w.length ≤ i := Nat.le_of_not_gt h
      rw [List.getElem?_append_right h', Nat.add_sub_cancel, List.getElem?_eq_none_iff.mpr h']
      cases i - w.length <;> simp

theorem right_boundary (w : List Bool) (j : Nat) :
    (false :: (w ++ [true]))[j]? = some true ↔
      0 < j ∧ (j = w.length+1 ∨ w[j-1]? = some true) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [List.getElem?_cons_succ]
    by_cases h : j < w.length
    · simp [List.getElem?_append_left h, Nat.ne_of_lt h]
    · have h' : w.length ≤ j := Nat.le_of_not_gt h
      rw [List.getElem?_append_right h', Nat.add_sub_cancel, List.getElem?_eq_none_iff.mpr h']
      cases he : j - w.length <;> simp <;> omega

theorem intervals_mem {w : List Bool} {i j : Nat} :
    (i,j) ∈ intervals w ↔ i < j ∧ j ≤ w.length + 1 ∧
      (i = 0 ∨ w[i-1]? = some false) ∧ (j = w.length+1 ∨ w[j-1]? = some true) := by
  rw [intervals,pairs_mem,left_boundary,right_boundary]
  constructor
  · rintro ⟨hij,hl,hj,hr⟩
    refine ⟨hij,?_,hl,hr⟩
    rcases hr with hr|hr
    · omega
    · obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hr
      omega
  · rintro ⟨hij,_,hl,hr⟩
    exact ⟨hij,hl,by omega,hr⟩

def inside (i j k : Nat) : Prop := i < k ∧ k ≤ j

/-- Downward closure under every oriented edge. A plus points from
vertex k+1 to vertex k+2, a minus in the opposite direction. -/
def ideal (w : List Bool) (i j : Nat) : Prop :=
  ∀ k, k < w.length →
    (w[k]? = some true → inside i j (k+2) → inside i j (k+1)) ∧
    (w[k]? = some false → inside i j (k+1) → inside i j (k+2))

theorem intervals_ideal {w : List Bool} {i j : Nat} :
    (i,j) ∈ intervals w ↔ i < j ∧ j ≤ w.length+1 ∧ ideal w i j := by
  rw [intervals_mem]
  constructor
  · rintro ⟨hij,hn,hl,hr⟩
    refine ⟨hij,hn,?_⟩
    intro k hk
    constructor
    · intro hs h
      have hne : i ≠ k+1 := by
        intro he
        rcases hl with hl|hl
        · omega
        · rw [show i-1 = k by omega,hs] at hl
          contradiction
      unfold inside at *
      omega
    · intro hs h
      have hne : j ≠ k+1 := by
        intro he
        rcases hr with hr|hr
        · omega
        · rw [show j-1 = k by omega,hs] at hr
          contradiction
      unfold inside at *
      omega
  · rintro ⟨hij,hn,h⟩
    refine ⟨hij,hn,?_,?_⟩
    · by_cases h₀ : i = 0
      · exact Or.inl h₀
      · have hi : i-1 < w.length := by omega
        have hs := List.getElem?_eq_getElem hi
        cases he : w[i-1] with
        | false => exact Or.inr (hs.trans (congrArg some he))
        | true =>
          have hh := (h _ hi).1 (hs.trans (congrArg some he)) (by unfold inside; omega)
          unfold inside at hh
          omega
    · by_cases h₀ : j = w.length+1
      · exact Or.inl h₀
      · have hj : j-1 < w.length := by omega
        have hs := List.getElem?_eq_getElem hj
        cases he : w[j-1] with
        | true => exact Or.inr (hs.trans (congrArg some he))
        | false =>
          have hh := (h _ hj).2 (hs.trans (congrArg some he)) (by unfold inside; omega)
          unfold inside at hh
          omega

theorem intervals_one_extra (w : List Bool) :
    (intervals w).length = (w.length + 1) + 1 ↔
      ∃ a k, w = List.replicate a true ++ false :: true :: List.replicate k false := by
  rw [intervals_length, Nat.add_left_cancel_iff,I_one_iff]

end PathPeriods.Inversions
