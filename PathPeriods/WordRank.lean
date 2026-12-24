module

public import PathPeriods.WordAtOne
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Permutation

@[expose] public section
noncomputable section

namespace PathPeriods.WordRank

open Word
open scoped Classical

/-- Read ranks in vertex order. On distinct ranks a plus is an ascent.
The marking governs ties of labels, not the order of the vertices. -/
def Accept : W → List ℕ → Prop
  | [], [_] => True
  | (s,_)::v, x::y::zs =>
      (if s then x ≤ y else y < x) ∧ Accept v (y::zs)
  | _, _ => False

def ranks (S : Finset ℕ) (w : W) : Finset (List ℕ) :=
  S.toList.permutations.toFinset.filter (Accept w)

theorem mem {S : Finset ℕ} {w : W} {l : List ℕ} :
    l ∈ ranks S w ↔ l.Nodup ∧ l.toFinset = S ∧ Accept w l := by
  rw [ranks,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp.nodup_iff.mpr S.nodup_toList,Finset.ext fun x => by
      rw [List.mem_toFinset,hp.mem_iff,Finset.mem_toList],h⟩
  · rintro ⟨hn,rfl,h⟩
    exact ⟨(List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr
      (fun x => by simp),h⟩

theorem length {l : List ℕ} {w : W} (h : Accept w l) : l.length = w.length + 1 := by
  induction w generalizing l with
  | nil => cases l with
    | nil => simp [Accept] at h
    | cons x t => cases t <;> simp_all [Accept]
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    match l with
    | [] | [_] => simp [Accept] at h
    | x::y::zs =>
      rw [Accept] at h
      rw [List.length_cons,ih h.2,List.length_cons]

theorem next (a : ℕ) (w : W) :
    prepend (a+1) w = (true,false)::prepend a w := by
  simp [prepend,List.replicate_succ]

theorem plus (a : ℕ) (v : W) (b : Bool) (l : List ℕ) :
    Accept (prepend a ((true,b)::v)) l ↔ Accept (prepend (a+1) v) l := by
  induction a generalizing l with
  | zero =>
    match l with
    | [] | [_] | _::_::_ => rfl
  | succ a ih =>
    rw [next,next (a+1)]
    match l with
    | [] | [_] => simp [Accept]
    | x::y::z => rw [Accept,Accept,ih]

private theorem chain (x y : ℕ) (z : List ℕ) :
    (x::y::z).Pairwise (· ≤ ·) ↔ x ≤ y ∧ (y::z).Pairwise (· ≤ ·) := by
  rw [List.pairwise_cons]
  constructor
  · exact fun h => ⟨h.1 _ (by simp),h.2⟩
  · rintro ⟨h,hp⟩
    refine ⟨fun u hu => ?_,hp⟩
    rcases List.mem_cons.mp hu with rfl|hu
    · exact h
    · exact h.trans ((List.pairwise_cons.mp hp).1 u hu)

theorem empty (a : ℕ) (l : List ℕ) :
    Accept (prepend a []) l ↔ l.length = a+1 ∧ l.Pairwise (· ≤ ·) := by
  induction a generalizing l with
  | zero =>
    match l with
    | [] | [_] | _::_::_ => simp [prepend,Accept]
  | succ a ih =>
    rw [next]
    match l with
    | [] | [_] => simp [Accept]
    | x::y::z =>
      rw [Accept,ih,chain]
      simp only [List.length_cons,Nat.succ_inj,ite_true]
      tauto

theorem one (a : ℕ) {S : Finset ℕ} (h : S.card = a+1) :
    ranks S (prepend a []) = {S.sort (· ≤ ·)} := by
  ext l
  rw [mem,empty,Finset.mem_singleton]
  constructor
  · rintro ⟨hn,rfl,_,hp⟩
    exact ((List.toFinset_sort _ hn).mpr hp).symm
  · rintro rfl
    exact ⟨S.sort_nodup _,S.sort_toFinset _,(Finset.length_sort _).trans h,S.pairwise_sort _⟩

/-- Removing the comparison at the join leaves an increasing block
and an independent ranking of the old path. -/
theorem alternatives (a : ℕ) (b : Bool) (w : W) {p : List ℕ} (q : List ℕ)
    (hp : p.length = a+1) :
    (Accept (prepend a ((false,b)::w)) (p++q) ∨ Accept (prepend (a+1) w) (p++q)) ↔
      p.Pairwise (· ≤ ·) ∧ Accept w q := by
  induction a generalizing p with
  | zero =>
    match p with
    | [] | _::_::_ => simp at hp
    | [x] =>
      cases q with
      | nil => cases w <;> simp [prepend,Accept]
      | cons y z =>
        simp [prepend,Accept]
        rcases lt_or_ge y x with h|h <;> simp [h]
  | succ a ih =>
    match p with
    | [] | [_] => simp at hp
    | x::y::zs =>
      rw [next,next (a+1),List.cons_append,List.cons_append,Accept,Accept,chain]
      rw [List.length_cons,Nat.succ_inj] at hp
      have ht := ih hp
      rw [List.cons_append] at ht
      simp only [ite_true]
      tauto

theorem exclusive (a : ℕ) (b : Bool) (w : W) (l : List ℕ) :
    Accept (prepend a ((false,b)::w)) l → ¬Accept (prepend (a+1) w) l := by
  induction a generalizing l with
  | zero =>
    match l with
    | [] | [_] => simp [prepend,Accept]
    | x::y::zs =>
      simp [prepend,Accept]
      omega
  | succ a ih =>
    rw [next,next (a+1)]
    match l with
    | [] | [_] => simp [Accept]
    | x::y::zs =>
      rw [Accept,Accept]
      exact fun h h' => ih _ h.2 h'.2

end PathPeriods.WordRank
