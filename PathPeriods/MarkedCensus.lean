module

public import PathPeriods.WordField

@[expose] public section
namespace PathPeriods.MarkedCensus

open Word WordSub WordField Polynomial

def step (s : Bool) (l : List W) :=
  l.map (List.cons (s,false)) ++ l.map (List.cons (s,true))

def tails : ℕ → List W
  | 0 => [[]]
  | n+1 => step false (tails n) ++ step true (tails n)

def rows : ℕ → List W
  | 0 => []
  | n+1 => step false (tails n) ++ rows n

theorem step_mem (s : Bool) (l : List W) (w : W) :
    w ∈ step s l ↔ ∃ b v, v ∈ l ∧ w = (s,b)::v := by
  simp only [step,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨v,h,rfl⟩|⟨v,h,rfl⟩)
    · exact ⟨false,v,h,rfl⟩
    · exact ⟨true,v,h,rfl⟩
  · rintro ⟨(_|_),v,h,rfl⟩
    · exact .inl ⟨v,h,rfl⟩
    · exact .inr ⟨v,h,rfl⟩

theorem step_nodup (s : Bool) {l : List W} (h : l.Nodup) : (step s l).Nodup := by
  rw [step,List.nodup_append]
  refine ⟨h.map (fun _ _ he => (List.cons.inj he).2),h.map (fun _ _ he =>
    (List.cons.inj he).2),?_⟩
  intro u hu v hv
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
  simp

theorem tails_mem (n : ℕ) (w : W) : w ∈ tails n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [tails]
  | succ n ih =>
    rw [tails,List.mem_append,step_mem,step_mem]
    cases w with
    | nil => simp
    | cons e w =>
      obtain ⟨s,b⟩ := e
      cases s <;> simp [ih]

theorem tails_nodup (n : ℕ) : (tails n).Nodup := by
  induction n with
  | zero => simp [tails]
  | succ n ih =>
    rw [tails,List.nodup_append]
    refine ⟨step_nodup _ ih,step_nodup _ ih,?_⟩
    intro u hu v hv
    obtain ⟨_,_,_,rfl⟩ := (step_mem _ _ _).mp hu
    obtain ⟨_,_,_,rfl⟩ := (step_mem _ _ _).mp hv
    simp

theorem mem (n : ℕ) (w : W) :
    w ∈ rows n ↔ ∃ b v, v.length < n ∧ w = (false,b)::v := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,List.mem_append,step_mem,ih]
    simp only [tails_mem]
    constructor
    · rintro (⟨b,v,h,rfl⟩|⟨b,v,h,rfl⟩) <;> exact ⟨b,v,by omega,rfl⟩
    · rintro ⟨b,v,h,rfl⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he|hl
      · exact .inl ⟨b,v,he,rfl⟩
      · exact .inr ⟨b,v,hl,rfl⟩

theorem nodup (n : ℕ) : (rows n).Nodup := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,List.nodup_append]
    refine ⟨step_nodup _ (tails_nodup n),ih,?_⟩
    intro u hu v hv
    obtain ⟨_,x,hx,rfl⟩ := (step_mem _ _ _).mp hu
    obtain ⟨_,y,hy,rfl⟩ := (mem _ _).mp hv
    intro h
    have := (tails_mem _ _).mp hx
    rw [(List.cons.inj h).2] at this
    omega

def first : W → Bool
  | (false,b)::(true,c)::u => (b == c) && (u == block false (u.map Prod.snd))
  | _ => false

def second : W → Bool
  | (false,b)::u => (u == block true (u.map Prod.snd)) &&
    (2*((!b).toNat + mass (u.map Prod.snd)) == u.length+1)
  | _ => false

theorem first_iff (w : W) : first w = true ↔ InFirst w := by
  constructor
  · intro h
    unfold first at h
    split at h
    · rename_i b c u
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      exact ⟨b,u.map Prod.snd,by rw [← h.1,← h.2]⟩
    · contradiction
  · rintro ⟨b,u,rfl⟩
    simp [first,block,Function.comp_def]

theorem second_iff (w : W) : second w = true ↔ InSecond w := by
  constructor
  · intro h
    unfold second at h
    split at h
    · rename_i b u
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      exact ⟨b,u.map Prod.snd,by rw [← h.1],by simpa only [List.length_map] using h.2⟩
    · contradiction
  · rintro ⟨b,u,rfl,h⟩
    simp [second,block,Function.comp_def,h]

def hit (w : W) := first w || second w

theorem criterion {w : W} {n : ℕ} (h : w ∈ rows n) (t : ℤ) :
    (H w).eval (q^t) = 0 ↔ t = -1 ∧ hit w = true := by
  obtain ⟨b,v,_,rfl⟩ := (mem n w).mp h
  rw [classify,hit,Bool.or_eq_true,first_iff,second_iff]

theorem simple_root {w : W} {n : ℕ} (h : w ∈ rows n) (t : ℤ)
    (hz : (H w).eval (q^t) = 0) : t = -1 ∧ rootMultiplicity (q^t) (H w) = 1 := by
  obtain ⟨rfl,_⟩ := (criterion h t).mp hz
  obtain ⟨b,v,_,rfl⟩ := (mem n w).mp h
  rw [zpow_neg_one] at hz ⊢
  exact ⟨rfl,simple _ _ hz⟩

end PathPeriods.MarkedCensus
