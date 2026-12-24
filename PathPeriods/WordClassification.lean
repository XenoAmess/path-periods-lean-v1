module

public import PathPeriods.WordRatio
public import PathPeriods.WordFirstPole
public import PathPeriods.WordSecondPole

@[expose] public section
noncomputable section

namespace PathPeriods.WordClassification

open Word WordFull WordRatio WordSub

/-- Collapse along infinitely many chain lengths, for the fixed marked suffix. -/
def Persistent (w : W) : Prop :=
  ∀ N : ℕ, ∃ a : ℕ, N ≤ a ∧ T a w < D (signs a w)

/-- No finite upper bound on the integer ratios for this suffix. -/
def Unbounded (w : W) : Prop :=
  ∀ B : ℕ, ∃ a : ℕ, B < D (signs a w) / T a w

/-- The arithmetic conclusion in the exceptional case, with its own threshold. -/
def ExceptionalRange (w : W) : Prop :=
  ∀ a : ℕ, 2*(w.length+1) ≤ a →
    (∀ d, Missing a w d ↔ Odd (a+w.length+1) ∧ d = (a+w.length+2)/2) ∧
    (∀ p i : ℕ, Nat.Prime p → 0 < i → a+w.length+1 = 2*p^i-1 →
      D (signs a w) / T a w = p) ∧
    ((¬ ∃ p i : ℕ, Nat.Prime p ∧ 0 < i ∧ a+w.length+1 = 2*p^i-1) →
      D (signs a w) / T a w = 1)

/-- The two assertions about nonexceptional paths use different bounds. -/
def StableRange (w : W) : Prop :=
  (∀ a, 6*w.length^2 ≤ a → T a w = D (signs a w)) ∧
  (∀ a, 8*WordAllOrders.h w*w.length^4 ≤ a → ∀ d, ¬ Missing a w d)

/-- E will be either the two marked families or the single inversion condition. -/
structure Result (w : W) (E : Prop) : Prop where
  counts : ∀ a, Solves (signs a w) (Quasi.seq (F a w)) a w
  exceptional : E → ExceptionalRange w
  stable : ¬ E → StableRange w
  persistent : Persistent w ↔ E
  unbounded : Unbounded w ↔ E

variable {w : W} {E : Prop}

theorem exceptional (hw : InFirst w ∨ InSecond w) : ExceptionalRange w := by
  intro a ha
  have h : Profile a w := by
    refine profile ha ?_
    intro d hd hs
    rcases hw with h | h
    · exact WordFirstPole.criterion w h a d ha hd hs
    · exact WordSecondPole.criterion w h a d ha hd hs
  exact ⟨parity h,ratio h⟩

theorem large (h : ExceptionalRange w) (N B : ℕ) :
    ∃ a : ℕ, N ≤ a ∧ T a w < D (signs a w) ∧ B < D (signs a w) / T a w := by
  obtain ⟨p,hp,hl⟩ := One.larger_prime (N+B+2*w.length+4)
  let a := 2*p-w.length-2
  have ha : 2*(w.length+1) ≤ a := by unfold a; omega
  have he := (h a ha).2.1 p 1 (Nat.prime_def.mpr hp) (by decide)
    (by rw [pow_one]; unfold a; omega)
  have heq := Nat.div_mul_cancel (T_dvd_D a w)
  rw [he] at heq
  refine ⟨a,by unfold a; omega,?_,by omega⟩
  rw [← heq]
  simpa using Nat.mul_lt_mul_of_pos_right hp.1 (T_pos a w)

/-- A finite initial segment supplies a bound for all ratios when T stabilizes. -/
theorem bounded (h : StableRange w) : ¬ Unbounded w := by
  let f := fun a => D (signs a w) / T a w
  intro hu
  obtain ⟨a,ha⟩ := hu ((Finset.range (6*w.length^2)).sup f + 1)
  by_cases hl : a < 6*w.length^2
  · have hb := Finset.le_sup (f := f) (Finset.mem_range.mpr hl)
    exact ha.not_ge (le_trans hb (Nat.le_succ _))
  · rw [← h.1 a (by omega), Nat.div_self (T_pos a w)] at ha
    omega

theorem assemble (hx : E → ExceptionalRange w) (hs : ¬ E → StableRange w) :
    Result w E := by
  refine ⟨fun a => WordFull.marked a w,hx,hs,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hp
    by_contra hn
    obtain ⟨a,ha,hl⟩ := hp (6*w.length^2)
    exact hl.ne ((hs hn).1 a ha)
  · intro he N
    obtain ⟨a,ha,hl,_⟩ := large (hx he) N 0
    exact ⟨a,ha,hl⟩
  · intro hu
    by_contra hn
    exact bounded (hs hn) hu
  · intro he B
    obtain ⟨a,_,_,hl⟩ := large (hx he) 0 B
    exact ⟨a,hl⟩

theorem stable (b : Bool) (v : W)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v))) :
    StableRange ((false,b)::v) := by
  refine ⟨fun a ha => WordFar.stable b v a ha hw,?_⟩
  rintro a ha d ⟨hs,hn⟩
  exact hn (WordFar.retain b v a d ha hw hs)

theorem one_iff (v : List Bool) :
    (InFirst (Word.weak (false::v)) ∨ InSecond (Word.weak (false::v))) ↔
      Inversions.I (false::v) = 1 := by
  have h := (WordField.classify false (Word.weak v) (-1)).symm.trans (WordField.weak_iff v (-1))
  exact ⟨fun hx => (h.mp ⟨rfl,hx⟩).2,fun hx => (h.mpr ⟨rfl,hx⟩).2⟩

theorem shape (v : List Bool) :
    Inversions.I (false::v) = 1 ↔ ∃ k, v = true :: List.replicate k false := by
  refine ⟨Inversions.I_one_first_minus,?_⟩
  rintro ⟨k,rfl⟩
  exact (Inversions.I_one_iff _).mpr ⟨0,k,rfl⟩

/-- Theorem 1.2 with a weak prefix and arbitrary strictness on the suffix. -/
theorem marked (b : Bool) (v : W) :
    Result ((false,b)::v) (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)) :=
  assemble exceptional (stable b v)

/-- Theorem 1.1 with the one-inversion criterion. -/
theorem weak_case (v : List Bool) :
    Result (Word.weak (false::v)) (Inversions.I (false::v) = 1) :=
  assemble (fun h => exceptional ((one_iff v).mpr h))
    (fun h => stable false (Word.weak v) (fun hw => h ((one_iff v).mp hw)))

end PathPeriods.WordClassification
