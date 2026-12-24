module

public import PathPeriods.WordPrefix

@[expose] public section
noncomputable section

namespace PathPeriods.WordMarking

open Word WordFull WordSub WordClassification

/-- One sign strict, the other weak. The Boolean gives the minus convention. -/
def rule (b : Bool) (v : List Bool) : W := v.map fun s => (s, if s then !b else b)

theorem outside (b : Bool) (v : List Bool) :
    ¬ (InFirst (rule b (false::v)) ∨ InSecond (rule b (false::v))) := by
  have hp (x : Bool) (hx : (true,x) ∈ rule b v) : x = !b := by
    obtain ⟨s,_,he⟩ := List.mem_map.mp hx
    cases s <;> simp at he
    cases b <;> cases x <;> first | rfl | contradiction
  change ¬ (InFirst ((false,b)::rule b v) ∨ InSecond ((false,b)::rule b v))
  rintro (⟨c,u,h⟩|⟨c,u,h,he⟩)
  · obtain ⟨hbc,hu⟩ := List.cons.inj h
    have hc : b = c := (Prod.mk.inj hbc).2
    have hb := hp c (by rw [hu]; simp)
    have hh := hc.trans hb
    cases b <;> contradiction
  · obtain ⟨hbc,hu⟩ := List.cons.inj h
    have hc : b = c := (Prod.mk.inj hbc).2
    have hr : u = List.replicate u.length (!b) := by
      refine List.eq_replicate_iff.mpr ⟨rfl,?_⟩
      intro x hx
      exact hp x (by rw [hu]; exact List.mem_map.mpr ⟨x,hx,rfl⟩)
    have hm : mass u = u.length * (!b).toNat := by
      calc
        _ = mass (List.replicate u.length (!b)) := congrArg mass hr
        _ = _ := by simp [mass,List.sum_replicate]
    rw [← hc,hm] at he
    cases b <;> simp at he
    omega

theorem fixed_rule (b : Bool) (v : List Bool) :
    StableRange (rule b (false::v)) :=
  stable b (rule b v) (outside b v)

/-- The two definitions coincide when the suffix has length two. -/
theorem two (b s c : Bool) :
    InFirst [(false,b),(s,c)] ↔ InSecond [(false,b),(s,c)] := by
  constructor
  · rintro ⟨b',u,h⟩
    simp [block] at h
    obtain ⟨hb,⟨hs,hc⟩,hu⟩ := h
    subst b'
    subst s
    subst c
    exact ⟨b,[b],rfl,by cases b <;> decide⟩
  · rintro ⟨b',u,h,he⟩
    cases u with
    | nil => simp [block] at h
    | cons x u =>
      simp [block] at h
      obtain ⟨hb,⟨hs,hc⟩,hu⟩ := h
      subst b'
      subst s
      subst c
      subst u
      have hx : b = x := by cases b <;> cases x <;> simp_all [mass]
      subst x
      exact ⟨b,[],rfl⟩

theorem four :
    Unbounded [(false,true),(true,true),(true,true),(true,false)] ∧
    StableRange (Word.weak [false,true,true,true]) := by
  refine ⟨(marked true _).unbounded.mpr (.inr ⟨true,[true,true,false],rfl,by decide⟩),
    (weak_case [true,true,true]).stable (by decide)⟩

/-- Flipping the first edge of the fixed suffix -+ suffices for every ratio bound. -/
theorem one_flip (N B : ℕ) :
    ∃ a : ℕ, N ≤ a ∧
      signs a [(false,false),(true,false)] = signs a [(false,true),(true,false)] ∧
      B * T a [(false,false),(true,false)] < T a [(false,true),(true,false)] := by
  have hx : ExceptionalRange [(false,false),(true,false)] :=
    exceptional (.inl ⟨false,[],rfl⟩)
  obtain ⟨a,ha,_,hr⟩ := large hx (N+24) B
  have hy : StableRange [(false,true),(true,false)] := fixed_rule true [true]
  have hs : signs a [(false,false),(true,false)] = signs a [(false,true),(true,false)] := by
    simp [signs, prepend]
  refine ⟨a,by omega,hs,?_⟩
  rw [hy.1 a (by simp; omega), ← hs]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hr (T_pos a _)) (Nat.div_mul_le_self _ _)

end PathPeriods.WordMarking
