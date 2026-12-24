module

public import PathPeriods.WordPascal
public import PathPeriods.WordResidue
public import PathPeriods.WordInterpolation
public import PathPeriods.WordFirst
public import PathPeriods.WordNonneg
public import PathPeriods.Inversions

@[expose] public section
noncomputable section

namespace PathPeriods.WordIdentity

open Polynomial Word WordSub

theorem choose_eq {s : ℕ} (hs : 0 < s) : WordLimit.g s = StrictLimit.weight s := by
  funext i
  unfold WordLimit.g StrictLimit.weight
  rw [← Nat.choose_symm (show i ≤ s+i-1 by omega),show s+i-1-i=s-1 by omega]

theorem necessary (b : Bool) (v : W) {s : ℕ} (hs : 0 < s)
    (hz : (neg s ((false,b)::v)).eval 1 = 0) :
    s = 1 ∧ ∃ u, v.map Prod.fst = true :: u ∧ (false ∉ u ∨ true ∉ u) := by
  have h := WordLimit.to_D hs WordPascal.E WordPascal.at_one _
    (WordResidue.necessary hs _ hz)
  rw [choose_eq hs, List.map_cons] at h
  exact StrictLimit.necessary_choose hs WordPascal.pos WordPascal.mixed WordPascal.insert_bound h

theorem of_constant {b : Bool} (w : W) (hn : (!b) ∉ w.map Prod.fst) :
    w = block b (w.map Prod.snd) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨d,c⟩ := e
    rw [List.map_cons,List.mem_cons,not_or] at hn
    have h : d=b := by
      have hne : (!b) ≠ d := hn.1
      cases b <;> cases d <;> simp_all only [Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false]
    subst d
    exact congrArg (List.cons (b,c)) (ih hn.2)

theorem families (b : Bool) (v : W) (hz : (neg 1 ((false,b)::v)).eval 1 = 0) :
    InFirst ((false,b)::v) ∨ InSecond ((false,b)::v) := by
  obtain ⟨_,u,hu,h⟩ := necessary b v (by decide) hz
  rcases v with _ | ⟨⟨d,c⟩,w⟩
  · simp at hu
  simp only [List.map_cons,List.cons.injEq] at hu
  obtain ⟨rfl,rfl⟩ := hu
  rcases h with hn | hn
  · have he : (true,c)::w = block true (c::w.map Prod.snd) :=
      congrArg (List.cons (true,c)) (of_constant (b:=true) w hn)
    rw [he] at hz ⊢
    exact Or.inr ⟨b,_,rfl,(WordInterpolation.classify _ _).mp hz⟩
  · have he := of_constant (b:=false) w hn
    rw [he] at hz ⊢
    obtain rfl := (WordFirst.classify _ _ _).mp hz
    exact Or.inl ⟨_,_,rfl⟩

theorem classify (b : Bool) (v : W) (t : ℤ) :
    Root ((false,b)::v) t ↔ t = -1 ∧ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)) := by
  constructor
  · intro hz
    unfold Root at hz
    split at hz
    · have he := (necessary b v (by omega) hz).1
      rw [he] at hz
      exact ⟨by omega,families _ _ hz⟩
    · exact False.elim (WordNonneg.all_pos _ _ _ hz)
  · rintro ⟨rfl,h⟩
    change (neg 1 ((false,b)::v)).eval 1 = 0
    rcases h with ⟨c,u,he⟩ | ⟨c,u,he,hh⟩
    · rw [he]
      exact (WordFirst.classify _ _ _).mpr rfl
    · rw [he]
      exact (WordInterpolation.classify _ _).mpr hh

theorem simple (b : Bool) (v : W) (hz : Root ((false,b)::v) (-1)) :
    (derivative (neg 1 ((false,b)::v))).eval 1 ≠ 0 := by
  change (neg 1 ((false,b)::v)).eval 1 = 0 at hz
  rcases families b v hz with ⟨c,u,he⟩ | ⟨c,u,he,hh⟩
  · rw [he]
    exact WordFirst.simple _ _ _
  · rw [he] at hz ⊢
    exact WordInterpolation.simple _ _ hz

theorem signs_block (b : Bool) (u : List Bool) :
    (block b u).map Prod.fst = List.replicate u.length b := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    exact congrArg (List.cons b) ih

theorem mass_block (b : Bool) (u : List Bool) :
    (block b u).map Prod.snd = u := by
  simp [block, Function.comp_def]

theorem weak_mass (v : List Bool) : mass ((weak v).map Prod.snd) = 0 := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    change 0 + mass ((weak v).map Prod.snd) = 0
    exact Nat.zero_add _ |>.trans ih

theorem weak_signs (v : List Bool) : (weak v).map Prod.fst = v := by
  simp [weak, Function.comp_def]

theorem weak_block (n : ℕ) (b : Bool) :
    weak (List.replicate n b) = block b (List.replicate n false) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (b,false)) ih

theorem weak_iff (v : List Bool) (t : ℤ) :
    Root (weak (false::v)) t ↔ t = -1 ∧ Inversions.I (false::v) = 1 := by
  change Root ((false,false)::weak v) t ↔ _
  rw [classify]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply (Inversions.I_one_iff _).mpr
    have hsign : (((false,false)::weak v) : W).map Prod.fst = false::v := by
      rw [List.map_cons,weak_signs]
    rcases h with ⟨c,u,he⟩ | ⟨c,u,he,hh⟩
    · refine ⟨0,u.length,?_⟩
      rw [← hsign,he,List.map_cons,List.map_cons,signs_block]
      rfl
    · simp only [List.cons.injEq, Prod.mk.injEq, true_and] at he
      obtain ⟨rfl,he⟩ := he
      have hmass := weak_mass v
      rw [he,mass_block] at hmass
      rw [hmass] at hh
      simp at hh
      have hv := weak_signs v
      rw [he,signs_block,show u.length = 1 by omega] at hv
      rw [← hv]
      exact ⟨0,0,rfl⟩
  · intro h
    obtain ⟨k,rfl⟩ := Inversions.I_one_first_minus h
    exact Or.inl ⟨false,List.replicate k false,congrArg
      (fun w => (false,false)::(true,false)::w) (weak_block _ _)⟩

end PathPeriods.WordIdentity
