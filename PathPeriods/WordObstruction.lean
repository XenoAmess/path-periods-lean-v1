module

public import PathPeriods.MarkedFull
public import PathPeriods.WordClassification

@[expose] public section
noncomputable section

namespace PathPeriods.WordObstruction

open Word WordFull WordSub Asymptotics Filter

private theorem mass_eq (v : List Bool) : mass v = v.count true := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [MarkedCount.count_cons, ← ih]
    simp [mass]

private theorem weight_eq (v : List Bool) : WordSecond.weight v = MarkedCount.B v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [WordSecond.weight, MarkedCount.B, MarkedCount.count_cons, mass_eq, ih]

/-- The weak prefix in Word.prepend contributes no extra monomial. -/
private theorem period (a : ℕ) (b : Bool) (v : List Bool)
    (hne : 2 * MarkedCount.h b v ≠ v.length+1) :
    T a ((false,b)::block true v) =
      MarkedPeriod.T (a+1) (v.length+1) (MarkedCount.h b v) := by
  let w := (false,b)::block true v
  have hs := WordSeries.series a ((false,b)::block true v)
  rw [WordSecondPole.numerator, List.length_cons, block_length,
    show a+(v.length+1)+1 = a+1+(v.length+1) by omega, mass_eq, weight_eq] at hs
  have hm := MarkedPeriod.least_period (Nat.succ_pos a) (Nat.succ_pos v.length)
    hne (MarkedCount.h_le b v) (MarkedCount.B_le v) hs
  have hw := WordFull.marked a w
  exact Nat.le_antisymm (hw.2.2.2.1 _ hm.1) (hm.2 _ hw.2.2.1)

private theorem outside (b : Bool) (v : List Bool) (hl : 2 ≤ v.length)
    (hne : 2 * MarkedCount.h b v ≠ v.length+1) :
    ¬ (InFirst ((false,b)::block true v) ∨ InSecond ((false,b)::block true v)) := by
  rintro (⟨c,u,he⟩ | ⟨c,u,he,hh⟩)
  · obtain _ | ⟨x, _ | ⟨y,v⟩⟩ := v
    · simp at hl
    · simp at hl
    cases u <;> simp [block] at he
  · have hb := (List.cons.inj he).1
    have hu := congrArg (List.map Prod.snd) (List.cons.inj he).2
    rw [WordIdentity.mass_block, WordIdentity.mass_block] at hu
    have hbc : b = c := congrArg Prod.snd hb
    rw [mass_eq] at hh
    exact hne (by rw [MarkedCount.h, hbc, hu]; exact hh)

/-- For every s ≥ 2, the suffix has one minus and at least one strict plus.
WordFull.marked identifies T with the least period for the weak prefix. -/
theorem quadratic (s : ℕ) (hs : 2 ≤ s) :
    let m := 3^s - 1
    ∃ (a : ℕ) (b : Bool) (v : List Bool),
      let w := (false,b)::block true v
      w.length = m ∧ 0 < v.count true ∧ ¬ (InFirst w ∨ InSecond w) ∧
      3 * (a + m + 2) = 2 * (m+1)^2 ∧ T a w < D (signs a w) := by
  let m := 3^s - 1
  let d := 3^(2*s-1)
  let g := m/2 + 3^(s-1)
  obtain ⟨u,b,v,hm,ha,hg,hd,hl,_⟩ := MarkedFull.quadratic s hs g (.inr rfl)
  obtain ⟨_,hmd,_,ht⟩ := MarkedPower.marked_construction s hs
  have hm' : 3^2 ≤ 3^s := Nat.pow_le_pow_right (by decide) hs
  have hy : 3^1 ≤ 3^(s-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hne : 2 * MarkedCount.h b v ≠ v.length+1 := by
    rw [hg,hm]
    exact (ht g (.inr rfl)).2.1
  have hv : 0 < v.count true := by
    unfold MarkedCount.h g m at hg
    cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true,
      Bool.toNat_false] at hg <;> omega
  let w := (false,b)::block true v
  have hD : d ∣ D (signs u.length w) :=
    WordGeometry.size_dvd_D (WordRatio.initial_size w (by unfold d; omega) (by unfold d; omega))
  have hT : ¬ d ∣ T u.length w := by
    rw [show w = (false,b)::block true v from rfl, period _ _ _ hne]
    exact hl.2
  refine ⟨u.length,b,v,by rw [List.length_cons,block_length,hm],hv,
    outside b v (by omega) hne,by omega,?_⟩
  exact lt_of_le_of_ne (Nat.le_of_dvd (WordGeometry.D_pos _) (T_dvd_D _ _))
    (fun he => hT (he.symm ▸ hD))

/-- Any candidate threshold o(m²) fails for arbitrarily large m,
even with just one minus and outside both exceptional families. -/
theorem no_subquadratic (f : ℕ → ℕ)
    (hf : (fun m => (f m : ℝ)) =o[atTop] (fun m : ℕ => (m : ℝ)^2)) (M : ℕ) :
    ∃ (m a : ℕ) (b : Bool) (v : List Bool),
      let w := (false,b)::block true v
      M ≤ m ∧ w.length = m ∧ 0 < v.count true ∧ ¬ (InFirst w ∨ InSecond w) ∧
      3 * (a + m + 2) = 2 * (m+1)^2 ∧ f m ≤ a ∧ T a w < D (signs a w) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.def (show (0 : ℝ) < 1/3 by norm_num))
  let s := M+N+2
  let m := 3^s - 1
  have hs : 2 ≤ s := by unfold s; omega
  have hm : M+N+2 ≤ m := by
    have h : s < 3^s := Nat.lt_pow_self (by decide)
    unfold m s at *
    omega
  obtain ⟨a,b,v,hl,hv,he,ha,ht⟩ := quadratic s hs
  refine ⟨m,a,b,v,by omega,hl,hv,he,ha,?_,ht⟩
  have hf' := hN m (by omega)
  rw [Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg _)] at hf'
  have hfm : 3 * f m ≤ m^2 := by
    have h : (3 : ℝ) * f m ≤ (m : ℝ)^2 := by linarith
    exact_mod_cast h
  change 3 * (a + m + 2) = 2 * (m+1)^2 at ha
  nlinarith

end PathPeriods.WordObstruction
