module

public import PathPeriods.MarkedBridge
public import PathPeriods.MarkedBudget
public import PathPeriods.MarkedCount
public import PathPeriods.MarkedPeriod

@[expose] public section

/-! One reversal with arbitrary strictness, from the counts to the sharp
bounds. Double zeros at central markings are outside the period theorem. -/

namespace PathPeriods.MarkedFull
open MarkedCount MarkedPeriod Quasi

variable {u v : List Bool} {b : Bool} {A m g p e t : ℕ}

noncomputable def counts (u : List Bool) (b : Bool) (v : List Bool) (N : ℕ) : ℂ :=
  (labels u b v N).card

theorem sequence_eq (u : List Bool) (b : Bool) (v : List Bool) :
    counts u b v = seq (path u b v) := by
  funext N
  exact (coeff_labels u b v N).symm

theorem period_iff_count (hne : 2*h b v ≠ v.length+1) :
    HasPeriod (counts u b v) t ↔
      0 < t ∧ T (u.length+1) (v.length+1) (h b v) ∣ t := by
  rw [sequence_eq]
  exact period_full_iff (Nat.succ_pos _) (Nat.succ_pos _) hne (h_le b v)
    (Nat.add_le_add (B_le u) (B_le v)) (series u b v)

theorem least (u : List Bool) (hne : 2*h b v ≠ v.length+1) :
    let s := T (u.length+1) (v.length+1) (h b v)
    HasPeriod (counts u b v) s ∧ ∀ t, HasPeriod (counts u b v) t → s ≤ t := by
  dsimp only
  rw [sequence_eq]
  exact least_period_full (Nat.succ_pos _) (Nat.succ_pos _) hne (h_le b v)
    (Nat.add_le_add (B_le u) (B_le v)) (series u b v)

/-- Compare the vertex denominator with the period above for noncentral marks. -/
def Lost (u : List Bool) (b : Bool) (v : List Bool) (d : ℕ) : Prop :=
  d ∣ Single.D u.length (v.length+1) ∧ ¬ d ∣ T (u.length+1) (v.length+1) (h b v)

theorem long_test (ha : m+2 ≤ A) (hm : 1 ≤ m) (hp : p.Prime) (he : 0 < e) :
    p^e ∣ Single.D (A-1) m ∧ ¬ p^e ∣ T A m g ↔
      A+m+1 = 2*p^e ∧ MarkedPower.Test m g (p^e) := by
  rw [power_loss_cases (by omega) hm hp he]
  constructor
  · rintro (⟨hc, _⟩ | ⟨_, hn, ht⟩)
    · omega
    · rw [Nat.mod_eq_of_lt (show m < p^e by omega)] at ht
      exact ⟨hn, (MarkedBridge.phase_iff_test hn).mp ht⟩
  · rintro ⟨hn, ht⟩
    right
    rw [Nat.mod_eq_of_lt (show m < p^e by omega)]
    exact ⟨by omega, hn, (MarkedBridge.phase_iff_test hn).mpr ht⟩

theorem test (ha : v.length+2 ≤ u.length) (hp : p.Prime) (he : 0 < e) :
    Lost u b v (p^e) ↔
      u.length+1+(v.length+1)+1 = 2*p^e ∧ MarkedPower.Test (v.length+1) (h b v) (p^e) := by
  exact long_test (A := u.length+1) (by omega) (Nat.succ_pos _) hp he

theorem criterion (ha : v.length+2 ≤ u.length) (hne : 2*h b v ≠ v.length+1)
    (hp : p.Prime) (he : 0 < e) :
    Lost u b v (p^e) ↔
      Even (v.length+1) ∧ u.length+1+(v.length+1)+1 = 2*p^e ∧ Odd p ∧
      p^e ∣ (v.length+2)*MarkedPower.offset (v.length+1) (h b v) := by
  rw [test ha hp he]
  constructor
  · rintro ⟨hn,ht⟩
    obtain ⟨hm,ho,_⟩ := MarkedPower.marked (h_le b v) hne hp (by omega) ht
    exact ⟨hm,hn,ho,(MarkedPower.test_even hm).mp ht⟩
  · rintro ⟨hm,hn,_,hd⟩
    exact ⟨hn,(MarkedPower.test_even hm).mpr hd⟩

theorem mark_cost (hc : b.toNat + v.count true ≤ t) :
    MarkedBudget.Marked (v.length+1) t (h b v) :=
  ⟨b,v,rfl,hc,by cases b <;> rfl⟩

theorem cost (ha : v.length+2 ≤ u.length) (hne : 2*h b v ≠ v.length+1)
    (hp : p.Prime) (he : 0 < e) (hc : b.toNat + v.count true ≤ t)
    (hl : Lost u b v (p^e)) :
    p^e ≤ min (MarkedBudget.H t * (v.length+2)) ((v.length+2)^2/3) := by
  obtain ⟨hn, ht⟩ := (test ha hp he).mp hl
  exact MarkedBudget.cost (mark_cost hc) hne hp (by omega) ht

theorem ratio (hne : 2*h b v ≠ v.length+1) (hp : p.Prime) (he : 0 < e)
    (hl : Lost u b v (p^e)) :
    Single.D u.length (v.length+1) = p * T (u.length+1) (v.length+1) (h b v) :=
  prime_ratio (A := u.length+1) (Nat.succ_pos _) (Nat.succ_pos _) hne (h_le b v) hp he hl

theorem long_equal_iff (ha : v.length+2 ≤ u.length) (hne : 2*h b v ≠ v.length+1) :
    Single.D u.length (v.length+1) = T (u.length+1) (v.length+1) (h b v) ↔
    ¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ Even (v.length+1) ∧
      u.length+1+(v.length+1)+1 = 2*p^e ∧ Odd p ∧
      p^e ∣ (v.length+2)*MarkedPower.offset (v.length+1) (h b v) := by
  constructor
  · rintro heq ⟨p,e,hp,he,hcond⟩
    obtain ⟨hd,ht⟩ := (criterion ha hne hp he).mpr hcond
    exact ht (heq ▸ hd)
  · intro hno
    apply (equal_iff (A := u.length+1) (Nat.succ_pos _) (Nat.succ_pos _)).mpr
    rintro ⟨p,e,hp,he,hl⟩
    have hL : Lost u b v (p^e) :=
      (power_loss_iff (A := u.length+1) (Nat.succ_pos _) (Nat.succ_pos _) hp he).mpr hl
    exact hno ⟨p,e,hp,he,(criterion ha hne hp he).mp hL⟩

theorem realized (t N : ℕ) :
    ∃ (u : List Bool) (b : Bool) (v : List Bool) (p e : ℕ),
    N < v.length+1 ∧ b.toNat + v.count true ≤ t ∧ 2*h b v < v.length+1 ∧
    v.length+2 ≤ u.length ∧ Nat.Prime p ∧ 0 < e ∧
    Lost u b v (p^e) ∧ p^e = MarkedBudget.H t * (v.length+2) ∧
    HasPeriod (counts u b v) (T (u.length+1) (v.length+1) (h b v)) ∧
    ∀ s, HasPeriod (counts u b v) s → T (u.length+1) (v.length+1) (h b v) ≤ s := by
  obtain ⟨m,g,a,p,e,hN,⟨b,v,hm,hc,hg⟩,hne,ha,hp,_,he,hn,ht,heq⟩ :=
    MarkedBudget.sharp t N
  have hh : h b v = g := by
    rw [← hg]
    cases b <;> rfl
  let u := List.replicate a false
  have hu : u.length = a := List.length_replicate
  refine ⟨u,b,v,p,e,by omega,hc,by omega,by omega,hp,he,?_,by rw [heq, ← hm],least u (by omega)⟩
  rw [test (by omega) hp he,hh,hm,hu]
  exact ⟨by omega,ht⟩

/-- Both equality markings of the quadratic bound give ratio three
for the original count. -/
theorem quadratic (s : ℕ) (hs : 2 ≤ s) :
    let m := 3^s - 1
    let d := 3^(2*s-1)
    let y := 3^(s-1)
    ∀ g : ℕ, g = m/2 - y ∨ g = m/2 + y →
      ∃ (u : List Bool) (b : Bool) (v : List Bool),
        v.length+1 = m ∧ u.length+m+2 = 2*d ∧ h b v = g ∧
        3*d = (m+1)^2 ∧ Lost u b v d ∧
        Single.D u.length m = 3 * T (u.length+1) m g ∧
        HasPeriod (counts u b v) (T (u.length+1) m g) ∧
        ∀ t, HasPeriod (counts u b v) t → T (u.length+1) m g ≤ t := by
  dsimp only
  intro g hg
  obtain ⟨_,hd,he,ht⟩ := MarkedPower.marked_construction s hs
  obtain ⟨hle,hne,_,hc⟩ := ht g hg
  have hx : 3^1 ≤ 3^s := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨b,v,hm,hh⟩ := h_range (by omega) hle
  let u := List.replicate (2*3^(2*s-1) - (3^s-1) - 2) false
  have hu : u.length = 2*3^(2*s-1) - (3^s-1) - 2 := List.length_replicate
  have hp : Nat.Prime 3 := by decide
  have hl : Lost u b v (3^(2*s-1)) := by
    rw [test (by omega) hp (by omega), hh, hm]
    exact ⟨by omega,hc⟩
  refine ⟨u,b,v,hm,by omega,hh,he,hl,?_⟩
  rw [← hm, ← hh]
  exact ⟨ratio (by omega) hp (by omega) hl, least u (by omega)⟩

end PathPeriods.MarkedFull
