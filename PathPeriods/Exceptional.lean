module

public import Init

@[expose] public section

/-!
Arithmetic for the exceptional product with A = a + 2, B = k + 2,
S = A + B and n = S - 1. Both a and k may be zero.
-/

namespace PathPeriods.Exceptional

/-- The index of the numerator factor. -/
def S (a k : Nat) : Nat := (a+2) + (k+2)

/-- Multiplicity in the unreduced denominator at a primitive d-th root. -/
def W (a k d : Nat) : Nat :=
  a/d + k/d + (if d ∣ a+2 then 1 else 0) + (if d ∣ k+2 then 1 else 0) +
    (if d ∣ S a k - 1 then 1 else 0)

/-- Count both boundary residues even when they coincide at d = 2. -/
def boundary (x d : Nat) : Nat :=
  (if x = 1 then 1 else 0) + (if x = d-1 then 1 else 0)

variable {a k d : Nat}

private theorem shift (a : Nat) (hd : 1 < d) :
    (a+2)/d = a/d + (if d ∣ a+2 then 1 else 0) +
      (if (a+2)%d = 1 then 1 else 0) := by
  have h : (a+2)%d = 1 ↔ d ∣ a+1 := by
    change (a+1+1)%d = 1 ↔ d ∣ a+1
    rw [Nat.add_mod, Nat.mod_eq_of_lt hd, Nat.dvd_iff_mod_eq_zero]
    have hlt := Nat.mod_lt (a+1) (show 0 < d by omega)
    by_cases he : (a+1)%d + 1 < d
    · rw [Nat.mod_eq_of_lt he]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.sub_eq_zero_of_le (by omega), Nat.zero_mod]
      omega
  rw [Nat.succ_div, Nat.succ_div]
  simp only [h, show a+1+1 = a+2 by omega]
  omega

/-- At a divisor of the sum, the two residues are either both zero or complementary. -/
theorem residues (hd : 1 < d) (h : d ∣ S a k) :
    ((a+2)%d = 0 ∧ (k+2)%d = 0) ∨ (a+2)%d + (k+2)%d = d := by
  have hmod := Nat.dvd_iff_mod_eq_zero.mp h
  rw [S, Nat.add_mod] at hmod
  have ha := Nat.mod_lt (a+2) (show 0 < d by omega)
  have hk := Nat.mod_lt (k+2) (show 0 < d by omega)
  by_cases he : (a+2)%d + (k+2)%d < d
  · rw [Nat.mod_eq_of_lt he] at hmod
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    omega

private theorem prev (hd : 1 < d) (h : d ∣ S a k) : ¬ d ∣ S a k - 1 := by
  intro hn
  have hS : 0 < S a k := by unfold S; omega
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub h hn)
  omega

theorem quotient (hd : 1 < d) (h : d ∣ S a k) :
    S a k / d = W a k d + boundary ((a+2)%d) d +
      (if (a+2)%d = 0 then 0 else 1) := by
  have hprev := prev hd h
  have hs : S a k / d = (a+2)/d + (k+2)/d +
      (if d ≤ (a+2)%d + (k+2)%d then 1 else 0) := Nat.add_div (by omega)
  rw [hs, shift a hd, shift k hd, W, boundary, ite_eq_right hprev]
  have hxy : (k+2)%d = 1 ↔ (a+2)%d = d-1 := by
    rcases residues hd h with h₁ | h₂ <;> omega
  simp only [hxy]
  rcases residues hd h with ⟨hx,hy⟩ | hxy
  · rw [ite_eq_right (show ¬d ≤ (a+2)%d + (k+2)%d by omega), ite_eq_left hx]
    omega
  · have hk := Nat.mod_lt (k+2) (show 0 < d by omega)
    rw [ite_eq_left (show d ≤ (a+2)%d + (k+2)%d by omega),
        ite_eq_right (show (a+2)%d ≠ 0 by omega)]
    omega

/-- The all-length test for an entire pole to be removed by the numerator. -/
theorem cancellation (a k : Nat) (hd : 1 < d) :
    d ∣ S a k ∧ W a k d = 1 ↔
    d ∣ S a k ∧ (a+2)%d ≠ 0 ∧
      S a k / d = 2 + (if (a+2)%d = 1 then 1 else 0) +
        (if (a+2)%d = d-1 then 1 else 0) := by
  constructor
  · rintro ⟨h, hw⟩
    have hx : (a+2)%d ≠ 0 := by
      intro he
      have hk := Nat.mod_lt (k+2) (show 0 < d by omega)
      have hy : (k+2)%d = 0 := by
        rcases residues hd h with h₁ | h₂ <;> omega
      rw [W, ite_eq_left (Nat.dvd_iff_mod_eq_zero.mpr he),
          ite_eq_left (Nat.dvd_iff_mod_eq_zero.mpr hy), ite_eq_right (prev hd h)] at hw
      exact Nat.succ_ne_zero _ (Nat.succ.inj hw)
    refine ⟨h, hx, ?_⟩
    rw [quotient hd h, ite_eq_right hx, hw, boundary]
    omega
  · rintro ⟨h, hx, hs⟩
    refine ⟨h, ?_⟩
    rw [quotient hd h, ite_eq_right hx, boundary] at hs
    omega

/-- If one arm is shorter than d - 1, no boundary correction occurs. -/
theorem short_arm (hd : 1 < d) (hk : k+2+1 < d) :
    d ∣ S a k ∧ W a k d = 1 ↔ S a k = 2*d := by
  rw [cancellation a k hd]
  have hres (h : d ∣ S a k) : (a+2)%d + (k+2) = d := by
    have hy : (k+2)%d = k+2 := Nat.mod_eq_of_lt (by omega)
    rcases residues hd h with h₁ | h₂ <;> omega
  constructor
  · rintro ⟨h, _, hq⟩
    have hx := hres h
    rw [ite_eq_right (show (a+2)%d ≠ 1 by omega),
        ite_eq_right (show (a+2)%d ≠ d-1 by omega)] at hq
    have hm := Nat.div_mul_cancel h
    rw [hq] at hm
    exact hm.symm
  · intro he
    have h : d ∣ S a k := by rw [he]; exact Nat.dvd_mul_left d 2
    have hx := hres h
    refine ⟨h, by omega, ?_⟩
    rw [ite_eq_right (show (a+2)%d ≠ 1 by omega),
        ite_eq_right (show (a+2)%d ≠ d-1 by omega), he, Nat.mul_div_cancel _ (by omega)]

/-- Except for the simultaneous correction at d = 2, an exceptional loss
forces the index S to be at most 3d. -/
theorem cancellation_index (hd : 1 < d) (hc : d ∣ S a k ∧ W a k d = 1) :
    S a k = 2*d ∨ S a k = 3*d ∨ (d = 2 ∧ S a k = 8) := by
  obtain ⟨h, _, he⟩ := (cancellation a k hd).mp hc
  have hm := Nat.div_mul_cancel h
  rw [he] at hm
  split at hm <;> split at hm
  · have hd₂ : d = 2 := by omega
    subst d
    exact .inr (.inr ⟨rfl, hm.symm⟩)
  · exact .inr (.inl hm.symm)
  · exact .inr (.inl hm.symm)
  · exact .inl hm.symm

/-- With m = k+2 and a ≥ 2(m+1) only the order S/2 can disappear. -/
theorem long_arm (hd : 1 < d) (ha : 2*(k+2+1) ≤ a) :
    d ∣ S a k ∧ W a k d = 1 ↔ S a k = 2*d := by
  have hS : S a k = (a+2)+(k+2) := rfl
  by_cases hk : k+2+1 < d
  · exact short_arm hd hk
  · constructor
    · intro hc
      rcases cancellation_index hd hc with h | h | h <;> omega
    · intro he
      omega

theorem fixed_m {m : Nat} (hm : 2 ≤ m) (hd : 1 < d) (ha : 2*(m+1) ≤ a) :
    d ∣ a+2+m ∧ W a (m-2) d = 1 ↔ a+2+m = 2*d := by
  have h := long_arm (k := m-2) hd (a := a) (by omega)
  simpa only [S, Nat.sub_add_cancel hm] using h

/-- An alternative test without a quotient. The last case comes only from
counting both boundary indicators at d = 2. -/
theorem cancellation_cases (a k : Nat) (hd : 1 < d) :
    d ∣ S a k ∧ W a k d = 1 ↔
      (S a k = 2*d ∧ 1 < (a+2)%d ∧ (a+2)%d < d-1) ∨
      (S a k = 3*d ∧ 2 < d ∧ ((a+2)%d = 1 ∨ (a+2)%d = d-1)) ∨
      (S a k = 8 ∧ d = 2 ∧ (a+2)%d = 1) := by
  rw [cancellation a k hd]
  have hx := Nat.mod_lt (a+2) (show 0 < d by omega)
  constructor
  · rintro ⟨h, hne, he⟩
    have hm := Nat.div_mul_cancel h
    rw [he] at hm
    split at hm <;> split at hm
    · have he₂ : d = 2 := by omega
      subst d
      exact .inr (.inr ⟨hm.symm, rfl, by omega⟩)
    · exact .inr (.inl ⟨hm.symm, by omega, by omega⟩)
    · exact .inr (.inl ⟨hm.symm, by omega, by omega⟩)
    · exact .inl ⟨hm.symm, by omega, by omega⟩
  · rintro (⟨he,h₁,h₂⟩ | ⟨he,h₁,h₂⟩ | ⟨he,rfl,hx₁⟩)
    · rw [he, Nat.mul_div_cancel _ (by omega)]
      exact ⟨Nat.dvd_mul_left _ _, by omega, by split <;> split <;> omega⟩
    · rw [he, Nat.mul_div_cancel _ (by omega)]
      exact ⟨Nat.dvd_mul_left _ _, by omega, by split <;> split <;> omega⟩
    · rw [he, hx₁]
      decide

/-- A cancelled order cannot divide either shifted arm. Its one occurrence
in the denominator is among the factors of Q_a or Q_k. -/
theorem one_occurrence (hd : 1 < d) (hc : d ∣ S a k ∧ W a k d = 1) :
    ¬ d ∣ a+2 ∧ ¬ d ∣ k+2 ∧ ¬ d ∣ S a k - 1 ∧ a/d + k/d = 1 := by
  obtain ⟨h, hx, _⟩ := (cancellation a k hd).mp hc
  have ha : ¬ d ∣ a+2 := fun ha => hx (Nat.dvd_iff_mod_eq_zero.mp ha)
  have hk : ¬ d ∣ k+2 := by
    intro hk
    apply ha
    have ht := Nat.dvd_sub h hk
    rwa [S, Nat.add_sub_cancel] at ht
  have hn := prev hd h
  exact ⟨ha, hk, hn, by simpa [W, ha, hk, hn] using hc.2⟩

theorem no_larger_multiple {e : Nat} (hd : 1 < d) (hc : d ∣ S a k ∧ W a k d = 1)
    (hde : d ∣ e) (hlt : d < e) : W a k e = 0 := by
  obtain ⟨ha, hk, hn, hu⟩ := one_occurrence hd hc
  have hge := Nat.le_of_dvd (show 0 < e-d by omega) (Nat.dvd_sub hde (Nat.dvd_refl d))
  have hla := (Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mp
    (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right (a/d) (k/d)) (Nat.le_of_eq hu)))
  have hlk := (Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mp
    (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left (k/d) (a/d)) (Nat.le_of_eq hu)))
  have hea : ¬ e ∣ a+2 := fun h => ha (Nat.dvd_trans hde h)
  have hek : ¬ e ∣ k+2 := fun h => hk (Nat.dvd_trans hde h)
  have hen : ¬ e ∣ S a k - 1 := fun h => hn (Nat.dvd_trans hde h)
  simp [W, hea, hek, hen, Nat.div_eq_of_lt (show a < e by omega),
    Nat.div_eq_of_lt (show k < e by omega)]

/-- Every nontrivial proper divisor of a cancelled order survives. -/
theorem proper_divisor {e : Nat} (hd : 1 < d) (hc : d ∣ S a k ∧ W a k d = 1)
    (he : 1 < e) (hed : e ∣ d) (hlt : e < d) : 1 < W a k e := by
  have hd₀ : 0 < d := by omega
  have he₀ : 0 < e := by omega
  have hge := Nat.le_of_dvd (show 0 < d-e by omega) (Nat.dvd_sub hed (Nat.dvd_refl e))
  have hu := (one_occurrence hd hc).2.2.2
  have h₁ := Nat.zero_le (a/e)
  have h₂ := Nat.zero_le (k/e)
  by_cases ha : d ≤ a
  · have hq := (Nat.le_div_iff_mul_le he₀).mpr (show 2*e ≤ a by omega)
    unfold W
    omega
  · have hk : d ≤ k := by
      rw [Nat.div_eq_of_lt (by omega)] at hu
      have := (Nat.le_div_iff_mul_le hd₀).mp (show 1 ≤ k/d by omega)
      omega
    have hq := (Nat.le_div_iff_mul_le he₀).mpr (show 2*e ≤ k by omega)
    unfold W
    omega

/-- The threshold in fixed_m is optimal for each m. One step below it,
the order m+1 vanishes through the case S = 3d. -/
theorem sharp {m : Nat} (hm : 2 ≤ m) :
    (m+1) ∣ S (2*m+1) (m-2) ∧ W (2*m+1) (m-2) (m+1) = 1 ∧
      S (2*m+1) (m-2) ≠ 2*(m+1) := by
  have hs : S (2*m+1) (m-2) = 3*(m+1) := by unfold S; omega
  have hx : (2*m+1+2) % (m+1) = 1 := by
    rw [show 2*m+1+2 = 2*(m+1)+1 by omega, Nat.add_mod,
        Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_mul_left (m+1) 2), Nat.zero_add,
        Nat.mod_eq_of_lt (show 1 < m+1 by omega), Nat.mod_eq_of_lt (by omega)]
  have hc := (cancellation_cases (2*m+1) (m-2) (d := m+1) (by omega)).mpr
    (.inr (.inl ⟨hs, by omega, .inl hx⟩))
  exact ⟨hc.1, hc.2, by omega⟩

end PathPeriods.Exceptional
