module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-!
Prime powers in the marked one-minus test. Write X = m + 1 and
y = |m/2 - h| in the noncentral even case. The proof splits the
prime power across X and y, without estimating the gcd of these factors.
-/

namespace PathPeriods.MarkedPower

variable {X y p e a b d m h : ℕ}

private theorem proper_divisor (hdiv : a ∣ b) (hlt : a < b) : 2 * a ≤ b := by
  obtain ⟨k, rfl⟩ := hdiv
  have hk : 2 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left a (show k ≤ 1 by omega)
    rw [Nat.mul_one] at this
    omega
  rw [Nat.mul_comm 2]
  exact Nat.mul_le_mul_left a hk

/-- A proper divisor of an odd integer is at most one third of it. -/
theorem odd_divisor (hb : Odd b) (hdiv : a ∣ b) (hlt : a < b) : 3 * a ≤ b := by
  obtain ⟨k, rfl⟩ := hdiv
  have hk : 3 ≤ k := by
    by_contra hn
    have hne : k ≠ 2 := by
      intro he
      rw [he] at hb
      exact hb.not_two_dvd_nat (Nat.dvd_mul_left 2 a)
    have := Nat.mul_le_mul_left a (show k ≤ 1 by omega)
    rw [Nat.mul_one] at this
    omega
  rw [Nat.mul_comm 3]
  exact Nat.mul_le_mul_left a hk

/-- Among two divisors of the same prime power, the smaller divides the larger. -/
theorem comparable (hp : Nat.Prime p) (ha : a ∣ p ^ e) (hb : b ∣ p ^ e) (hlt : a < b) :
    a ∣ b := by
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
  apply Nat.pow_dvd_pow
  by_contra h
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_right hp.pos (by omega)) hlt

/-- The factor extracted from y is always at most X/3 if the entire first
factor X occurs. Otherwise the factor extracted from X is at most X/3. -/
theorem bound_or_equal (hX : Odd X) (hy : 0 < y) (hyX : 2 * y < X)
    (hp : Nat.Prime p) (hdiv : p ^ e ∣ X * y) :
    3 * p ^ e < X ^ 2 ∨
      3 * p ^ e = X ^ 2 ∧ 3 * y = X ∧ p ^ e = X * y := by
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hdiv
  have hb' := Nat.le_of_dvd hy hb
  have hbX : b < X := by omega
  have hX' : 0 < X := by omega
  have ha' := Nat.le_of_dvd hX' ha
  by_cases he : a = X
  · subst a
    have hbD : b ∣ p ^ e := hab ▸ Nat.dvd_mul_left b X
    have hXD : X ∣ p ^ e := hab ▸ Nat.dvd_mul_right X b
    have hle := odd_divisor hX (comparable hp hbD hXD hbX) hbX
    rw [← hab, Nat.mul_left_comm, pow_two]
    by_cases h : 3 * b = X
    · have hby : b = y := by
        by_contra hne
        have := proper_divisor hb (by omega)
        omega
      exact Or.inr ⟨by rw [h], by omega, by rw [hby]⟩
    · exact Or.inl (Nat.mul_lt_mul_of_pos_left (by omega) hX')
  · have hle := odd_divisor hX ha (by omega)
    left
    rw [← hab, ← Nat.mul_assoc, pow_two]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) (Nat.mul_lt_mul_of_pos_left hbX hX')

/-- The bound and its exact equality case. The hypotheses allow all
prime bases. The power of two case is impossible by coprimality. -/
theorem sharp (hX : Odd X) (hy : 0 < y) (hyX : 2 * y < X)
    (hp : Nat.Prime p) (hd : X < p ^ e) (hdiv : p ^ e ∣ X * y) :
    3 * p ^ e ≤ X ^ 2 ∧
      (3 * p ^ e = X ^ 2 ↔
        (∃ s : ℕ, 2 ≤ s ∧ X = 3 ^ s) ∧ 3 * y = X ∧ p ^ e = X ^ 2 / 3) := by
  have h := bound_or_equal hX hy hyX hp hdiv
  refine ⟨by omega, ?_⟩
  constructor
  · intro he
    obtain ⟨_, hy', heq⟩ := h.resolve_left (by omega)
    have hXD : X ∣ p ^ e := by rw [heq]; exact Nat.dvd_mul_right _ _
    have h₃ : 3 ∣ X := ⟨y, hy'.symm⟩
    have hp₃ : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_trans h₃ hXD))
    subst p
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hXD
    refine ⟨⟨s, ?_, hs⟩, hy', by omega⟩
    by_contra ht
    have h₁ : 3 ^ s ≤ 3 := Nat.pow_le_pow_right (by decide) (show s ≤ 1 by omega)
    have hy₁ : y = 1 := by omega
    rw [heq, hy₁, Nat.mul_one] at hd
    exact Nat.lt_irrefl _ hd
  · rintro ⟨_, hy', hd'⟩
    have h₃ : 3 ∣ X ^ 2 := by
      rw [pow_two]
      exact Nat.dvd_trans (show 3 ∣ X from ⟨y, hy'.symm⟩) (Nat.dvd_mul_right _ _)
    rw [hd', Nat.mul_div_cancel' h₃]

/-- Every equality case occurs, with X = 3^s, y = 3^(s-1) and d = 3^(2s-1). -/
theorem construction (s : ℕ) (hs : 2 ≤ s) :
    Odd (3 ^ s) ∧ 0 < 3 ^ (s - 1) ∧ 2 * 3 ^ (s - 1) < 3 ^ s ∧
    3 ^ s < 3 ^ (2 * s - 1) ∧ 3 ^ (2 * s - 1) ∣ 3 ^ s * 3 ^ (s - 1) ∧
    3 * 3 ^ (2 * s - 1) = (3 ^ s) ^ 2 := by
  have hy : 0 < 3 ^ (s - 1) := Nat.pow_pos (by decide)
  have he : 3 * 3 ^ (s - 1) = 3 ^ s := by
    rw [← Nat.pow_succ', show (s - 1).succ = s by omega]
  have hd : 3 ^ (2 * s - 1) = 3 ^ s * 3 ^ (s - 1) := by
    rw [← Nat.pow_add, show 2 * s - 1 = s + (s - 1) by omega]
  refine ⟨(show Odd 3 by decide).pow, hy, by omega,
    Nat.pow_lt_pow_right (by decide) (by omega), by rw [hd], ?_⟩
  rw [hd, Nat.mul_left_comm, he, pow_two]

/-- Congruence for an arbitrary marking. The positive term 2hX is moved
to the right so that both sides can be written as natural numbers. -/
def Test (m h d : ℕ) : Prop :=
  (m + 1) * m ≡ m * d + (m + 1) * (2 * h) [MOD 2 * d]

/-- Distance of the marking from the centre for even m. -/
def offset (m h : ℕ) : ℕ := m / 2 - h + (h - m / 2)

private theorem abs_modEq (a b k : ℕ) :
    a ≡ b [MOD k] ↔ k ∣ a - b + (b - a) := by
  by_cases hab : a ≤ b
  · rw [Nat.modEq_iff_dvd' hab, Nat.sub_eq_zero_of_le hab, Nat.zero_add]
  · have hba := Nat.le_of_not_ge hab
    rw [show (a ≡ b [MOD k]) ↔ b ≡ a [MOD k] from ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩,
      Nat.modEq_iff_dvd' hba, Nat.sub_eq_zero_of_le hba, Nat.add_zero]

theorem test_even (hm : Even m) : Test m h d ↔ d ∣ (m + 1) * offset m h := by
  have he : 2 ∣ m := even_iff_two_dvd.mp hm
  have h₀ : m * d ≡ 0 [MOD 2 * d] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_right he _)
  have heq : m * d + (m + 1) * (2 * h) ≡ (m + 1) * (2 * h) [MOD 2 * d] := by
    simpa only [Nat.zero_add] using h₀.add_right ((m + 1) * (2 * h))
  have hd : m - 2 * h + (2 * h - m) = 2 * offset m h := by unfold offset; omega
  rw [Test, show ((m + 1) * m ≡ m * d + (m + 1) * (2 * h) [MOD 2 * d]) ↔
      (m + 1) * m ≡ (m + 1) * (2 * h) [MOD 2 * d] from
    ⟨fun h => h.trans heq, fun h => h.trans heq.symm⟩,
    abs_modEq, ← Nat.mul_sub, ← Nat.mul_sub, ← Nat.mul_add, hd,
    Nat.mul_left_comm, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]

/-- Odd m cannot give a prime-power solution above X. -/
theorem test_forces_even (hp : Nat.Prime p) (hd : m + 1 < p ^ e)
    (ht : Test m h (p ^ e)) : Even m := by
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  have he : 2 ∣ m + 1 := by rw [Nat.odd_iff] at ho; omega
  have h₂ := (ht.dvd_iff (Nat.dvd_mul_right 2 _)).mp (dvd_mul_of_dvd_left he _)
  have h₂' := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left he _)).mpr h₂
  rcases hp.eq_two_or_odd with rfl | hodd
  · have h₁ := ht.of_dvd (Nat.dvd_mul_left (2 ^ e) 2)
    have h₀ : m * 2 ^ e ≡ 0 [MOD 2 ^ e] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left _ _)
    have h' := h₁.trans (h₀.add_right ((m + 1) * (2 * h)))
    rw [Nat.zero_add, abs_modEq, ← Nat.mul_sub, ← Nat.mul_sub, ← Nat.mul_add] at h'
    have hgap : Odd (m - 2 * h + (2 * h - m)) := by
      rw [Nat.odd_iff] at ho ⊢
      omega
    have hc := (Nat.coprime_two_left.mpr hgap).pow_left e
    exact Nat.not_le_of_gt hd (Nat.le_of_dvd (Nat.succ_pos m) (hc.dvd_of_dvd_mul_right h'))
  · exact (ho.mul (Nat.odd_iff.mpr hodd).pow).not_two_dvd_nat h₂'

/-- For a noncentral marking with 0 ≤ h ≤ m, the original congruence
forces even m, an odd prime base and the sharp quadratic bound. -/
theorem marked (hh : h ≤ m) (hne : 2 * h ≠ m) (hp : Nat.Prime p)
    (hd : m + 1 < p ^ e) (ht : Test m h (p ^ e)) :
    Even m ∧ Odd p ∧ 3 * p ^ e ≤ (m + 1) ^ 2 ∧
      (3 * p ^ e = (m + 1) ^ 2 ↔
        (∃ s : ℕ, 2 ≤ s ∧ m + 1 = 3 ^ s) ∧ 3 * offset m h = m + 1 ∧
          p ^ e = (m + 1) ^ 2 / 3) := by
  have hm := test_forces_even hp hd ht
  have hdiv := (test_even hm).mp ht
  have he := Nat.even_iff.mp hm
  have hx : Odd (m + 1) := Nat.odd_iff.mpr (by omega)
  have hy : 0 < offset m h := by unfold offset; omega
  have hyx : 2 * offset m h < m + 1 := by unfold offset; omega
  refine ⟨hm, ?_, sharp hx hy hyx hp hd hdiv⟩
  rcases hp.eq_two_or_odd with rfl | ho
  · have hc := (Nat.coprime_two_left.mpr hx).pow_left e
    have := Nat.le_of_dvd hy (hc.dvd_of_dvd_mul_left hdiv)
    omega
  · exact Nat.odd_iff.mpr ho

/-- Both markings at distance X/3 from the centre satisfy the congruence
in every member of the equality family. -/
theorem marked_construction (s : ℕ) (hs : 2 ≤ s) :
    let m := 3 ^ s - 1
    let y := 3 ^ (s - 1)
    let d := 3 ^ (2 * s - 1)
    Even m ∧ m + 1 < d ∧ 3 * d = (m + 1) ^ 2 ∧
      ∀ h : ℕ, h = m / 2 - y ∨ h = m / 2 + y →
        h ≤ m ∧ 2 * h ≠ m ∧ offset m h = y ∧ Test m h d := by
  obtain ⟨ho, hy, hyx, hd, hdiv, he⟩ := construction s hs
  rw [Nat.odd_iff] at ho
  have hm : Even (3 ^ s - 1) := Nat.even_iff.mpr (by omega)
  have hx : 3 ^ s - 1 + 1 = 3 ^ s := by omega
  dsimp only
  refine ⟨hm, by omega, by rw [hx, he], ?_⟩
  intro h hh
  have hy' : offset (3 ^ s - 1) h = 3 ^ (s - 1) := by unfold offset; omega
  refine ⟨by omega, by omega, hy', (test_even hm).mpr ?_⟩
  rwa [hx, hy']

end PathPeriods.MarkedPower
