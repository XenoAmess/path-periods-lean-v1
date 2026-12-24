module

public import PathPeriods.MarkedPower

@[expose] public section

/-!
The sharp linear bound when the number of strict suffix edges is fixed.
The first edge of the suffix is the minus and all remaining edges are pluses.
Booleans in a marking record strictness, with true for a strict edge.
-/

namespace PathPeriods.MarkedBudget

open MarkedPower

variable {t m h X y p e j s q : ℕ}

def OddPower (q : ℕ) : Prop :=
  ∃ p j : ℕ, Nat.Prime p ∧ Odd p ∧ 0 < j ∧ q = p ^ j

/-- The largest odd prime power at most 2t+3. -/
noncomputable def H (t : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest OddPower (2 * t + 3)

theorem H_spec (t : ℕ) : OddPower (H t) ∧ H t ≤ 2 * t + 3 := by
  classical
  have h₃ : OddPower 3 := ⟨3, 1, Nat.prime_three, by decide, Nat.zero_lt_one, rfl⟩
  exact ⟨Nat.findGreatest_spec (by omega) h₃, Nat.findGreatest_le _⟩

theorem le_H (hq : OddPower q) (hle : q ≤ 2 * t + 3) : q ≤ H t := by
  classical
  exact Nat.le_findGreatest hle hq

/-- The marking has length m, at most t strict edges, and parameter h. -/
def Marked (m t h : ℕ) : Prop :=
  ∃ (minus : Bool) (plus : List Bool), plus.length + 1 = m ∧
    minus.toNat + plus.count true ≤ t ∧ 1 - minus.toNat + plus.count true = h

theorem marking_bounds (hb : Marked m t h) : h ≤ m ∧ h ≤ t + 1 := by
  obtain ⟨_, plus, hlen, hc, hv⟩ := hb
  have hle : plus.count true ≤ plus.length := List.count_le_length
  omega

/-- A positive h is realized with a weak minus followed by h-1 strict pluses. -/
theorem realize (hh : 0 < h) (hm : h ≤ m) (ht : h ≤ t + 1) : Marked m t h := by
  refine ⟨false, List.replicate (h - 1) true ++ List.replicate (m - h) false, ?_⟩
  simp [List.count_replicate]
  omega

/-- Split a prime power between the two factors. The smaller factor divides both. -/
theorem common_power (hp : Nat.Prime p) (hy : 0 < y) (hyX : y ≤ X)
    (hd : X < p ^ e) (hdiv : p ^ e ∣ X * y) :
    ∃ j : ℕ, 0 < j ∧ p ^ j ∣ X ∧ p ^ j ∣ y ∧ p ^ e ≤ p ^ j * X := by
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hdiv
  have ha' : a ∣ p ^ e := hab ▸ Nat.dvd_mul_right a b
  have hb' : b ∣ p ^ e := hab ▸ Nat.dvd_mul_left b a
  have aux {u v : ℕ} (hux : u ∣ X) (huy : u ∣ y) (hv : v ≤ X) (huv : u * v = p ^ e) :
      ∃ j : ℕ, 0 < j ∧ p ^ j ∣ X ∧ p ^ j ∣ y ∧ p ^ e ≤ p ^ j * X := by
    have hu : u ∣ p ^ e := huv ▸ Nat.dvd_mul_right u v
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
    have hj : 0 < j := by
      by_contra h
      rw [show j = 0 by omega, pow_zero, one_mul] at huv
      omega
    exact ⟨j, hj, hux, huy, huv ▸ Nat.mul_le_mul_left _ hv⟩
  rcases Nat.lt_or_ge a b with h | h
  · exact aux ha (Nat.dvd_trans (comparable hp ha' hb' h) hb)
      (Nat.le_trans (Nat.le_of_dvd hy hb) hyX) hab
  · have hba : b ∣ a := by
      rcases h.eq_or_lt with he | hlt
      · exact he ▸ dvd_refl _
      · exact comparable hp hb' ha' hlt
    exact aux (Nat.dvd_trans hba ha) hb (Nat.le_of_dvd (by omega) ha)
      ((Nat.mul_comm b a).trans hab)

/-- The small power common to m+1 and the offset also divides 2h+1. -/
theorem budget_factor (hm : Even m) (hh : h ≤ m) (hne : 2 * h ≠ m)
    (hp : Nat.Prime p) (hd : m + 1 < p ^ e) (hdiv : p ^ e ∣ (m + 1) * offset m h) :
    ∃ j : ℕ, 0 < j ∧ p ^ j ∣ 2 * h + 1 ∧ p ^ e ≤ p ^ j * (m + 1) := by
  have he := Nat.even_iff.mp hm
  have hy : 0 < offset m h := by unfold offset; omega
  have hyX : offset m h ≤ m + 1 := by unfold offset; omega
  obtain ⟨j, hj, hX, hy', hb⟩ := common_power hp hy hyX hd hdiv
  refine ⟨j, hj, ?_, hb⟩
  have h₂ := Nat.dvd_trans hy' (Nat.dvd_mul_left _ 2)
  by_cases hle : 2 * h ≤ m
  · rw [show 2 * h + 1 = m + 1 - 2 * offset m h by unfold offset; omega]
    exact Nat.dvd_sub hX h₂
  · rw [show 2 * h + 1 = m + 1 + 2 * offset m h by unfold offset; omega]
    exact Nat.dvd_add hX h₂

/-- Both bounds at once from the original marked congruence. -/
theorem cost (hb : Marked m t h) (hne : 2 * h ≠ m) (hp : Nat.Prime p)
    (hd : m + 1 < p ^ e) (ht : Test m h (p ^ e)) :
    p ^ e ≤ min (H t * (m + 1)) ((m + 1) ^ 2 / 3) := by
  obtain ⟨hh, hcost⟩ := marking_bounds hb
  obtain ⟨hm, ho, hquad, _⟩ := marked hh hne hp hd ht
  obtain ⟨j, hj, hsmall, hle⟩ := budget_factor hm hh hne hp hd ((test_even hm).mp ht)
  have h₀ := Nat.le_of_dvd (Nat.succ_pos _) hsmall
  have hH : p ^ j ≤ H t := le_H ⟨p, j, hp, ho, hj, rfl⟩ (by omega)
  exact le_min (hle.trans (Nat.mul_le_mul_right _ hH)) (by omega)

/-- A family for each allowed odd prime power, with explicit suffix length,
marking parameter and missing-order candidate. -/
theorem construction (hp : Nat.Prime p) (ho : Odd p) (hj : 0 < j)
    (hq : p ^ j ≤ 2 * t + 3) (hs : j < s) :
    let m := p ^ s - 1
    let h := (p ^ j - 1) / 2
    let d := p ^ (s + j)
    Marked m t h ∧ 2 * h < m ∧ m + 1 < d ∧ Test m h d ∧ d = p ^ j * (m + 1) := by
  dsimp only
  have hX := (Nat.odd_iff.mp (ho.pow (n := s)))
  have hq' := (Nat.odd_iff.mp (ho.pow (n := j)))
  have hk : 1 < p ^ j := by
    simpa using Nat.pow_lt_pow_right hp.one_lt hj
  have hlt := Nat.pow_lt_pow_right hp.one_lt hs
  have hd := Nat.pow_lt_pow_right hp.one_lt (show s < s + j by omega)
  have he : p ^ s - 1 + 1 = p ^ s := by omega
  have hm : Even (p ^ s - 1) := Nat.even_iff.mpr (by omega)
  refine ⟨realize (by omega) (by omega) (by omega), by omega, by omega, ?_, ?_⟩
  · rw [test_even hm, he, Nat.pow_add]
    apply Nat.mul_dvd_mul_left
    have hdvd := Nat.dvd_sub (Nat.pow_dvd_pow p hs.le) (dvd_refl (p ^ j))
    rw [show p ^ s - p ^ j = 2 * offset (p ^ s - 1) ((p ^ j - 1) / 2) by
      unfold offset; omega] at hdvd
    exact (Nat.coprime_two_right.mpr ho.pow).dvd_of_dvd_mul_left hdvd
  · rw [he, Nat.pow_add, Nat.mul_comm]

/-- Infinitely many suffix lengths attain the linear bound for every t.
The displayed arm length gives n = 2d-1 and a ≥ m+1. -/
theorem sharp (t N : ℕ) :
    ∃ m h a p e : ℕ, N < m ∧ Marked m t h ∧ 2 * h < m ∧ m + 1 ≤ a ∧
      Nat.Prime p ∧ Odd p ∧ 0 < e ∧ a + m + 2 = 2 * p ^ e ∧
      Test m h (p ^ e) ∧ p ^ e = H t * (m + 1) := by
  obtain ⟨⟨p, j, hp, ho, hj, hH⟩, hq⟩ := H_spec t
  rw [hH] at hq ⊢
  let s := N + j + 2
  have hs : j < s := by unfold s; omega
  have hn : N < p ^ s - 1 := by
    have := Nat.lt_pow_self (n := s) hp.one_lt
    unfold s at *
    omega
  obtain ⟨hb, hne, hd, htest, heq⟩ := construction hp ho hj hq hs
  refine ⟨p ^ s - 1, (p ^ j - 1) / 2, 2 * p ^ (s + j) - (p ^ s - 1) - 2, p, s + j,
    hn, hb, hne, by omega, hp, ho, by omega, by omega, htest, heq⟩

/-- An odd multiple of H within the budget can only be H itself.
The powers of three alone yield the strict factor-three comparison. -/
theorem H_gap (t : ℕ) : 2 * t + 3 < 3 * H t := by
  have hex : ∃ i : ℕ, 2 * t + 3 < 3 ^ i :=
    ⟨2 * t + 3, Nat.lt_pow_self (by decide)⟩
  have h := Nat.find_spec hex
  have hmin := @Nat.find_min _ _ hex
  cases hi : Nat.find hex with
  | zero => rw [hi, pow_zero] at h; omega
  | succ i =>
    have hle : 3 ^ i ≤ 2 * t + 3 := Nat.le_of_not_gt (hmin (m := i) (by omega))
    rw [hi, Nat.pow_succ'] at h
    have hpos : 0 < i := by
      by_contra hi'
      rw [show i = 0 by omega, pow_zero] at h
      omega
    have h₀ : 3 ^ i ≤ H t := le_H ⟨3, i, Nat.prime_three, by decide, hpos, rfl⟩ hle
    omega

/-- Classification of equality in the linear bound. Beyond fixing the
prime powers, equality uniquely fixes the marking parameter h. -/
theorem equality_iff (hp : Nat.Prime p) :
    (Marked m t h ∧ 2 * h ≠ m ∧ m + 1 < p ^ e ∧ Test m h (p ^ e) ∧
      p ^ e = H t * (m + 1)) ↔
    Odd p ∧ ∃ j s : ℕ, 0 < j ∧ j < s ∧ H t = p ^ j ∧
      m + 1 = p ^ s ∧ 2 * h + 1 = H t ∧ e = s + j := by
  constructor
  · rintro ⟨hb, hne, hd, htest, he⟩
    obtain ⟨hh, hc⟩ := marking_bounds hb
    obtain ⟨hm, ho, hquad, _⟩ := marked hh hne hp hd htest
    obtain ⟨j, hj, hsmall, hle⟩ := budget_factor hm hh hne hp hd ((test_even hm).mp htest)
    have hq := Nat.le_of_dvd (Nat.succ_pos _) hsmall
    have hqH : p ^ j ≤ H t := le_H ⟨p, j, hp, ho, hj, rfl⟩ (by omega)
    rw [he] at hle
    have hH := Nat.le_antisymm (Nat.le_of_mul_le_mul_right hle (Nat.succ_pos _)) hqH
    have hX : m + 1 ∣ p ^ e := by rw [he]; exact Nat.dvd_mul_left _ _
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).mp hX
    have h₃ : 3 * H t ≤ m + 1 := by
      rw [he, ← Nat.mul_assoc, pow_two] at hquad
      exact Nat.le_of_mul_le_mul_right hquad (Nat.succ_pos _)
    have hpos : 0 < p ^ j := Nat.pow_pos hp.pos
    have hjs := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (show p ^ j < p ^ s by omega)
    refine ⟨ho, j, s, hj, hjs, hH, hs, ?_, ?_⟩
    · by_contra hneq
      have hodd : Odd (2 * h + 1) := Nat.odd_iff.mpr (by omega)
      have hupper := odd_divisor hodd hsmall (by omega)
      have := H_gap t
      omega
    · apply Nat.pow_right_injective hp.two_le
      change p ^ e = p ^ (s + j)
      rw [he, hs, hH, pow_add, Nat.mul_comm]
  · rintro ⟨ho, j, s, hj, hjs, hH, hs, hh, rfl⟩
    have hq := (H_spec t).2
    rw [hH] at hq
    obtain ⟨hb, hne, hd, htest, heq⟩ := construction hp ho hj hq hjs
    rw [show p ^ s - 1 = m by omega, show (p ^ j - 1) / 2 = h by omega] at hb hne htest
    rw [show p ^ s - 1 = m by omega] at hd heq
    exact ⟨hb, hne.ne, hd, htest, by rw [hH, heq]⟩

end PathPeriods.MarkedBudget
