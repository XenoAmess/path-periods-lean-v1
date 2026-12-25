module

public import PathPeriods.Single

@[expose] public section

namespace PathPeriods.LongReversal
open Single

variable {a m d p j : ℕ}

theorem exact_multiple (h : d ∣ m) (hl : 0 < m) (hu : m < 2*d) : m = d := by
  obtain ⟨k,hk⟩ := h
  have hd : 0 < d := by omega
  have hk' : k < 2 := (Nat.mul_lt_mul_left hd).mp (by rw [← hk,Nat.mul_comm]; exact hu)
  have hk1 : k = 1 := by
    by_contra hne
    rw [show k = 0 by omega,mul_zero] at hk
    omega
  simpa [hk1] using hk

theorem cutoff (hm : 3 ≤ m) (ha : 2*m+2 ≤ a) (hp : p.Prime)
    (h : Candidate a m (p^j)) : a = 5*m+4 := by
  have hs := h.2.1
  have hd : m+1 < p^j := by omega
  have hr := ((candidate_large hm hd).mp h).2
  have he := even_of_large_prime hm hp hd hr
  have h3 := prime_base hm hp hd hr
  have hv := (hr.dvd_iff (Nat.dvd_mul_left (p^j) 2)).mpr (Nat.dvd_mul_left _ _)
  rcases prime_alternatives hm hp hv with hv|hv
  · have := exact_multiple hv (by omega) (by omega)
    omega
  · have hh := exact_multiple hv (by omega) (by omega)
    have ho : Odd (p^j) := (show Odd p by rw [h3]; decide).pow
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff] at he
    omega

theorem all_lengths (hm : 3 ≤ m) (ha : 2*m+2 ≤ a) :
    T a m < D a m ↔ a = 5*m+4 ∧ ∃ k : ℕ, 2 ≤ k ∧ m = 3^k-1 := by
  constructor
  · intro h
    have hn := mt (equal_iff (a:=a) hm).mpr h.ne'
    obtain ⟨p,j,hp,_,hc⟩ := not_not.mp hn
    obtain rfl := cutoff hm ha hp hc
    obtain ⟨_,k,hk,he,_⟩ := (sharp_iff hm hp).mp hc
    exact ⟨rfl,k,hk,he⟩
  · rintro ⟨rfl,k,hk,rfl⟩
    rw [sharp_lcm k hk]
    have := T_pos (5*(3^k-1)+4) (3^k-1)
    omega

theorem ratio (hm : 3 ≤ m) (ha : 2*m+2 ≤ a) (h : T a m < D a m) :
    D a m = 3*T a m := by
  obtain ⟨rfl,k,hk,rfl⟩ := (all_lengths hm ha).mp h
  exact sharp_lcm k hk

theorem scan (hm : 3 ≤ m) (hu : m ≤ 36) (ha : 2*m+2 ≤ a) :
    T a m < D a m ↔ (m = 8 ∧ a = 44) ∨ (m = 26 ∧ a = 134) := by
  rw [all_lengths hm ha]
  constructor
  · rintro ⟨rfl,k,hk,rfl⟩
    have hl : k < 4 := by
      by_contra! h
      have := Nat.pow_le_pow_right (show 0 < 3 by decide) h
      omega
    rcases show k = 2 ∨ k = 3 by omega with rfl|rfl <;> decide
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨rfl,2,le_rfl,rfl⟩
    · exact ⟨rfl,3,by decide,rfl⟩

end PathPeriods.LongReversal
