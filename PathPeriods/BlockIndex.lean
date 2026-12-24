module

public import PathPeriods.ThreeForced
public import PathPeriods.BlockSum

@[expose] public section

namespace PathPeriods.BlockIndex

open ThreeIndex BlockSum

noncomputable section

variable {m c d L : ℕ}

theorem residue (_hd : 0 < d) (hL : L < d) (hm : d ∣ m) :
    (m+L)%d = L := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hm, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hL]

theorem pick (hd : 0 < d) (hL : L < d) (hm : d ∣ m) (hc : c < m) (f : ℕ → ℂ) :
    (∑ i ∈ Finset.range (c+1), if d ∣ m+L-c+i then f ((c-i)/d) else 0) =
      if L ≤ c then ∑ t ∈ Finset.range ((c-L)/d+1), f t else 0 := by
  have he := residue hd hL hm
  by_cases h : L ≤ c
  · rw [ite_eq_left h, residue_sum hd (show c < m+L by omega) (by omega)
      (fun i => f ((c-i)/d)), he]
    apply Finset.sum_congr rfl
    intro t ht
    have htd := (Nat.le_div_iff_mul_le hd).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
    rw [Nat.sub_sub_self (show L + t*d ≤ c by omega), Nat.add_comm L,
      Nat.mul_comm t d, Nat.mul_add_div hd, Nat.div_eq_of_lt hL, Nat.add_zero]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
    intro hv
    have hi' := Finset.mem_range.mp hi
    have hx : m+L = (c-i)+(m+L-c+i) := by omega
    have hr : (m+L)%d = (c-i)%d := by
      conv_lhs => rw [hx, Nat.add_mod, Nat.mod_eq_zero_of_dvd hv, Nat.add_zero, Nat.mod_mod]
    have := Nat.mod_le (c-i) d
    omega

theorem sum0 (hd : 0 < d) (hm : d ∣ m) (hc : c < m) (f : ℕ → ℂ) :
    (∑ i ∈ Finset.range (c+1), if d ∣ c-i then f ((c-i)/d) else 0) =
      ∑ t ∈ Finset.range (c/d+1), f t := by
  have hp := pick hd hd hm hc f
  simp only [Nat.add_zero, Nat.zero_le, Nat.sub_zero, ite_true] at hp
  refine Eq.trans ?_ hp
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hs : d ∣ (c-i)+(m-c+i) := by rwa [show c-i+(m-c+i) = m by omega]
  have hh : d ∣ c-i ↔ d ∣ m-c+i :=
    ⟨fun h => (Nat.dvd_add_right h).mp hs, fun h => (Nat.dvd_add_left h).mp hs⟩
  simp only [hh]

theorem cut (hd : 0 < d) (hl : L < d) (hc : L ≤ c) :
    (c-L)/d = if L ≤ c%d then c/d else c/d-1 := by
  have ht := Nat.div_add_mod' c d
  have hs := Nat.mod_lt c hd
  split
  · apply Nat.le_antisymm (Nat.div_le_div_right (Nat.sub_le _ _))
    rw [Nat.le_div_iff_mul_le hd]
    omega
  · apply Nat.le_antisymm
    · have hh : (c-L)/d < c/d := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
      omega
    · rw [Nat.le_div_iff_mul_le hd, Nat.sub_mul, Nat.one_mul]
      omega

def term (m c d L : ℕ) (w : ℂ) (i : ℕ) : ℂ :=
  (if d ∣ c-i then B (m/d) ((c-i)/d) else 0) -
    w * (if d ∣ m+L-c+i then B (m/d) ((c-i)/d) else 0)

theorem sum_term (hd : 0 < d) (hl : L < d) (hm : d ∣ m) (hc : c < m) (w : ℂ) :
    ∑ i ∈ Finset.range (c+1), term m c d L w i = val (m/d) (c/d) (c%d) L w := by
  have hu : c/d < m/d := (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [Nat.div_mul_cancel hm])
  unfold term
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum0 hd hm hc (B (m/d)),
    pick hd hl hm hc (B (m/d)), partial_sum hu, val]
  by_cases h : L ≤ c
  · have hv := lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le c L)) hu
    rw [ite_eq_left h, partial_sum hv, cut hd hl h]
    by_cases he : L ≤ c%d
    · simp [he]
    have hq : c/d ≠ 0 := by
      intro heq
      have ht := Nat.div_add_mod' c d
      rw [heq, Nat.zero_mul] at ht
      omega
    simp [he,hq]
  · have h0 := Nat.div_eq_of_lt (show c < d by omega)
    have he : ¬ L ≤ c%d := by have := Nat.mod_le c d; omega
    simp [h0,he,h]

end
end PathPeriods.BlockIndex
