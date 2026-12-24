module

public import PathPeriods.ThreeFull

@[expose] public section

namespace PathPeriods.ThreeIndex

open Polynomial hiding factor
open SingleGaussian Poles ThreeNumerator

noncomputable section

variable {n c d k : ℕ}

theorem bounds (hd : 0 < d) (hc : c < n) (hl : n%d ≤ c) :
    (c-n%d)/d < n/d := by
  rw [Nat.div_lt_iff_lt_mul hd]
  have := Nat.div_add_mod' n d
  omega

theorem in_box (hd : 0 < d) (hl : n%d ≤ c) (hk : k ≤ (c-n%d)/d) :
    n%d + k*d ≤ c := by
  rw [Nat.le_div_iff_mul_le hd] at hk
  omega

theorem weight (hd : 0 < d) (hc : c < n) (hl : n%d ≤ c) (hk : k ≤ (c-n%d)/d) :
    n-c+(c-(n%d+k*d)) = (n/d-k)*d := by
  have := in_box hd hl hk
  have := Nat.div_add_mod' n d
  rw [Nat.sub_mul]
  omega

/-- The tail indices with a vanishing denominator are exactly those
with j = n % d + k*d, listed in descending order of i = c-j. -/
theorem residue_sum (hd : 0 < d) (hc : c < n) (hl : n%d ≤ c) (f : ℕ → ℂ) :
    (∑ i ∈ Finset.range (c+1), if d ∣ n-c+i then f i else 0) =
    ∑ k ∈ Finset.range ((c-n%d)/d+1), f (c-(n%d+k*d)) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun k _ => c-(n%d+k*d)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [Finset.mem_filter, Finset.mem_range, weight hd hc hl h]
    exact ⟨by omega, dvd_mul_left _ _⟩
  · intro k hk l hl' h
    have := in_box hd hl (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    have := in_box hd hl (Nat.le_of_lt_succ (Finset.mem_range.mp hl'))
    exact Nat.mul_right_cancel hd (show k*d = l*d by omega)
  · intro i hi
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hi
    have hq : (n-c+i)/d ≤ n/d := Nat.div_le_div_right (by omega)
    have hq' := Nat.mul_le_mul_right d hq
    have h1 := Nat.div_mul_cancel ht
    have h2 := Nat.div_add_mod' n d
    refine ⟨n/d-(n-c+i)/d, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd, Nat.sub_mul]
      omega
    · rw [Nat.sub_mul]
      omega

theorem split_gaussian {b : ℕ} (hd : 0 < d) (hl : n%d ≤ c)
    (hr : n%d ≤ (b+c)%d) (hk : k ≤ (c-n%d)/d) :
    c-(c-(n%d+k*d)) = k*d+n%d ∧
    b+(c-(n%d+k*d)) = ((b+c)/d-k)*d+((b+c)%d-n%d) := by
  have := in_box hd hl hk
  have hq : k ≤ (b+c)/d := hk.trans (Nat.div_le_div_right (by omega))
  have hq' := Nat.mul_le_mul_right d hq
  have := Nat.div_add_mod' (b+c) d
  rw [Nat.sub_mul]
  omega

end
end PathPeriods.ThreeIndex
