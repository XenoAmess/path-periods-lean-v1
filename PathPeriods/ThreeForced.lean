module

public import PathPeriods.ThreeIndex
public import PathPeriods.ThreeLucas
public import PathPeriods.ThreePhase
public import PathPeriods.ThreeResidue

@[expose] public section

namespace PathPeriods.ThreeForced

open Polynomial hiding factor
open SingleGaussian Poles ThreeNumerator ThreeIndex ThreePhase ThreeResidue

noncomputable section

variable {a b c d n k : ℕ} {z : ℂ}

theorem eval_A (b c i : ℕ) (z : ℂ) :
    (A b c i).eval z = phase z i * (G (c-i) (b+i)).eval z := by
  simp [A,phase]

/-- After restricting to j = n%d + k*d, the complex factor is independent of k. -/
theorem common (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (hl : n%d ≤ c) (hr : n%d ≤ (b+c)%d) (hk : k ≤ (c-n%d)/d) :
    (A b c (c-(n%d+k*d))).eval z =
      (phase z (c-n%d) * (G (n%d) ((b+c)%d-n%d)).eval z) *
      ((-1:ℂ)^k * (((b+c)/d).choose k : ℂ)) := by
  have hm := Nat.mod_lt (b+c) hd
  have hq : k ≤ (b+c)/d := hk.trans (Nat.div_le_div_right (by omega))
  have hi := in_box hd hl hk
  obtain ⟨h1,h2⟩ := split_gaussian hd hl hr hk
  rw [eval_A, h1, h2, ThreeLucas.lucas hd hz k ((b+c)/d-k) _ _ (by omega),
    Nat.add_sub_of_le hq, shift hd hz (c-(n%d+k*d)) k,
    show c-(n%d+k*d)+k*d = c-n%d by omega]
  ac_rfl

theorem survives (hd : 0 < d) (hz : IsPrimitiveRoot z d) (hc : c < n)
    (hl : n%d ≤ c) (hr : n%d ≤ (b+c)%d) :
    (∑ i ∈ Finset.range (c+1), if d ∣ n-c+i then
      (A b c i).eval z / (↑((n-c+i)/d) : ℂ) else 0) ≠ 0 := by
  rw [residue_sum hd hc hl (fun i => (A b c i).eval z / (↑((n-c+i)/d) : ℂ))]
  have hr' : n%d + ((b+c)%d-n%d) < d := by
    have := Nat.mod_lt (b+c) hd
    omega
  have hph : phase z (c-n%d) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (hz.ne_zero hd.ne'))
  have hG := ThreeLucas.small_ne hd hz hr'
  have hv : (c-n%d)/d ≤ (b+c)/d := Nat.div_le_div_right (by omega)
  have hp := mul_ne_zero (mul_ne_zero hph hG) (ThreePhase.nonzero hv (bounds hd hc hl))
  rw [Finset.mul_sum] at hp
  refine Ne.symm (Ne.trans_eq hp.symm ?_)
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [weight hd hc hl h, Nat.mul_div_cancel _ hd, common hd hz hl hr h, ← mul_div_assoc]

/-- Conversely, a nonvanishing term forces the remainder to fit the tail
and the two residual rectangle dimensions to add without a carry. -/
theorem necessary (hd : 0 < d) (hz : IsPrimitiveRoot z d) (hc : c < n)
    (hs : (∑ i ∈ Finset.range (c+1), if d ∣ n-c+i then
      (A b c i).eval z / (↑((n-c+i)/d) : ℂ) else 0) ≠ 0) :
    n%d ≤ min ((b+c)%d) c := by
  obtain ⟨i,hi,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hi' := Finset.mem_range.mp hi
  split at he
  next ht =>
    have heq : n%d = (c-i)%d := by
      calc
        _ = ((c-i)+(n-c+i))%d := by congr 1; omega
        _ = (c-i)%d := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ht, Nat.add_zero, Nat.mod_mod]
    have hsmall : (c-i)%d + (b+i)%d < d := by
      by_contra! hv
      rw [eval_A, Lucas.carry hd hz hv, mul_zero, zero_div] at he
      exact he rfl
    rw [heq]
    refine le_min ?_ ((Nat.mod_le _ _).trans (Nat.sub_le c i))
    have hmod : (b+c)%d = (c-i)%d + (b+i)%d := by
      conv_lhs => rw [show b+c = (c-i)+(b+i) by omega, Nat.add_mod, Nat.mod_eq_of_lt hsmall]
    omega
  next => exact (he rfl).elim

/-- Exact equality case in the universal three-run upper bound. -/
theorem forced (a b c : ℕ) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c) =
      a/d + (b+c)/d + 1 ↔ (a+(b+c)+1)%d ≤ min ((b+c)%d) c := by
  rw [ThreeResidue.pole_iff a b c hd hz]
  have hc : c < a+(b+c)+1 := by omega
  rw [show a+b+1 = a+(b+c)+1-c by omega]
  exact ⟨necessary hd hz hc, fun h => survives hd hz hc (le_min_iff.mp h).2 (le_min_iff.mp h).1⟩

theorem above (hb : 1 ≤ b) (hd : max a (b+c) < d) (hz : IsPrimitiveRoot z d)
    (hs : ∃ k, Intervals.hasSize a b c k ∧ d ∣ k) :
    rootMultiplicity z (den ℂ a (b+c) (a+(b+c)+1) c) - rootMultiplicity z (H a b c) = 1 := by
  obtain ⟨k,hk,hdiv⟩ := hs
  rw [Intervals.sizes hb] at hk
  have hk' := Nat.le_of_dvd (show 0 < k by omega) hdiv
  have hr : (a+(b+c)+1)%d ≤ c := by
    have h : a+(b+c)+1 = (a+(b+c)+1-k) + k := by omega
    calc
      _ = ((a+(b+c)+1-k)+k)%d := congrArg (fun x => x%d) h
      _ = (a+(b+c)+1-k)%d := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.add_zero, Nat.mod_mod]
      _ ≤ _ := (Nat.mod_le _ _).trans (by omega)
  have hm : b+c < d := by omega
  have he := (forced a b c (by omega) hz).mpr
    (by rw [Nat.mod_eq_of_lt hm]; omega)
  rwa [Nat.div_eq_of_lt hm, Nat.div_eq_of_lt (show a < d by omega)] at he

end
end PathPeriods.ThreeForced
