module

public import PathPeriods.SingleEndpoint
public import PathPeriods.SingleModulus

@[expose] public section

/-!
The equality case in the q-Lucas residue after pulling out a binomial
coefficient. The unrestricted residue problem also allows ℓ = r = 0.
-/

namespace PathPeriods.SingleResidue

open Polynomial SingleGaussian SingleModulus

variable {d r ℓ u W : ℕ} {z : ℂ}

/-- In the non-carry range, no smaller-index Gaussian value can have
modulus strictly between zero and one at a root with the chord order. -/
theorem one_le_norm (hr : r ≤ ℓ) (hl : ℓ < d) (hz : IsPrimitiveRoot z d)
    (hc : Chords z d) : 1 ≤ ‖(G (ℓ-r) r).eval z‖ := by
  by_cases hr0 : r = 0
  · rw [hr0,G_zero_right,eval_one,norm_one]
  by_cases he : ℓ = r
  · rw [he,Nat.sub_self,G_zero_left,eval_one,norm_one]
  by_cases ht : ℓ = d-1
  · rw [SingleModulus.reflect hz (by omega),
      show d-1-r-(ℓ-r) = 0 by omega,G_zero_left,eval_one,norm_one]
  exact (interior hz hc (by omega) (by omega) (by omega)).le

/-- Equality forces the q-Lucas multiplier to be one. -/
theorem choose_of_equal (hr : r ≤ ℓ) (hl : ℓ < d) (hu : u ≤ W)
    (hz : IsPrimitiveRoot z d) (hc : Chords z d)
    (he : (W.choose u : ℂ) * (G (ℓ-r) r).eval z = z^(ℓ-r)) :
    W.choose u = 1 := by
  have h := congrArg (fun w : ℂ => ‖w‖) he
  rw [norm_mul,Complex.norm_natCast,norm_pow,hz.norm'_eq_one (by omega),one_pow] at h
  have hle : (W.choose u : ℝ) ≤ 1 := by
    calc
      _ = (W.choose u : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_norm hr hl hz hc) (Nat.cast_nonneg _)
      _ = 1 := h
  rw [← Nat.cast_one (R := ℝ),Nat.cast_le] at hle
  exact Nat.le_antisymm hle (Nat.choose_pos hu)

/-- The sufficient conditions hold at every primitive root. -/
theorem residue_of_endpoint (hd : 2 ≤ d) (hr : r ≤ ℓ) (hl : ℓ < d) (hz : IsPrimitiveRoot z d)
    (hu : u = 0 ∨ u = W) (h : ℓ = r ∨ (0 < r ∧ ℓ = d-1 ∧ Single.Congruence r d)) :
    (W.choose u : ℂ) * (G (ℓ-r) r).eval z = z^(ℓ-r) := by
  have hbin : W.choose u = 1 := Nat.choose_eq_one_iff.mpr (hu.imp_right Eq.symm)
  rw [hbin,Nat.cast_one,one_mul]
  rcases h with he|⟨hr0,ht,hc⟩
  · rw [he,Nat.sub_self,G_zero_left,eval_one,pow_zero]
  · rw [ht]
    exact (SingleEndpoint.endpoint_iff hd hr0 (by omega) hz).mpr hc

/-- Exact equality test including the formally possible case ℓ = r = 0. -/
theorem residue_iff (hd : 2 ≤ d) (hr : r ≤ ℓ) (hl : ℓ < d) (hu : u ≤ W)
    (hz : IsPrimitiveRoot z d) (hc : Chords z d) :
    (W.choose u : ℂ) * (G (ℓ-r) r).eval z = z^(ℓ-r) ↔
      (u = 0 ∨ u = W) ∧ (ℓ = r ∨ (0 < r ∧ ℓ = d-1 ∧ Single.Congruence r d)) := by
  constructor
  · intro h
    have hbin := choose_of_equal hr hl hu hz hc h
    refine ⟨(Nat.choose_eq_one_iff.mp hbin).imp_right Eq.symm,?_⟩
    rw [hbin,Nat.cast_one,one_mul] at h
    by_cases he : ℓ = r
    · exact .inl he
    have hr0 : 0 < r := by
      by_contra h0
      rw [show r = 0 by omega,G_zero_right,eval_one] at h
      exact hz.pow_ne_one_of_pos_of_lt (by omega) (by omega) h.symm
    have ht : ℓ = d-1 := by
      by_contra hn
      have hi := interior (a := ℓ-r) (r := r) hz hc (by omega) hr0 (by omega)
      rw [h,norm_pow,hz.norm'_eq_one (by omega),one_pow] at hi
      exact (lt_irrefl _) hi
    rw [ht] at h
    exact .inr ⟨hr0,ht,(SingleEndpoint.endpoint_iff hd hr0 (by omega) hz).mp h⟩
  · exact fun h => residue_of_endpoint hd hr hl hz h.1 h.2

end PathPeriods.SingleResidue
