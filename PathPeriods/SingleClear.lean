module

public import PathPeriods.SingleRoot
public import PathPeriods.SingleGaussian
public import PathPeriods.Quasi
public import PathPeriods.Single

@[expose] public section

/-!
From the large-order evaluation and the two-chain series to the exact
quasiperiod. The small-order argument only uses reciprocity.
-/

namespace PathPeriods.SingleClear

open Polynomial Poles Quasi SingleGaussian

variable {a m d t : ℕ} {ζ : ℂ} {F : PowerSeries ℂ}

theorem numerator_ne_zero (a : ℕ) (hm : 3 ≤ m) : G (a+1) m - X ^ (a+1) ≠ 0 :=
  SingleRoot.single_ne_zero (reciprocal (a+1) m) (real_eval (a+1) m) (Nat.succ_pos a) hm

theorem proper (a : ℕ) (hm : 3 ≤ m) :
    (G (a+1) m - X ^ (a+1)).natDegree < (Q ℂ (a+m+1)).natDegree := by
  apply Nat.lt_of_le_of_lt (natDegree_sub_le _ _)
  rw [show a+m+1 = a+1+m by omega, degree_Q_add, degree_Q_step a, natDegree_G, natDegree_X_pow]
  have hmul : 0 < (a+1) * m := Nat.mul_pos (Nat.succ_pos a) (show 0 < m by omega)
  omega

theorem pole_iff (a : ℕ) (hm : 3 ≤ m) (hd : 0 < d) (hz : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ (G (a+1) m - X ^ (a+1)) < rootMultiplicity ζ (Q ℂ (a+m+1)) ↔
      2*d ≤ a+m+1 ∨ (d ≤ a+m+1 ∧ eval ζ (G (a+1) m) ≠ ζ ^ (a+1)) := by
  rw [show a+m+1 = a+1+m by omega]
  exact SingleRoot.pole_iff (reciprocal (a+1) m) (real_eval (a+1) m) (Nat.succ_pos a) hm hd hz

theorem small_order (a : ℕ) (hm : 3 ≤ m) (hd : 0 < d) (hz : IsPrimitiveRoot ζ d)
    (hle : 2*d ≤ a+m+1) :
    rootMultiplicity ζ (G (a+1) m - X ^ (a+1)) < rootMultiplicity ζ (Q ℂ (a+m+1)) :=
  (pole_iff a hm hd hz).mpr (.inl hle)

theorem pole_exists_iff (a : ℕ) (hm : 3 ≤ m) (hd : 0 < d) (hle : d ≤ a+m+1)
    (hlarge : a+m+1 < 2*d →
      ((∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧ eval ζ (G (a+1) m) ≠ ζ ^ (a+1)) ↔
        Intervals.hasSize a 1 (m-1) d ∧ ¬ Single.Candidate a m d)) :
    (∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧
      rootMultiplicity ζ (G (a+1) m - X ^ (a+1)) < rootMultiplicity ζ (Q ℂ (a+m+1))) ↔
      Intervals.hasSize a 1 (m-1) d ∧ ¬ Single.Candidate a m d := by
  by_cases hsmall : 2*d ≤ a+m+1
  · constructor
    · intro _
      rw [Intervals.sizes (by decide)]
      unfold Single.Candidate
      omega
    · intro _
      have hz := Complex.isPrimitiveRoot_exp d hd.ne'
      exact ⟨_, hz, small_order a hm hd hz hsmall⟩
  · rw [← hlarge (by omega)]
    constructor
    · rintro ⟨z, hz, hr⟩
      exact ⟨z, hz, (((pole_iff a hm hd hz).mp hr).resolve_left hsmall).2⟩
    · rintro ⟨z, hz, he⟩
      exact ⟨z, hz, (pole_iff a hm hd hz).mpr (.inr ⟨hle, he⟩)⟩

private theorem Q_as_den (a m : ℕ) :
    den ℂ (a+m) 0 (a+m+1) 0 = Q ℂ (a+m+1) := by
  rw [Q_step (a+m)]
  simp [den, tail, Q]

theorem period_iff_poles (a : ℕ) (hm : 3 ≤ m) (ht : 0 < t)
    (hF : F * (Q ℂ (a+m+1) : PowerSeries ℂ) =
      ((G (a+1) m - X ^ (a+1) : ℂ[X]) : PowerSeries ℂ)) :
    HasPeriod (seq F) t ↔
      ∀ (d : ℕ) (ζ : ℂ), 0 < d → d ≤ a+m+1 → IsPrimitiveRoot ζ d →
        rootMultiplicity ζ (G (a+1) m - X ^ (a+1)) <
          rootMultiplicity ζ (Q ℂ (a+m+1)) → d ∣ t := by
  have hc := exists_clearing_iff (a := a+m) (m := 0) (n := a+m+1) (c := 0)
    (by omega) (by omega) (by omega) ht (numerator_ne_zero a hm)
  rw [Q_as_den] at hc
  exact (hasPeriod_iff_clears hF ht (numerator_ne_zero a hm)
    (Q_ne_zero _) (proper a hm)).trans hc

/-- The large-order hypothesis is only needed above half the number of vertices. -/
theorem period_iff (hm : 3 ≤ m)
    (hlarge : ∀ d, a+m+1 < 2*d → d ≤ a+m+1 →
      ((∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧ eval ζ (G (a+1) m) ≠ ζ ^ (a+1)) ↔
        Intervals.hasSize a 1 (m-1) d ∧ ¬ Single.Candidate a m d))
    (hF : F * (Q ℂ (a+m+1) : PowerSeries ℂ) =
      ((G (a+1) m - X ^ (a+1) : ℂ[X]) : PowerSeries ℂ)) :
    HasPeriod (seq F) t ↔ 0 < t ∧ Single.T a m ∣ t := by
  rw [Single.T_dvd_iff hm]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro d hs hn
    have hb := (Intervals.sizes (by decide)).mp hs
    have hd : 0 < d := by omega
    have hle : d ≤ a+m+1 := by omega
    obtain ⟨z, hz, hr⟩ :=
      (pole_exists_iff a hm hd hle (fun h' => hlarge d h' hle)).mpr ⟨hs, hn⟩
    exact (period_iff_poles a hm h.1 hF).mp h d z hd hle hz hr
  · rintro ⟨ht, h⟩
    apply (period_iff_poles a hm ht hF).mpr
    intro d ζ hd hle hz hr
    obtain ⟨hs, hn⟩ :=
      (pole_exists_iff a hm hd hle (fun h' => hlarge d h' hle)).mp ⟨ζ, hz, hr⟩
    exact h d hs hn

end PathPeriods.SingleClear
