module

public import PathPeriods.IdealCount
public import PathPeriods.WordCut

@[expose] public section

namespace PathPeriods.WordTest

open Polynomial Quasi Poles
variable {P B A C : ℂ[X]} {S : PowerSeries ℂ} {n d t : ℕ} {z : ℂ}

theorem no_pole (hs : IdealCount.Reg z S)
    (he : S * (B : PowerSeries ℂ) = (P : PowerSeries ℂ)) (hp : P ≠ 0) :
    rootMultiplicity z B ≤ rootMultiplicity z P := by
  obtain ⟨p,q,hq,h⟩ := hs
  have hmul : B*p=P*q := by
    apply Polynomial.coe_injective ℂ
    rw [Polynomial.coe_mul,Polynomial.coe_mul,← h,← he]
    ring
  have hq' : q ≠ 0 := by
    intro h0
    rw [h0,eval_zero] at hq
    contradiction
  have hn := mul_ne_zero hp hq'
  have hn' : B*p≠0 := hmul.symm ▸ hn
  have hv:=congrArg (rootMultiplicity z) hmul
  rw [rootMultiplicity_mul hn',rootMultiplicity_mul hn,
    rootMultiplicity_eq_zero (show ¬ IsRoot q z from hq)] at hv
  omega

theorem same_pole (h:P*C=A*B) (hp:P≠0) (hc:C≠0) (z:ℂ) :
    rootMultiplicity z B - rootMultiplicity z P =
    rootMultiplicity z C - rootMultiplicity z A := by
  have hn := mul_ne_zero hp hc
  have hn' : A*B≠0 := h ▸ hn
  have hv := congrArg (rootMultiplicity z) h
  rw [rootMultiplicity_mul hn,rootMultiplicity_mul hn'] at hv
  omega

private theorem as_den (hn:0<n) : Poles.den ℂ (n-1) 0 n 0=Q ℂ n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [SingleGaussian.Q_step n]
    simp [Poles.den,tail,Q]

theorem period_iff (hn : 0 < n) (ht : 0 < t) (hp : P ≠ 0)
    (he : S * (Q ℂ n : PowerSeries ℂ) = (P : PowerSeries ℂ))
    (hg : P.natDegree < (Q ℂ n).natDegree) :
    HasPeriod (seq S) t ↔ ∀ (d : ℕ) (ζ : ℂ), 0 < d → d ≤ n → IsPrimitiveRoot ζ d →
        rootMultiplicity ζ P < rootMultiplicity ζ (Q ℂ n) → d ∣ t := by
  have hc := exists_clearing_iff (a := n-1) (m := 0) (n := n) (c := 0)
    (by omega) (by omega) hn ht hp
  rw [as_den hn] at hc
  exact (hasPeriod_iff_clears he ht hp (Q_ne_zero _) hg).trans hc

variable {ι : Type*} (u : Finset ι) (w : ι → ℤ) (e : ι → ℕ)

open IntegerTest

theorem pole_test (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (hp : numerator u w e ≠ 0) (k : ℕ) :
    rootMultiplicity z (numerator u w e) < k ↔
      ∃ i < min k u.card, 0 < energy u w e d i := by
  have hc : rootMultiplicity z (numerator u w e) < u.card :=
    Cutoff.bound u (fun i => (w i : ℂ)) e (hz.ne_zero hd.ne') hp
  have hf := (first u w e hd hz hp _).mp rfl
  refine ⟨fun h => ⟨_,lt_min h hc,hf.2⟩,?_⟩
  rintro ⟨i,hi,hpos⟩
  have ht := (lt_min_iff.mp hi).1
  by_contra hn
  exact hf.1 i (by omega) hpos

end PathPeriods.WordTest
