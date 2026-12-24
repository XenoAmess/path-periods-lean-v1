module

public import PathPeriods.SingleRoot
public import PathPeriods.SingleResidue
public import PathPeriods.SingleConjugate
public import PathPeriods.Lucas

@[expose] public section

noncomputable section

namespace PathPeriods.MarkedRoot

open Polynomial SingleGaussian

variable {A m h d r ℓ W u k : ℕ} {z : ℂ}

/-- The top Gaussian index is A+m. The marking moves the exponent to hA. -/
def H (A m h : ℕ) : ℂ[X] := G A m - X ^ (h*A)

theorem root_iff_eval :
    IsRoot (H A m h) z ↔ (G A m).eval z = z ^ (h*A) := by
  rw [H,IsRoot.def,eval_sub,sub_eq_zero,eval_pow,eval_X]

theorem off_centre (ha : 1 ≤ A) (hh : 2*h ≠ m) : 2*(h*A) ≠ A*m := by
  rw [← Nat.mul_assoc,Nat.mul_comm A m]
  exact fun e => hh (Nat.mul_right_cancel ha e)

theorem nonzero (ha : 1 ≤ A) (hh : 2*h ≠ m) : H A m h ≠ 0 :=
  SingleRoot.sub_ne_zero
    (SingleRoot.circle_relation (reciprocal A m) (real_eval A m)) (off_centre ha hh)

/-- At noncentral marks this holds on the entire unit circle. -/
theorem circle_simple (ha : 1 ≤ A) (hh : 2*h ≠ m) (hz : ‖z‖ = 1) :
    rootMultiplicity z (H A m h) ≤ 1 :=
  SingleRoot.simple_of_reciprocal (reciprocal A m) (real_eval A m) (off_centre ha hh) hz

theorem simple (ha : 1 ≤ A) (hh : 2*h ≠ m) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (H A m h) ≤ 1 :=
  circle_simple ha hh (hz.norm'_eq_one hd.ne')

theorem simple_iff (ha : 1 ≤ A) (hh : 2*h ≠ m) (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (H A m h) = 1 ↔ IsRoot (H A m h) z := by
  rw [← rootMultiplicity_pos (nonzero ha hh)]
  have hu := simple ha hh hd hz
  omega

/-- The signed phase condition at the final residue. This includes r=0. -/
def Phase (r d k : ℕ) := r*(r+1) + 2*k ≡ r*d [MOD 2*d]

theorem phase_iff (hd : 2 ≤ d) (hr : r < d) (hz : IsPrimitiveRoot z d) (k : ℕ) :
    (G (d-1-r) r).eval z = z ^ k ↔ Phase r d k := by
  have he := SingleEndpoint.endpoint_eval hr hz
  have hp := SingleEndpoint.signed_pow_iff hd hz r (SingleEndpoint.tri r + k) 0
  rw [pow_zero,mul_one,Nat.mul_add,SingleEndpoint.tri_twice,Nat.mul_comm (r+1) r,
    Nat.zero_mul,Nat.add_zero (r*d)] at hp
  rw [Phase,← hp,pow_add,← he]
  exact ⟨fun h => by rw [h],fun h => (mul_left_cancel₀
    (pow_ne_zero _ (hz.ne_zero (by omega))) h).symm⟩

/-- The two residue endpoints can overlap. -/
def Ends (ℓ r d k : ℕ) : Prop :=
  ((ℓ = r ∨ r = 0) ∧ d ∣ k) ∨ (ℓ = d-1 ∧ Phase r d k)

theorem ends_iff (hd : 2 ≤ d) (hr : r ≤ ℓ) (hl : ℓ < d)
    (hz : IsPrimitiveRoot z d) (hc : SingleModulus.Chords z d) (k : ℕ) :
    (G (ℓ-r) r).eval z = z ^ k ↔ Ends ℓ r d k := by
  have hu (e : ℓ = r ∨ r = 0) : (G (ℓ-r) r).eval z = 1 := by
    rcases e with e|e
    · rw [e,Nat.sub_self,G_zero_left,eval_one]
    · rw [e,G_zero_right,eval_one]
  constructor
  · intro h
    by_cases e : ℓ = r ∨ r = 0
    · exact .inl ⟨e,(hz.pow_eq_one_iff_dvd k).mp (h.symm.trans (hu e))⟩
    have ht : ℓ = d-1 := by
      by_contra hn
      have hi := SingleModulus.interior (a := ℓ-r) (r := r) hz hc
        (by omega) (by omega) (by omega)
      rw [h,norm_pow,hz.norm'_eq_one (by omega),one_pow] at hi
      exact (lt_irrefl _) hi
    rw [ht] at h
    exact .inr ⟨ht,(phase_iff hd (by omega) hz k).mp h⟩
  · rintro (⟨e,h⟩|⟨e,h⟩)
    · rw [hu e,(hz.pow_eq_one_iff_dvd k).mpr h]
    · rw [e]
      exact (phase_iff hd (by omega) hz k).mpr h

/-- The classical Lucas factor must be one, independently of the mark. -/
theorem residue_iff (hd : 2 ≤ d) (hr : r ≤ ℓ) (hl : ℓ < d) (hu : u ≤ W)
    (hz : IsPrimitiveRoot z d) (hc : SingleModulus.Chords z d) (k : ℕ) :
    (W.choose u : ℂ) * (G (ℓ-r) r).eval z = z ^ k ↔
      (u = 0 ∨ u = W) ∧ Ends ℓ r d k := by
  constructor
  · intro h
    have hn := congrArg (fun w : ℂ => ‖w‖) h
    rw [norm_mul,Complex.norm_natCast,norm_pow,hz.norm'_eq_one (by omega),one_pow] at hn
    have ht : (W.choose u : ℝ) ≤ 1 := by
      calc
        _ = (W.choose u : ℝ) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (SingleResidue.one_le_norm hr hl hz hc)
          (Nat.cast_nonneg _)
        _ = 1 := hn
    rw [← Nat.cast_one (R := ℝ),Nat.cast_le] at ht
    have hb : W.choose u = 1 := Nat.le_antisymm ht (Nat.choose_pos hu)
    rw [hb,Nat.cast_one,one_mul] at h
    exact ⟨(Nat.choose_eq_one_iff.mp hb).imp_right Eq.symm,
      (ends_iff hd hr hl hz hc k).mp h⟩
  · rintro ⟨he,h⟩
    have hb : W.choose u = 1 := Nat.choose_eq_one_iff.mpr (he.imp_right Eq.symm)
    rw [hb,Nat.cast_one,one_mul]
    exact (ends_iff hd hr hl hz hc k).mpr h

/-- Arithmetic criterion valid for all orders d ≥ 2, including central marks. -/
def Test (A m h d : ℕ) : Prop :=
  m%d ≤ (A+m)%d ∧ (m/d = 0 ∨ m/d = (A+m)/d) ∧ Ends ((A+m)%d) (m%d) d (h*A)

theorem root_iff (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d) :
    IsRoot (H A m h) z ↔ Test A m h d := by
  obtain ⟨w,hw,hc⟩ := SingleChord.exists_root hd
  have hd' : 0 < d := by omega
  rw [root_iff_eval,SingleConjugate.eval_pow_iff A m (h*A) hd' hz hw,
    Lucas.eval_G hd hw,Test]
  by_cases hle : m%d ≤ (A+m)%d
  · rw [ite_eq_left hle,and_iff_right hle]
    exact residue_iff hd hle (Nat.mod_lt _ hd') (Nat.div_le_div_right (by omega)) hw hc _
  · rw [ite_eq_right hle,iff_false_intro hle,false_and,iff_false]
    exact (pow_ne_zero _ (hw.ne_zero hd'.ne')).symm

/-- Possible zeros in the range (A+m)/2 < d ≤ A+m. The last alternative
is the geometric omission, whether or not other alternatives hold. -/
def Endpoint (A m h d : ℕ) : Prop :=
  (A < m ∧ d = m ∧ d ∣ h*A) ∨
  (A+m = 2*d-1 ∧ Phase (m%d) d (h*A)) ∨
  (m < A ∧ d = A)

theorem test_large (ha : 1 ≤ A) (hm : 1 ≤ m) (hl : d ≤ A+m) (hu : A+m < 2*d) :
    Test A m h d ↔ Endpoint A m h d := by
  have hn : (A+m)/d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hq : m/d ≤ (A+m)/d := Nat.div_le_div_right (by omega)
  have hb : m/d = 0 ∨ m/d = (A+m)/d := by
    rw [hn] at hq ⊢
    exact (show ∀ x : ℕ, x ≤ 1 → x = 0 ∨ x = 1 by omega) _ hq
  have he : (A+m)%d = A+m-d := by
    rw [Nat.mod_eq_sub_mod hl,Nat.mod_eq_of_lt (by omega)]
  have hr : m%d = m ∧ m < d ∨ m%d = m-d ∧ d ≤ m := by
    by_cases ht : m < d
    · exact .inl ⟨Nat.mod_eq_of_lt ht,ht⟩
    · refine .inr ⟨?_,by omega⟩
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have ht : A+m-d = m%d ↔ d = A := by omega
  have hs : m%d = 0 ↔ d = m := by omega
  have hi : A+m-d = d-1 ↔ A+m = 2*d-1 := by omega
  rw [Test,Ends,Endpoint,and_iff_right hb,he,ht,hs,hi]
  constructor
  · rintro ⟨_,⟨e|e,hdiv⟩|hp⟩
    · exact .inr (.inr ⟨by omega,e⟩)
    · exact .inl ⟨by omega,e,hdiv⟩
    · exact .inr (.inl hp)
  · rintro (⟨_,e,hdiv⟩|⟨heq,hp⟩|⟨_,e⟩)
    · exact ⟨by omega,.inl ⟨.inr e,hdiv⟩⟩
    · exact ⟨by omega,.inr ⟨heq,hp⟩⟩
    · exact ⟨by omega,.inl ⟨.inl e,e.symm ▸ Nat.dvd_mul_left A h⟩⟩

theorem large_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hl : d ≤ A+m) (hu : A+m < 2*d)
    (hz : IsPrimitiveRoot z d) :
    IsRoot (H A m h) z ↔ Endpoint A m h d :=
  (root_iff (by omega) hz).trans (test_large ha hm hl hu)

/-- Orders above the denominator range can only give a zero at n+1. -/
theorem outside_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hl : A+m < d) (hz : IsPrimitiveRoot z d) :
    IsRoot (H A m h) z ↔ A+m+1 = d ∧ Phase m d (h*A) := by
  rw [root_iff (by omega) hz,Test,Ends,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt (show m < d by omega),
    Nat.div_eq_of_lt (show m < d by omega)]
  have he : ¬ (A+m = m ∨ m = 0) := by omega
  rw [and_iff_right (show m ≤ A+m by omega),and_iff_right (Or.inl rfl),
    iff_false_intro he,false_and,false_or]
  exact and_congr_left' (by omega)

theorem mult_iff (ha : 1 ≤ A) (hh : 2*h ≠ m) (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (H A m h) = 1 ↔ Test A m h d :=
  (simple_iff ha hh (by omega) hz).trans (root_iff hd hz)

theorem mult_large (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hl : d ≤ A+m) (hu : A+m < 2*d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (H A m h) = 1 ↔ Endpoint A m h d :=
  (simple_iff ha hh (by omega) hz).trans (large_iff ha hm hl hu hz)

/-- At noncentral marks every order with two or more denominator factors
survives. The three endpoint alternatives describe all other cancellations. -/
theorem pole_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (H A m h) < rootMultiplicity z (Poles.Q ℂ (A+m)) ↔
      2*d ≤ A+m ∨ (d ≤ A+m ∧ ¬ Endpoint A m h d) := by
  rw [Poles.Q_mult hd hz]
  have hs := simple ha hh hd hz
  have h₂ := Nat.le_div_iff_mul_le (x := 2) (y := A+m) hd
  have h₁ := Nat.le_div_iff_mul_le (x := 1) (y := A+m) hd
  rw [Nat.one_mul] at h₁
  by_cases hh' : 2*d ≤ A+m
  · exact iff_of_true (by omega) (.inl hh')
  by_cases hl : d ≤ A+m
  · rw [← mult_large ha hm hh hl (by omega) hz]
    omega
  · exact iff_of_false (by omega) (fun hp => hp.elim hh' (fun h => hl h.1))


/-- In the upper half the geometric omission occurs exactly at d = A.
It can coincide with the phase endpoint. -/
theorem size_large (ha : 1 ≤ A) (hm : 1 ≤ m) (hl : d ≤ A+m) (hu : A+m < 2*d) :
    Intervals.hasSize (A-1) 1 (m-1) d ↔ d ≠ A := by
  rw [Intervals.sizes (by decide)]
  omega

theorem supported_iff (ha : 1 ≤ A) (hm : 1 ≤ m) (hl : d ≤ A+m) (hu : A+m < 2*d)
    (hz : IsPrimitiveRoot z d) :
    Intervals.hasSize (A-1) 1 (m-1) d ∧ IsRoot (H A m h) z ↔
      (A < m ∧ d = m ∧ d ∣ h*A) ∨
      (d ≠ A ∧ A+m = 2*d-1 ∧ Phase (m%d) d (h*A)) := by
  rw [size_large ha hm hl hu,large_iff ha hm hl hu hz,Endpoint]
  constructor
  · rintro ⟨hne,he|hp|⟨_,hd⟩⟩
    · exact .inl he
    · exact .inr ⟨hne,hp⟩
    · exact (hne hd).elim
  · rintro (⟨ht,he,hdiv⟩|⟨hne,hp⟩)
    · exact ⟨by omega,.inl ⟨ht,he,hdiv⟩⟩
    · exact ⟨hne,.inr (.inl hp)⟩

/-- Positive block sizes exclude order one even at central marks. -/
theorem at_one (ha : 1 ≤ A) (hm : 1 ≤ m) : ¬ IsRoot (H A m h) 1 := by
  rw [root_iff_eval,one_pow]
  exact at_one_ne_one ha hm

open scoped Classical

/-- Arithmetic zero multiplicity for the noncentral numerator. -/
def zeros (A m h d : ℕ) : ℕ := if 2 ≤ d ∧ Test A m h d then 1 else 0

theorem multiplicity (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (H A m h) = zeros A m h d := by
  have hs := simple ha hh hd hz
  unfold zeros
  split
  · next he => exact (mult_iff ha hh he.1 hz).mpr he.2
  · next he =>
    have hn : ¬ IsRoot (H A m h) z := by
      by_cases hd' : 2 ≤ d
      · exact fun e => he ⟨hd',(root_iff hd' hz).mp e⟩
      · have hz' : z = 1 := by simpa [show d = 1 by omega] using hz.pow_eq_one
        rw [hz']
        exact at_one ha hm
    have hne := mt (simple_iff ha hh hd hz).mp hn
    omega

/-- Pole order of H / Q after cancellation at any primitive root. -/
theorem poles (ha : 1 ≤ A) (hm : 1 ≤ m) (hh : 2*h ≠ m)
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (Poles.Q ℂ (A+m)) - rootMultiplicity z (H A m h) =
      (A+m)/d - zeros A m h d := by
  rw [Poles.Q_mult hd hz,multiplicity ha hm hh hd hz]

end PathPeriods.MarkedRoot
