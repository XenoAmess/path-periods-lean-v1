module

public import PathPeriods.WordInitial
public import PathPeriods.WordValuation
public import PathPeriods.WordCyclo

@[expose] public section

/-! Sufficient witnesses for the long-prefix check. The certificate for each
order can use a different field. Inconclusive evaluations give no conclusion. -/
namespace PathPeriods.ScanProof
open Polynomial Word WordFull

variable {a d k p e : ℕ} {w : W}

theorem prefix_size (w : W) (hd : 0 < d) (ha : d ≤ a) : Word.size (signs a w) d := by
  have h := (WordInitial.initial a w d).mpr (Or.inl ⟨hd,ha⟩)
  rw [Inversions.intervals_mem] at h
  refine ⟨0,d-1,by omega,?_,Or.inl rfl,?_,by omega⟩
  · unfold signs
    omega
  · unfold signs
    exact h.2.2.2.imp_left (by omega)

theorem long_size (ha : w.length ≤ a) (hd : a < d) (h : Word.size (signs a w) d) :
    ∃ j ∈ cuts w, d+j = a+w.length+1 := by
  obtain ⟨l,r,hl,hr,hl',hr',he⟩ := h
  have hm : (l,r+1) ∈ Inversions.intervals (signs a w) := by
    rw [Inversions.intervals_mem]
    exact ⟨by omega,by omega,hl',hr'.imp_left (by omega)⟩
  cases Nat.eq_zero_or_pos l with
  | inl h0 =>
    subst l
    rw [signs,WordInitial.initial] at hm
    simp only [Nat.sub_zero] at he
    subst d
    exact hm.resolve_left (by omega)
  | inr hpos =>
    have := WordInitial.other a w hpos hm
    omega

/-- A power larger than the prefix that divides D is itself an initial
interval size, since the total number of vertices is strictly below 2a. -/
theorem large_power (ha : w.length+1 < a) (hp : p.Prime) (he : 0 < e)
    (h : p^e ∣ Word.D (signs a w)) (hgt : a < p^e) :
    ∃ j ∈ cuts w, p^e+j = a+w.length+1 := by
  classical
  have hp' : One.Prime p := ⟨hp.one_lt,hp.eq_one_or_self_of_dvd⟩
  obtain ⟨d,hd,hu,hm,hdiv⟩ := One.power_fold hp' he h
  have hs : Word.size (signs a w) d := of_decide_eq_true hm
  simp only [signs, prepend, List.length_map, List.length_append, List.length_replicate] at hu
  have hle := Nat.le_of_dvd hd hdiv
  have h₂ : d < 2*p^e := by omega
  obtain ⟨j,hj,hj'⟩ := long_size (by omega) (by omega) hs
  obtain ⟨t,ht⟩ := hdiv
  have ht' : t < 2 := by
    by_contra! hn
    have := Nat.mul_le_mul_left (p^e) hn
    omega
  have ht1 : t = 1 := by
    by_cases hz : t = 0
    · simp [hz] at ht
      omega
    omega
  rw [ht1,mul_one] at ht
  exact ⟨j,hj,ht ▸ hj'⟩

/-- A nonzero evaluation in a field gives nonvanishing over the complex
numbers at every primitive root of the same order. -/
theorem transfer {F : Type*} [Field F] {x : F} {z : ℂ} (hd : 0 < d)
    (hx : IsPrimitiveRoot x d) (hz : IsPrimitiveRoot z d) (f : ℤ[X])
    (h : (f.map (Int.castRingHom F)).eval x ≠ 0) :
    (f.map (Int.castRingHom ℂ)).eval z ≠ 0 := by
  intro he
  have hc : cyclotomic d ℤ ∣ f := by
    rw [cyclotomic_eq_minpoly hz hd]
    apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral hd)
    rw [aeval_def, eval₂_eq_eval_map]
    exact he
  obtain ⟨g,rfl⟩ := hc
  have hx' := hx.isRoot_cyclotomic hd
  rw [IsRoot.def] at hx'
  apply h
  rw [Polynomial.map_mul,map_cyclotomic_int,eval_mul,hx',zero_mul]

/-- A modular certificate for an order, with no claim in the zero case. -/
def Cert (a : ℕ) (w : W) (d : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (x : F), IsPrimitiveRoot x d ∧
    ((WordMoments.HZ w (a+w.length+1)).map (Int.castRingHom F)).eval x ≠ 0

theorem certify (hd : 0 < d) (h : Cert a w d) (ho : 0 < WordMoments.order a w d) :
    hit a w d := by
  obtain ⟨F,inst,x,hx,h⟩ := h
  let z := Complex.exp (2 * Real.pi * Complex.I / d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hv := transfer hd hx hz _ h
  rw [WordMoments.map_HZ] at hv
  have hm := WordTest.same_pole (WordExpansion.expand a w)
    (WordSeries.nonzero a w) (WordMoments.den_ne_zero a w) z
  rw [WordMoments.den_mult a w hd hz,rootMultiplicity_eq_zero
    (show ¬(WordCut.H w (a+w.length+1)).IsRoot z from hv)] at hm
  exact (pole_iff hd hz).mp (by omega)

theorem small_order (hd : 0 < d) (hu : d ≤ a) (w : W) :
    0 < WordMoments.order a w d := by
  have : 0 < a/d := Nat.div_pos hu hd
  exact Nat.add_pos_left (Nat.add_pos_left this _) _

theorem cut_order {j : ℕ} (hj : j ∈ cuts w) (he : d+j = a+w.length+1) :
    0 < WordMoments.order a w d := by
  have h : 0 < ((cuts w).filter (fun j => d ∣ a+w.length+1-j)).card :=
    Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,by rw [← he, Nat.add_sub_cancel]⟩⟩
  exact Nat.add_pos_right _ h

/-- One small-power test per prime, and a direct test at each larger
prime power among the cuts. This suffices even if some other orders are lost. -/
theorem screen (ha : w.length+1 < a)
    (small : ∀ p e : ℕ, p.Prime → 0 < e → p^e ≤ a → a < p^(e+1) →
      Cert a w (a / p^e * p^e))
    (large : ∀ p e : ℕ, p.Prime → 0 < e → a < p^e →
      (∃ j ∈ cuts w, p^e+j = a+w.length+1) → Cert a w (p^e)) :
    T a w = Word.D (signs a w) := by
  have hd := WordGeometry.D_pos (signs a w)
  refine le_antisymm (Nat.le_of_dvd hd (T_dvd_D a w)) (le_of_not_gt ?_)
  intro loss
  obtain ⟨p,hp,he,hn⟩ := (collapse_iff a w).mp loss
  let e := (Word.D (signs a w)).factorization p
  change 0 < e at he
  change ∀ d, 0 < d → d ≤ a+w.length+1 → p^e ∣ d → ¬ hit a w d at hn
  have hpw : p^e ∣ Word.D (signs a w) := Nat.ordProj_dvd _ _
  have hpos : 0 < p^e := Nat.pow_pos hp.pos
  by_cases hle : p^e ≤ a
  · have hnext : a < p^(e+1) := by
      by_contra! hh
      have h := WordGeometry.size_dvd_D (prefix_size w (Nat.pow_pos hp.pos) hh)
      have : e+1 ≤ e := (hp.pow_dvd_iff_le_factorization hd.ne').mp h
      omega
    have hl : 0 < a / p^e * p^e := Nat.mul_pos (Nat.div_pos hle hpos) hpos
    have hu := Nat.div_mul_le_self a (p^e)
    exact hn _ hl (by omega) (dvd_mul_left _ _)
      (certify hl (small p e hp he hle hnext) (small_order hl hu w))
  · have hc := large_power ha hp he hpw (by omega)
    have hh := large p e hp he (by omega) hc
    obtain ⟨j,hj,hj'⟩ := hc
    exact hn _ hpos (by omega) (dvd_refl _) (certify hpos hh (cut_order hj hj'))

end PathPeriods.ScanProof
