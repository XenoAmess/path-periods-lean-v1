module

public import PathPeriods.AttachedGaps

@[expose] public section
noncomputable section

namespace PathPeriods.FixedShuffle

open Poles ChainAttach AttachedGaps MajorIndex MajorOrder SingleGaussian Polynomial
open scoped Classical

variable {V : Type} [Fintype V] {a n : ℕ} {ω : V → ℕ}

/-- With k old entries before the fixed letter, the first k factors
are unchanged and the remaining old factors shift by a. -/
theorem factors (a : ℕ) (k : Fin (n+1)) :
    (∏ i : Fin a ⊕ Fin (n+1), Poles.factor ℂ (size a k i)) * G a k.val =
      Q ℂ (a+n+1) := by
  let f := fun i => Poles.factor ℂ (i+1 : ℕ)
  let g := fun i : ℕ => Poles.factor ℂ (i+1 + if k.val ≤ i then a else 0)
  have h1 : (∏ i : Fin (n+1), Poles.factor ℂ (size a k (.inr i))) =
      Q ℂ k.val * ∏ i ∈ Finset.range (n+1-k.val), f (a+k.val+i) := by
    change (∏ i : Fin (n+1), g i.val) = _
    rw [Fin.prod_univ_eq_prod_range g,show Finset.range (n+1) = Finset.range (k.val+(n+1-k.val)) by congr 1; omega,
      Finset.prod_range_add]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      simp [g,not_le.mpr this]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [g,ite_eq_left (Nat.le_add_right _ _),f]
      congr 1
      omega
  have h2 : (∏ i : Fin a, Poles.factor ℂ (size a k (.inl i))) =
      Q ℂ a := Fin.prod_univ_eq_prod_range f _
  have h3 : a+n+1 = a+k.val+(n+1-k.val) := by omega
  rw [Fintype.prod_sum_type,h1,h2,h3]
  conv_rhs => rw [Q,Finset.prod_range_add]
  change _ = Q ℂ (a+k.val) * _
  rw [← product]
  ac_rfl

/-- A shuffle of the small increasing chain with the old extension.
Every new vertex must precede the chosen old vertex. -/
def shuffles (a : ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) :=
  extns (attach a (e k) (linear e)) (a+n+1)

theorem mem {e : Fin (n+1) ≃ V} {k : Fin (n+1)} {p : Fin (a+n+1) ≃ Fin a ⊕ V} :
    p ∈ shuffles a e k ↔
      StrictMono (fun i => p.symm (.inl i)) ∧
      (∀ i, p.symm (.inl i) < p.symm (.inr (e k))) ∧
      StrictMono (fun i => p.symm (.inr (e i))) := by
  rw [shuffles,MajorOrder.mem]
  constructor
  · intro h
    exact ⟨fun {i j} hij => h (.inl i) (.inl j) hij,
      fun i => h (.inl i) (.inr (e k)) rfl,fun {i j} hij =>
      h (.inr (e i)) (.inr (e j)) (by simpa [attach,linear] using hij)⟩
  · rintro ⟨hl,hv,hr⟩ (i|i) (j|j) hij
    · exact hl hij
    · change j = e k at hij
      subst j; exact hv i
    · exact False.elim hij
    · simpa using hr (show e.symm i < e.symm j from hij)

/-- The last letter of the shuffled prefix has rank a+k (zero based). -/
theorem pinned {e : Fin (n+1) ≃ V} {k : Fin (n+1)}
    {p : Fin (a+n+1) ≃ Fin a ⊕ V} (hp : p ∈ shuffles a e k) :
    (p.symm (.inr (e k))).val = a+k.val := by
  obtain ⟨_,hv,hr⟩ := mem.mp hp
  let t := p.symm (.inr (e k))
  have hh : (∑ i, if p.symm i < t then 1 else 0 : ℕ) = t.val := by
    rw [← Equiv.sum_comp p (fun i => if p.symm i < t then (1:ℕ) else 0)]
    simp only [p.symm_apply_apply,Finset.sum_boole]
    rw [show Finset.univ.filter (fun i => i < t) = Finset.Iio t by ext; simp, Fin.card_Iio,Nat.cast_id]
  change t.val = _
  rw [← hh,Fintype.sum_sum_type,← Equiv.sum_comp e (fun v => if p.symm (.inr v) < t then 1 else 0)]
  have he (i : Fin (n+1)) : p.symm (.inr (e i)) < t ↔ i < k := hr.lt_iff_lt
  simp only [he,Finset.sum_boole,show Finset.univ.filter (fun i => i < k) = Finset.Iio k by ext; simp,
    Fin.card_Iio]
  have hx : Finset.univ.filter (fun i => p.symm (.inl i) < t) = Finset.univ := by
    ext i; simp [show p.symm (.inl i) < t from hv i]
  simp [hx]

theorem fixed (hi : Function.Injective ω) (a : ℕ) (e : Fin (n+1) ≃ V)
    (k : Fin (n+1)) :
    (∑ p ∈ shuffles a e k, (X : ℂ[X]) ^ MajorChain.maj (label a ω) p) =
      X ^ (MajorChain.maj ω e + a*tailCount ω e k) * G a k.val := by
  have hc : Fintype.card (Fin a ⊕ V) = a+n+1 := by
    rw [Fintype.card_sum,← Fintype.card_congr e,Fintype.card_fin,Fintype.card_fin,add_assoc]
  have h := formula (n:=a+n) hc (injective a hi)
    (irrefl a (e k) (R:=linear e) (fun _ => lt_irrefl _))
  rw [AttachedGaps.series hi,← factors a k,Polynomial.coe_mul,← mul_assoc,
    WeightedBox.product (pos a k)] at h
  apply Polynomial.coe_injective ℂ
  rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
  exact h.symm

end PathPeriods.FixedShuffle
