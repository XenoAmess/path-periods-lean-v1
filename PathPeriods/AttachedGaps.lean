module

public import PathPeriods.ChainAttach

@[expose] public section
noncomputable section

namespace PathPeriods.AttachedGaps

open ChainGaps ChainAttach MajorOrder
open scoped Classical

variable {a n : ℕ} {V : Type} {ω : V → ℕ}

abbrev Gaps (a n : ℕ) := Fin a ⊕ Fin (n+1) → ℕ

def size (a : ℕ) (k : Fin (n+1)) : Fin a ⊕ Fin (n+1) → ℕ
  | .inl i => i.val+1
  | .inr i => i.val+1 + if k ≤ i then a else 0

theorem pos (a : ℕ) (k : Fin (n+1)) : ∀ i, 0 < size a k i := by
  rintro (i|i) <;> simp [size]

def offset (a : ℕ) (ω : V → ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) :=
  MajorChain.maj ω e + a * tailCount ω e k

def oldRow (ω : V → ℕ) (e : Fin (n+1) ≃ V) (c : Gaps a n) :=
  build (c ∘ Sum.inr) 0 (bit ω e)

def decode (ω : V → ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) (c : Gaps a n) :
    Fin a ⊕ V → ℕ
  | .inl i => build (c ∘ Sum.inl) (oldRow ω e c k) 0 i
  | .inr v => oldRow ω e c (e.symm v)

def encode (ω : V → ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) (p : Fin a ⊕ V → ℕ) :
    Gaps a n
  | .inl i => extract (p ∘ Sum.inl) (p (.inr (e k))) 0 i
  | .inr i => extract ((p ∘ Sum.inr) ∘ e) 0 (bit ω e) i

theorem rows (ω : V → ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) (c : Gaps a n) :
    (decode ω e k c ∘ Sum.inr) ∘ e = oldRow ω e c := by
  funext i; simp [decode]

theorem left_inv (ω : V → ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) (c : Gaps a n) :
    encode ω e k (decode ω e k c) = c := by
  funext i
  cases i with
  | inl i =>
    rw [encode,decode,Equiv.symm_apply_apply]
    exact congrFun (left (c ∘ Sum.inl) 0 (oldRow ω e c k)) i
  | inr i =>
    rw [encode,rows]
    exact congrFun (left (c ∘ Sum.inr) (bit ω e) 0) i

variable [Fintype V]

theorem valid (hi : Function.Injective ω) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) (c : Gaps a n) :
    IdealCount.Fits (attach a (e k) (linear e)) (mark (label a ω)) Finset.univ
      (decode ω e k c) := by
  rw [pair hi,rows,decode,Equiv.symm_apply_apply]
  exact ⟨feasible (c ∘ Sum.inl) 0 _,feasible (c ∘ Sum.inr) (bit ω e) 0⟩

theorem right_inv (hi : Function.Injective ω) (e : Fin (n+1) ≃ V) (k : Fin (n+1))
    (p : Fin a ⊕ V → ℕ)
    (h : IdealCount.Fits (attach a (e k) (linear e)) (mark (label a ω)) Finset.univ p) :
    decode ω e k (encode ω e k p) = p := by
  rw [pair hi] at h
  have hr : oldRow ω e (encode ω e k p) = (p ∘ Sum.inr) ∘ e := right h.2
  funext i
  cases i with
  | inl i =>
    rw [decode,hr]
    exact congrFun (right h.1) i
  | inr v => simp [decode,hr]

theorem total_weight (ω : V → ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) (c : Gaps a n) :
    (∑ i, decode ω e k c i) = WeightedBox.weight (size a k) (offset a ω e k) c := by
  have hr : (∑ v, decode ω e k c (.inr v)) = ∑ i, oldRow ω e c i := by
    rw [← Equiv.sum_comp e (fun v => decode ω e k c (.inr v))]
    simp [decode]
  rw [Fintype.sum_sum_type,hr,WeightedBox.weight,Fintype.sum_sum_type,offset,← major]
  change (∑ i, build (c ∘ Sum.inl) (oldRow ω e c k) 0 i) + _ = _
  rw [total,oldRow,total]
  simp only [build,tailCount,Nat.zero_add,Nat.mul_zero,Pi.zero_apply,Nat.add_zero,
    Function.comp_apply,size,Finset.mul_sum]
  have he (i : Fin (n+1)) :
      a * (if k ≤ i then c (.inr i) + bit ω e i else 0) + (i.val+1)*(c (.inr i) + bit ω e i) =
      (i.val+1)*bit ω e i + a*(if k ≤ i then bit ω e i else 0) +
        (i.val+1 + if k ≤ i then a else 0)*c (.inr i) := by
    split <;> ring
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => he i
  simp only [Finset.sum_add_distrib] at hs
  omega

theorem series (hi : Function.Injective ω) (a : ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) :
    IdealCount.F (attach a (e k) (linear e)) (mark (label a ω)) Finset.univ =
      WeightedBox.series (size a k) (offset a ω e k) Finset.univ := by
  apply PowerSeries.ext
  intro N
  rw [IdealCount.F,WeightedBox.series,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  symm
  apply congrArg (fun m : ℕ => (m : ℂ))
  apply Finset.card_bij (fun c _ => decode ω e k c)
  · intro c hc
    rw [IdealCount.mem_labels,total_weight]
    exact ⟨valid hi _ _ _,((WeightedBox.mem (pos a k)).mp hc).1⟩
  · intro c _ d _ hh
    rw [← left_inv ω e k c,← left_inv ω e k d,hh]
  · intro p hp
    rw [IdealCount.mem_labels] at hp
    have he := right_inv hi e k p hp.1
    refine ⟨encode ω e k p,(WeightedBox.mem (pos a k)).mpr ⟨?_,by simp⟩,he⟩
    rw [← total_weight,he,hp.2]

end PathPeriods.AttachedGaps
