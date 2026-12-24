module

public import PathPeriods.WordLabelling

@[expose] public section
noncomputable section

namespace PathPeriods.TiedWeight

open IdealCount
open scoped Classical

variable {V : Type} [Fintype V]

def weak (_ _ : V) := false

def strict (R : V → V → Prop) (σ : V → V → Bool) :=
  (Finset.univ : Finset (V × V)).filter fun e => R e.1 e.2 ∧ σ e.1 e.2 = true

/-- Adding the reverse comparison imposes equality at each chosen edge. -/
def close (R : V → V → Prop) (T : Finset (V × V)) (i j : V) :=
  R i j ∨ (j,i) ∈ T

def tie {α : Type} (x : V → α) (T : Finset (V × V)) :=
  ∀ e ∈ T, x e.1 = x e.2

variable {R : V → V → Prop} {σ : V → V → Bool} {N : ℕ} {x : V → ℕ}

theorem chosen {T : Finset (V × V)} (hT : T ∈ (strict R σ).powerset)
    {e : V × V} (he : e ∈ T) : R e.1 e.2 ∧ σ e.1 e.2 = true :=
  (Finset.mem_filter.mp (Finset.mem_powerset.mp hT he)).2

theorem avoid :
    x ∈ labels R σ Finset.univ N ↔
      x ∈ labels R weak Finset.univ N ∧ ∀ e ∈ strict R σ, x e.1 ≠ x e.2 := by
  rw [mem_labels,mem_labels]
  constructor
  · rintro ⟨⟨hz,hf⟩,hs⟩
    refine ⟨⟨⟨hz,?_⟩,hs⟩,?_⟩
    · intro i j hij hi hj
      have := hf i j hij hi hj
      simp only [weak,Bool.toNat_false,Nat.add_zero]
      omega
    · intro e he
      obtain ⟨hr,hσ⟩ := (Finset.mem_filter.mp he).2
      have hh := hf _ _ hr (Finset.mem_univ _) (Finset.mem_univ _)
      rw [hσ,Bool.toNat_true] at hh
      omega
  · rintro ⟨⟨⟨hz,hf⟩,hs⟩,ht⟩
    refine ⟨⟨hz,?_⟩,hs⟩
    intro i j hij hi hj
    have hh := hf i j hij hi hj
    cases he : σ i j
    · exact hh
    · have hn : x i ≠ x j := ht (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,he⟩)
      exact Nat.lt_of_le_of_ne (by simpa [weak] using hh) hn.symm

theorem tied {T : Finset (V × V)} (hT : T ∈ (strict R σ).powerset) (N : ℕ) :
    labels (close R T) weak Finset.univ N =
      (labels R weak Finset.univ N).filter (fun x => tie x T) := by
  ext x
  rw [Finset.mem_filter,mem_labels,mem_labels]
  simp [Fits,weak,close,tie]
  constructor
  · rintro ⟨hf,hs⟩
    refine ⟨⟨fun i j h => hf i j (.inl h),hs⟩,?_⟩
    intro i j hij
    exact le_antisymm (hf _ _ (.inr hij)) (hf _ _ (.inl (chosen hT hij).1))
  · rintro ⟨⟨hf,hs⟩,ht⟩
    refine ⟨?_,hs⟩
    rintro i j (h|h)
    · exact hf _ _ h
    · exact (ht _ _ h).le

theorem indicator (x : V → ℕ) (S : Finset (V × V)) :
    (if ∀ e ∈ S, x e.1 ≠ x e.2 then (1:ℂ) else 0) =
      ∑ T ∈ S.powerset, if tie x T then (-1:ℂ)^T.card else 0 := by
  let g (e : V × V) : ℂ := if x e.1 = x e.2 then -1 else 0
  calc
    _ = ∏ e ∈ S, (1 + g e) := by
      split
      next h => exact (Finset.prod_eq_one (fun e he => by simp [g,h e he])).symm
      next h =>
        push Not at h
        obtain ⟨e,he,ht⟩ := h
        exact (Finset.prod_eq_zero he (by simp [g,ht])).symm
    _ = _ := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T _ => ?_
      unfold g tie
      rw [Finset.prod_ite_zero,Finset.prod_const]
      split <;> simp_all

/-- Inclusion-exclusion at each total weight, including zero. -/
theorem count (R : V → V → Prop) (σ : V → V → Bool) (N : ℕ) :
    ((labels R σ Finset.univ N).card : ℂ) =
      ∑ T ∈ (strict R σ).powerset, (-1:ℂ)^T.card *
        ((labels (close R T) weak Finset.univ N).card : ℂ) := by
  have he : labels R σ Finset.univ N = (labels R weak Finset.univ N).filter
      (fun x => ∀ e ∈ strict R σ, x e.1 ≠ x e.2) := by
    ext x
    rw [Finset.mem_filter,avoid]
  rw [he,← Finset.sum_boole]
  simp_rw [indicator]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T ht => ?_
  rw [tied ht,← Finset.sum_boole,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [mul_ite]

theorem series (R : V → V → Prop) (σ : V → V → Bool) :
    F R σ Finset.univ = ∑ T ∈ (strict R σ).powerset, PowerSeries.C ((-1:ℂ)^T.card) *
      F (close R T) weak Finset.univ := by
  apply PowerSeries.ext
  intro N
  rw [F,PowerSeries.coeff_mk,count,map_sum]
  exact Finset.sum_congr rfl fun T _ => by rw [PowerSeries.coeff_C_mul,F,PowerSeries.coeff_mk]

end PathPeriods.TiedWeight
