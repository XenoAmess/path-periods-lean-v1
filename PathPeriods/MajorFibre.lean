module

public import PathPeriods.MajorChain

@[expose] public section
noncomputable section

namespace PathPeriods.MajorFibre

open MajorOrder MajorChain WordConditional
open scoped Classical

variable {V : Type} [Fintype V] {R : V → V → Prop} {ω : V → ℕ} {n : ℕ}

theorem eligible (hn : Fintype.card V = n+1) (hω : Function.Injective ω)
    (hR : ∀ i, ¬ R i i) (N : ℕ) :
    Set.MapsTo (order hn hω) ↑(IdealCount.labels R (mark ω) Finset.univ N)
      ↑(extns R (n+1)) := by
  intro x hx
  exact (fits hR hω x ((order_eq hn hω x _).mp rfl)).mp (IdealCount.mem_labels.mp hx).1

/-- At a fixed weight N the fibre of the sorting map over e is precisely
the weak chain with mandatory drops at the descents of its labels. -/
theorem iff_mem (hn : Fintype.card V = n+1) (hω : Function.Injective ω)
    (hR : ∀ i, ¬ R i i) (N : ℕ) {e : Fin (n+1) ≃ V} (he : e ∈ extns R (n+1))
    (x : V → ℕ) :
    x ∈ (IdealCount.labels R (mark ω) Finset.univ N).filter (fun y => order hn hω y = e) ↔
      List.ofFn (x ∘ e) ∈ Word.labels (chain ω e) N := by
  rw [Finset.mem_filter,IdealCount.mem_labels,order_eq,mem_full,sorted hω,List.sum_ofFn,
    show (∑ i, (x ∘ e) i) = ∑ i, x i from Equiv.sum_comp e x]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(fits hR hω x h.1).mpr he,h.2⟩,h.1⟩⟩

private theorem of_length {l : List ℕ} {m : ℕ} (h : l.length = m) :
    ∃ f : Fin m → ℕ, List.ofFn f = l := by
  subst m
  exact ⟨l.get,l.ofFn_get⟩

theorem card (hn : Fintype.card V = n+1) (hω : Function.Injective ω)
    (hR : ∀ i, ¬ R i i) (N : ℕ) {e : Fin (n+1) ≃ V} (he : e ∈ extns R (n+1)) :
    ((IdealCount.labels R (mark ω) Finset.univ N).filter (fun y => order hn hω y = e)).card =
      (Word.labels (chain ω e) N).card := by
  apply Finset.card_bij (fun x _ => List.ofFn (x ∘ e))
  · exact fun x hx => (iff_mem hn hω hR N he x).mp hx
  · intro x _ y _ heq
    exact e.surjective.injective_comp_right (List.ofFn_injective heq)
  · intro l hl
    have h := fits_length (mem_full.mp hl).1
    rw [length] at h
    obtain ⟨f,rfl⟩ := of_length h
    have heq : List.ofFn ((f ∘ e.symm) ∘ e) = List.ofFn f := by simp [Function.comp_def]
    exact ⟨f ∘ e.symm,(iff_mem hn hω hR N he _).mpr (heq.symm ▸ hl),heq⟩

theorem count (hn : Fintype.card V = n+1) (hω : Function.Injective ω)
    (hR : ∀ i, ¬ R i i) (N : ℕ) :
    (IdealCount.labels R (mark ω) Finset.univ N).card =
      ∑ e ∈ extns R (n+1), (Word.labels (chain ω e) N).card := by
  rw [Finset.card_eq_sum_card_fiberwise (eligible hn hω hR N)]
  exact Finset.sum_congr rfl fun _ he => card hn hω hR N he

theorem sum (hn : Fintype.card V = n+1) (hω : Function.Injective ω)
    (hR : ∀ i, ¬ R i i) :
    IdealCount.F R (mark ω) Finset.univ =
      ∑ e ∈ extns R (n+1), Word.F 0 (chain ω e) := by
  apply PowerSeries.ext
  intro N
  rw [IdealCount.F,PowerSeries.coeff_mk,map_sum,count hn hω hR,Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ => by simp [Word.F,Word.prepend]

end PathPeriods.MajorFibre
