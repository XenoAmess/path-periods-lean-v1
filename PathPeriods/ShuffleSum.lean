module

public import PathPeriods.FixedShuffle

@[expose] public section
noncomputable section

namespace PathPeriods.ShuffleSum

open MajorOrder ChainAttach FixedShuffle MajorIndex Polynomial SingleGaussian
open scoped Classical

variable {V : Type} [Fintype V] {a n : ℕ} {ω : V → ℕ} {R : V → V → Prop}

abbrev Merge (V : Type) (a n : ℕ) := Fin (a+n+1) ≃ Fin a ⊕ V

def pos (p : Merge V a n) (v : V) := (p.symm (.inr v)).val

omit [Fintype V] in
theorem pos_inj (p : Merge V a n) : Function.Injective (pos p) :=
  fun _ _ he => Sum.inr.inj (p.symm.injective (Fin.ext he))

/-- Recover the original extension by reading the old vertices in order. -/
def restrict (hn : Fintype.card V = n+1) (p : Merge V a n) : Fin (n+1) ≃ V :=
  order hn (pos_inj p) (fun _ => 0)

theorem restrict_eq (hn : Fintype.card V = n+1) (p : Merge V a n) (e : Fin (n+1) ≃ V) :
    restrict hn p = e ↔ StrictMono (fun i => p.symm (.inr (e i))) := by
  rw [restrict,order_eq]
  unfold StrictMono
  simp only [Function.comp_apply,key,Prod.Lex.lt_iff,ofLex_toLex,lt_self_iff_false,
    false_or,true_and,pos]
  rfl

theorem eligible (hn : Fintype.card V = n+1) (v : V) {p : Merge V a n}
    (hp : p ∈ extns (attach a v R) (a+n+1)) : restrict hn p ∈ extns R (n+1) := by
  have hh := (restrict_eq hn p _).mp rfl
  rw [MajorOrder.mem] at hp ⊢
  intro i j hij
  rw [← hh.lt_iff_lt]
  simpa using hp (.inr i) (.inr j) hij

theorem fibre (hn : Fintype.card V = n+1) (v : V)
    {e : Fin (n+1) ≃ V} (he : e ∈ extns R (n+1)) :
    (extns (attach a v R) (a+n+1)).filter (fun p => restrict hn p = e) =
      shuffles a e (e.symm v) := by
  ext p
  rw [Finset.mem_filter,MajorOrder.mem,restrict_eq,FixedShuffle.mem,e.apply_symm_apply]
  constructor
  · rintro ⟨h,hm⟩
    exact ⟨fun {i j} hij => h (.inl i) (.inl j) hij,fun i => h (.inl i) (.inr v) rfl,hm⟩
  · rintro ⟨hl,hv,hr⟩
    refine ⟨?_,hr⟩
    rintro (i|i) (j|j) hij
    · exact hl hij
    · change j = v at hij
      subst j
      exact hv i
    · exact False.elim hij
    · simpa using hr ((MajorOrder.mem.mp he) i j hij)

/-- One Gaussian summand per original extension, with its actual
major index and its number of descents at or after the chosen position. -/
theorem expansion (hn : Fintype.card V = n+1) (hi : Function.Injective ω)
    (R : V → V → Prop) (v : V) (a : ℕ) :
    enumerator (attach a v R) (label a ω) (a+n) =
      ∑ e ∈ extns R (n+1), X ^ (MajorChain.maj ω e + a*tailCount ω e (e.symm v)) *
        G a (e.symm v).val := by
  rw [enumerator,← Finset.sum_fiberwise_of_maps_to
    (g:=restrict (a:=a) hn) (t:=extns R (n+1)) (fun _ h => eligible hn v h)]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [fibre hn v he,fixed hi]

theorem series (hn : Fintype.card V = n+1) (hi : Function.Injective ω)
    (hR : ∀ i, ¬R i i) (v : V) (a : ℕ) :
    IdealCount.F (attach a v R) (mark (label a ω)) Finset.univ *
      (Poles.Q ℂ (a+n+1) : PowerSeries ℂ) =
      ((∑ e ∈ extns R (n+1), X ^ (MajorChain.maj ω e + a*tailCount ω e (e.symm v)) *
        G a (e.symm v).val : ℂ[X]) : PowerSeries ℂ) := by
  rw [formula (n:=a+n) (by simp [hn,add_assoc]) (injective a hi) (irrefl a v hR),
    expansion hn hi]

end PathPeriods.ShuffleSum
