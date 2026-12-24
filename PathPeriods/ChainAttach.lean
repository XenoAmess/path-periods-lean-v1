module

public import PathPeriods.ChainGaps
public import PathPeriods.WordLabelling

@[expose] public section
noncomputable section

namespace PathPeriods.ChainAttach

open MajorOrder ChainGaps
open scoped Classical

variable {V : Type} {a n : ℕ}

def attach (a : ℕ) (v : V) (R : V → V → Prop) :
    Fin a ⊕ V → Fin a ⊕ V → Prop
  | .inl i, .inl j => i < j
  | .inl _, .inr y => y = v
  | .inr _, .inl _ => False
  | .inr x, .inr y => R x y

def label (a : ℕ) (ω : V → ℕ) : Fin a ⊕ V → ℕ
  | .inl i => i.val
  | .inr x => a + ω x

theorem injective (a : ℕ) {ω : V → ℕ} (hω : Function.Injective ω) :
    Function.Injective (label a ω) := by
  rintro (i|i) (j|j) he <;> simp [label] at he ⊢
  · exact Fin.ext he
  · omega
  · omega
  · exact hω he

theorem irrefl (a : ℕ) (v : V) {R : V → V → Prop} (h : ∀ i, ¬R i i) :
    ∀ i, ¬attach a v R i i := by
  rintro (i|i) <;> simp [attach,h]

/-- The positions in the old extension. -/
def linear (e : Fin (n+1) ≃ V) (i j : V) := e.symm i < e.symm j

def bit (ω : V → ℕ) (e : Fin (n+1) ≃ V) : Fin (n+1) → ℕ :=
  Fin.lastCases 0 (fun i => (MajorChain.desc ω e i).toNat)

def tailCount (ω : V → ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) :=
  ∑ i, if k ≤ i then bit ω e i else 0

theorem major (ω : V → ℕ) (e : Fin (n+1) ≃ V) :
    (∑ i, (i.val+1)*bit ω e i) = MajorChain.maj ω e := by
  rw [Fin.sum_univ_castSucc,MajorChain.maj]
  simp only [bit,Fin.lastCases_last,Fin.lastCases_castSucc,Nat.mul_zero,Nat.add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ω (e i.succ) < ω (e i.castSucc) <;> simp [MajorChain.desc,mark,h]

theorem tail (ω : V → ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) :
    tailCount ω e k = (Finset.univ.filter fun i : Fin n =>
      k.val ≤ i.val ∧ ω (e i.succ) < ω (e i.castSucc)).card := by
  rw [tailCount,Fin.sum_univ_castSucc,Finset.card_filter]
  simp only [bit,Fin.lastCases_last,Fin.lastCases_castSucc,ite_self,Nat.add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if k.val ≤ i.val then _ else _) = _
  by_cases h : ω (e i.succ) < ω (e i.castSucc) <;> simp [MajorChain.desc,mark,h]

theorem old {ω : V → ℕ} (hi : Function.Injective ω) (e : Fin (n+1) ≃ V) (x : V → ℕ) :
    (∀ i j, linear e i j → x j + (mark ω i j).toNat ≤ x i) ↔
      good (x ∘ e) 0 (bit ω e) := by
  have ho : (∀ i j, linear e i j → x j + (mark ω i j).toNat ≤ x i) ↔
      StrictMono (key ω x ∘ e) := by
    constructor
    · intro h i j hij
      exact (compare_iff x hi (e.injective.ne hij.ne)).mpr
        (h _ _ (by simpa [linear] using hij))
    · intro h i j hij
      have hn : i ≠ j := fun he => by rw [linear,he] at hij; exact lt_irrefl _ hij
      rw [← compare_iff x hi hn]
      simpa [Function.comp_def] using h hij
  rw [ho,← MajorChain.sorted hi,MajorChain.chain,MajorChain.fits_bits]
  have he (i : Fin n) : after (x ∘ e) 0 i.castSucc = (x ∘ e) i.succ := by
    rw [after,dite_eq_left (by simp)]; rfl
  constructor
  · intro h i
    cases i using Fin.lastCases with
    | last => simp [bit,after]
    | cast i => simpa only [bit,Fin.lastCases_castSucc,he] using h i
  · intro h i
    simpa only [bit,Fin.lastCases_castSucc,he] using h i.castSucc

variable [Fintype V]

theorem fits (v : V) (ω : V → ℕ) (R : V → V → Prop) (p : Fin a ⊕ V → ℕ) :
    IdealCount.Fits (attach a v R) (mark (label a ω)) Finset.univ p ↔
      good (p ∘ Sum.inl) (p (.inr v)) 0 ∧
      IdealCount.Fits R (mark ω) Finset.univ (p ∘ Sum.inr) := by
  rw [left_chain]
  simp only [IdealCount.Fits,Finset.mem_univ,not_true_eq_false,false_implies,forall_const]
  constructor
  · rintro ⟨_,h⟩
    refine ⟨⟨?_,?_⟩,fun _ => trivial,?_⟩
    · intro i j hij
      rcases hij.eq_or_lt with rfl|lt
      · exact le_rfl
      · have h' := h (.inl i) (.inl j) lt
        simpa [mark,label,not_lt_of_ge (show i.val ≤ j.val from hij)] using h'
    · intro i
      have h' := h (.inl i) (.inr v) rfl
      simpa [mark,label,show ¬a+ω v < i.val by omega] using h'
    · intro i j hij
      simpa [mark,label] using h (.inr i) (.inr j) hij
  · rintro ⟨⟨ha,hv⟩,_,h⟩
    refine ⟨fun _ => trivial,?_⟩
    rintro (i|i) (j|j) hij
    · change i < j at hij
      simpa [mark,label,not_lt_of_ge (show i.val ≤ j.val from hij.le)] using ha hij.le
    · change j = v at hij
      subst j
      simpa [mark,label,show ¬a+ω v < i.val by omega] using hv i
    · exact False.elim hij
    · simpa [mark,label] using h i j hij

theorem pair {ω : V → ℕ} (hi : Function.Injective ω)
    (e : Fin (n+1) ≃ V) (k : Fin (n+1)) (p : Fin a ⊕ V → ℕ) :
    IdealCount.Fits (attach a (e k) (linear e)) (mark (label a ω)) Finset.univ p ↔
      good (p ∘ Sum.inl) (p (.inr (e k))) 0 ∧
      good ((p ∘ Sum.inr) ∘ e) 0 (bit ω e) := by
  rw [fits,← old hi]
  simp [IdealCount.Fits]

end PathPeriods.ChainAttach
