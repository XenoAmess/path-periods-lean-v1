module

public import PathPeriods.WordPrefix
public import PathPeriods.WordInitial
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section

namespace PathPeriods.MajorOrder

open IdealCount
open scoped Classical

variable {V : Type} {n : ℕ} {ω : V → ℕ}

/-- Sorting first by decreasing value, then by increasing vertex label. -/
def key (ω x : V → ℕ) (v : V) : ℕᵒᵈ ×ₗ ℕ := toLex (OrderDual.toDual (x v),ω v)

def mark (ω : V → ℕ) (i j : V) : Bool := decide (ω j < ω i)

theorem key_inj (hω : Function.Injective ω) (x : V → ℕ) :
    Function.Injective (key ω x) := fun _ _ h =>
  hω (congrArg (fun u => (ofLex u).2) h)

theorem compare_iff (x : V → ℕ) (hω : Function.Injective ω) {i j : V} (hne : i ≠ j) :
    key ω x i < key ω x j ↔ x j + (mark ω i j).toNat ≤ x i := by
  have ht := hω.ne hne
  rw [Prod.Lex.lt_iff]
  change x j < x i ∨ x i = x j ∧ ω i < ω j ↔ _
  by_cases h : ω j < ω i
  · simp [mark,h]; omega
  · simp [mark,h]; omega

/-- The entries of an extension are vertices, its inverse gives the ranks. -/
def extns [Fintype V] (R : V → V → Prop) (n : ℕ) : Finset (Fin n ≃ V) :=
  Finset.univ.filter fun e => ∀ i j, Relation.TransGen R i j → e.symm i < e.symm j

variable [Fintype V] {R : V → V → Prop}

theorem mem {e : Fin n ≃ V} :
    e ∈ extns R n ↔ ∀ i j, R i j → e.symm i < e.symm j := by
  rw [extns,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  constructor
  · exact fun h i j he => h i j (.single he)
  · intro h i j hij
    induction hij with
    | single he => exact h _ _ he
    | tail _ he ih => exact lt_trans ih (h _ _ he)

theorem sorted_unique (hn : Fintype.card V = n) (hω : Function.Injective ω) (x : V → ℕ) :
    ∃! e : Fin n ≃ V, StrictMono (key ω x ∘ e) := by
  let _ : LinearOrder V := LinearOrder.lift' (key ω x) (key_inj hω x)
  let e := Fintype.orderIsoFinOfCardEq V hn
  refine ⟨e.toEquiv,e.strictMono,?_⟩
  intro f hf
  have h : StrictMono f := hf
  have he : h.orderIsoOfSurjective f f.surjective = e := Subsingleton.elim _ _
  exact Equiv.ext fun i => congrArg (fun g : Fin n ≃o V => g i) he

def order (hn : Fintype.card V = n) (hω : Function.Injective ω) (x : V → ℕ) :=
  (sorted_unique hn hω x).exists.choose

theorem order_eq (hn : Fintype.card V = n) (hω : Function.Injective ω) (x : V → ℕ)
    (e : Fin n ≃ V) :
    order hn hω x = e ↔ StrictMono (key ω x ∘ e) := by
  have h : StrictMono (key ω x ∘ order hn hω x) := (sorted_unique hn hω x).exists.choose_spec
  constructor
  · rintro rfl
    exact h
  · exact (sorted_unique hn hω x).unique h

theorem fits (hR : ∀ i, ¬ R i i) (hω : Function.Injective ω)
    (x : V → ℕ) {e : Fin n ≃ V} (he : StrictMono (key ω x ∘ e)) :
    Fits R (mark ω) Finset.univ x ↔ e ∈ extns R n := by
  rw [mem]
  have hc (i j : V) (hij : R i j) :
      e.symm i < e.symm j ↔ x j + (mark ω i j).toNat ≤ x i := by
    rw [← he.lt_iff_lt,Function.comp_apply,Function.comp_apply,
      e.apply_symm_apply,e.apply_symm_apply]
    exact compare_iff x hω (fun h => hR i (h ▸ hij))
  simp [Fits]
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => (hc i j hij).symm

end PathPeriods.MajorOrder
