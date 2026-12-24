module

public import PathPeriods.IdealCount

@[expose] public section
noncomputable section

namespace PathPeriods.WordPotential

open scoped Classical
open IdealCount

variable {V : Type} [Fintype V] [PartialOrder V]
variable {σ τ : V → V → Bool} {φ : V → ℤ}

/-- The difference is target minus source on each cover. -/
structure Change (σ τ : V → V → Bool) (φ : V → ℤ) : Prop where
  diff : ∀ i j, CovBy i j →
    ((τ i j).toNat : ℤ) - (σ i j).toNat = φ i - φ j
  top : ∀ i, IsMax i → φ i = 0

omit [Fintype V] in
theorem reverse (h : Change σ τ φ) : Change τ σ (-φ) := by
  constructor
  · intro i j e
    simp only [Pi.neg_apply]
    have := h.diff i j e
    omega
  · intro i hi
    simp [h.top i hi]

abbrev Part (σ : V → V → Bool) :=
  {x : V → ℕ // Fits CovBy σ Finset.univ x}

private theorem descends (h : Change σ τ φ) (x : Part σ) (i j : V) (e : CovBy i j) :
    (x.val j : ℤ) + φ j + (τ i j).toNat ≤ (x.val i : ℤ) + φ i := by
  have he := h.diff i j e
  have hx := x.property.2 i j e (Finset.mem_univ _) (Finset.mem_univ _)
  omega

/-- Only maxima need a boundary condition. Negative potentials are allowed. -/
theorem nonnegative (h : Change σ τ φ) (x : Part σ) (i : V) :
    0 ≤ (x.val i : ℤ) + φ i := by
  classical
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    by_cases hi : IsMax i
    · simp [h.top i hi]
    have he : (Finset.univ.filter (fun j => i < j)).Nonempty := by
      by_contra hn
      apply hi
      intro j hij
      by_contra hji
      exact hn ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_not_ge hij hji⟩⟩
    obtain ⟨j,hj,hmin⟩ := Finset.exists_minimal he
    have hij := (Finset.mem_filter.mp hj).2
    have ec : CovBy i j := by
      refine ⟨hij,?_⟩
      intro k hik hkj
      exact hkj.not_ge (hmin (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik⟩) hkj.le)
    have h₁ := descends h x i j ec
    have h₂ := ih j hij
    omega

def add (h : Change σ τ φ) (x : Part σ) : Part τ :=
  ⟨fun i => ((x.val i : ℤ) + φ i).toNat, by
    refine ⟨by simp,?_⟩
    intro i j e _ _
    dsimp only
    have hi := nonnegative h x i
    have hj := nonnegative h x j
    have he := descends h x i j e
    omega⟩

theorem coord (h : Change σ τ φ) (x : Part σ) (i : V) :
    ((add h x).val i : ℤ) = x.val i + φ i :=
  Int.toNat_of_nonneg (nonnegative h x i)

def translate (h : Change σ τ φ) : Part σ ≃ Part τ where
  toFun := add h
  invFun := add (reverse h)
  left_inv x := by
    apply Subtype.ext
    funext i
    have ha := coord (reverse h) (add h x) i
    rw [coord h x i,Pi.neg_apply] at ha
    omega
  right_inv y := by
    apply Subtype.ext
    funext i
    have ha := coord h (add (reverse h) y) i
    rw [coord (reverse h) y i,Pi.neg_apply] at ha
    omega

/-- The bijection, its coordinate action and its signed weight shift. -/
theorem translation (h : Change σ τ φ) :
    ∃ e : Part σ ≃ Part τ, ∀ x : Part σ,
      (∀ i, ((e x).val i : ℤ) = x.val i + φ i) ∧
      (∑ i, ((e x).val i : ℤ)) = (∑ i, (x.val i : ℤ)) + ∑ i, φ i := by
  refine ⟨translate h, fun x => ⟨coord h x,?_⟩⟩
  change (∑ i, ((add h x).val i : ℤ)) = _
  simp only [coord,Finset.sum_add_distrib]

end PathPeriods.WordPotential
