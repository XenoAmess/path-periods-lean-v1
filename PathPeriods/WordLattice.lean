module

public import PathPeriods.WordSlice

@[expose] public section
noncomputable section

namespace PathPeriods.WordLattice

open Geometry Reverse Word WordFull
open scoped Classical

/-- The transitive-closure version of the closed weight-one slice. -/
def poly (s : List Bool) : Set (V s → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∀ i j, Relation.TransGen (edge s) i j → x j ≤ x i}

theorem poly_eq (s : List Bool) : poly s = WordDimension.slice s := by
  ext x
  constructor
  · rintro ⟨hx,h,hx'⟩
    exact ⟨⟨hx,fun i j h' => hx' i j (.single h')⟩,h⟩
  · rintro ⟨⟨hx,hx'⟩,h⟩
    refine ⟨hx,h,?_⟩
    intro i j hij
    induction hij with
    | single he => exact hx' _ _ he
    | tail _ he ih => exact le_trans (hx' _ _ he) ih

def dilate (s : List Bool) (N : ℕ) : Set (V s → ℝ) :=
  (fun x => (N : ℝ) • x) '' poly s

/-- This includes dilation by zero, which cannot be checked by dividing by N. -/
theorem mem_dilate (s : List Bool) (N : ℕ) (x : V s → ℝ) :
    x ∈ dilate s N ↔ Cone (edge s) x ∧ ∑ i, x i = (N : ℝ) := by
  rw [dilate,poly_eq]
  constructor
  · rintro ⟨y,⟨⟨hy,he⟩,hw⟩,rfl⟩
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    refine ⟨⟨fun i => mul_nonneg hN (hy i),fun i j h => mul_le_mul_of_nonneg_left (he i j h) hN⟩,?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw, mul_one]
  · rintro ⟨hx,h⟩
    cases N with
    | zero =>
      rw [Nat.cast_zero] at h
      have hz : x = 0 := by
        funext i
        have hu := Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)
        exact le_antisymm (hu.trans_eq h) (hx.1 i)
      have hn : (Finset.univ : Finset (V s)).Nonempty := Finset.univ_nonempty
      have hi : Ideal (edge s) Finset.univ := fun _ _ _ _ => Finset.mem_univ _
      exact ⟨_,normalized_slice hn hi,by simp [hz]⟩
    | succ N =>
      have hp : 0 < ∑ i, x i := h.symm ▸ Nat.cast_pos.mpr (Nat.succ_pos N)
      refine ⟨_,rescale hx hp,?_⟩
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, ← h, mul_div_cancel₀ _ hp.ne']

/-- Strict edges are imposed on integral points after dilation. -/
def points (s : List Bool) (σ : V s → V s → Bool) (N : ℕ) :=
  {z : V s → ℤ // (fun i => (z i : ℝ)) ∈ dilate s N ∧
    ∀ i j, edge s i j → σ i j = true → z j < z i}

private theorem natural (s : List Bool) (σ : V s → V s → Bool) (N : ℕ) (x : V s → ℕ) :
    x ∈ IdealCount.labels (edge s) σ Finset.univ N ↔
      ((fun i => (x i : ℝ)) ∈ dilate s N ∧
        ∀ i j, edge s i j → σ i j = true → x j < x i) := by
  rw [IdealCount.mem_labels, mem_dilate]
  simp only [IdealCount.Fits, Cone, Finset.mem_univ, not_true_eq_false, false_implies,
    forall_const, true_and, Nat.cast_nonneg, Nat.cast_le,
    ← Nat.cast_sum, Nat.cast_inj]
  constructor
  · rintro ⟨hf,hs⟩
    refine ⟨⟨fun i j h => le_trans (Nat.le_add_right _ _) (hf i j h),hs⟩,?_⟩
    intro i j h hb
    have hh := hf i j h
    rw [hb, Bool.toNat_true] at hh
    exact hh
  · rintro ⟨⟨he,hs⟩,ht⟩
    refine ⟨?_,hs⟩
    intro i j hij
    cases hb : σ i j with
    | false => exact he i j hij
    | true => exact ht i j hij hb

/-- Coordinatewise inclusion into the integer lattice, with inverse given by toNat. -/
def integral (s : List Bool) (σ : V s → V s → Bool) (N : ℕ) :
    ↥(IdealCount.labels (edge s) σ Finset.univ N) ≃ points s σ N where
  toFun x := ⟨fun i => (x.val i : ℤ),by
    simpa only [Int.cast_natCast, Int.ofNat_lt] using (natural s σ N x.val).mp x.property⟩
  invFun z := ⟨fun i => (z.val i).toNat,by
    apply (natural s σ N _).mpr
    have hz (i : V s) : 0 ≤ z.val i := by
      have h : (0 : ℝ) ≤ (z.val i : ℝ) := ((mem_dilate s N _).mp z.property.1).1.1 i
      exact_mod_cast h
    refine ⟨?_,?_⟩
    · convert z.property.1 using 1
      funext i
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hz i)]
    · intro i j hij he
      have ht := z.property.2 i j hij he
      have hi := hz i
      have hj := hz j
      omega⟩
  left_inv x := Subtype.ext (by funext i; exact Int.toNat_natCast _)
  right_inv z := Subtype.ext (by
    funext i
    apply Int.toNat_of_nonneg
    have h : (0 : ℝ) ≤ (z.val i : ℝ) := ((mem_dilate s N _).mp z.property.1).1.1 i
    exact_mod_cast h)

/-- The counting model agrees with the geometric one at every weight. -/
def latticeEquiv (w : W) (N : ℕ) :
    ↥(Word.labels w N) ≃ points (w.map Prod.fst) (WordVector.marks w) N :=
  (WordVector.labelEquiv w N).trans (integral _ _ _)

def count (a : ℕ) (w : W) (N : ℕ) :=
  Nat.card (points ((prepend a w).map Prod.fst) (WordVector.marks (prepend a w)) N)

theorem counts (a : ℕ) (w : W) :
    (fun N => (count a w N : ℂ)) = Quasi.seq (Word.F a w) := by
  funext N
  rw [Quasi.seq, Word.F, PowerSeries.coeff_mk, count, ← Nat.card_congr (latticeEquiv (prepend a w) N),
    Nat.card_eq_finsetCard]

theorem period (a : ℕ) (w : W) (t : ℕ) :
    Quasi.HasPeriod (fun N => (count a w N : ℂ)) t ↔ 0 < t ∧ T a w ∣ t := by
  rw [counts, WordFull.period_iff]

/-- The ordinary Ehrhart count uses the unmarked dilated slice alone. -/
def ehrhart (s : List Bool) (N : ℕ) :=
  Nat.card {z : V s → ℤ // (fun i => (z i : ℝ)) ∈ dilate s N}

theorem weak_count (a : ℕ) (s : List Bool) (N : ℕ) :
    count a (Word.weak s) N = ehrhart (List.replicate a true ++ s) N := by
  have he : prepend a (Word.weak s) = Word.weak (List.replicate a true ++ s) := by
    simp [prepend,Word.weak]
  let u := List.replicate a true ++ s
  have hz : WordVector.marks (Word.weak u) = (fun _ _ => false) := by
    funext i j
    simp only [WordVector.marks, Word.weak, List.getElem?_map]
    cases u[min i.val j.val]? <;> rfl
  have hg : (Word.weak u).map Prod.fst = u := by simp [Word.weak, Function.comp_def]
  unfold count
  rw [he]
  change Nat.card (points ((Word.weak u).map Prod.fst) (WordVector.marks (Word.weak u)) N) =
    ehrhart u N
  rw [hz]
  generalize (Word.weak u).map Prod.fst = t at hg ⊢
  subst t
  simp [points,ehrhart]

theorem ehrhart_period (a : ℕ) (s : List Bool) (t : ℕ) :
    Quasi.HasPeriod (fun N => (ehrhart (List.replicate a true ++ s) N : ℂ)) t ↔
      0 < t ∧ T a (Word.weak s) ∣ t := by
  simp_rw [← weak_count]
  exact period _ _ _

end PathPeriods.WordLattice
