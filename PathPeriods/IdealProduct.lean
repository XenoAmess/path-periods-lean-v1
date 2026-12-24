module

public import PathPeriods.IdealCount

@[expose] public section
noncomputable section

namespace PathPeriods.IdealProduct

open scoped Classical
open IdealCount Geometry

variable {V : Type} [Fintype V] {E : V → V → Prop} {σ : V → V → Bool}
  {I A B : Finset V} {x y : V → ℕ}

theorem empty (E : V → V → Prop) (σ : V → V → Bool) : F E σ ∅ = 1 := by
  apply PowerSeries.ext
  intro N
  have he : labels E σ ∅ N = if N = 0 then {0} else ∅ := by
    ext x
    rw [mem_labels]
    constructor
    · rintro ⟨hx, hs⟩
      have hz : x = 0 := funext fun i => hx.1 i (Finset.notMem_empty _)
      have hn : N = 0 := by simpa [hz] using hs.symm
      simp [hn, hz]
    · split
      · intro h
        rw [Finset.mem_singleton] at h
        subst x N
        simp [Fits]
      · simp
  rw [F, PowerSeries.coeff_mk, he, PowerSeries.coeff_one]
  split <;> simp

/-- The two weights in the convolution are determined by the label pair. -/
def pairs (E : V → V → Prop) (σ : V → V → Bool) (A B : Finset V) (N : ℕ) :=
  (Finset.antidiagonal N).biUnion fun p => labels E σ A p.1 ×ˢ labels E σ B p.2

theorem mem_pairs {N : ℕ} :
    (x,y) ∈ pairs E σ A B N ↔ Fits E σ A x ∧ Fits E σ B y ∧
      (∑ i, x i) + (∑ i, y i) = N := by
  simp only [pairs, Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_product, mem_labels]
  constructor
  · rintro ⟨⟨a,b⟩, h, ⟨hx, ha⟩, hy, hb⟩
    exact ⟨hx, hy, by rw [ha, hb]; exact h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨(∑ i, x i, ∑ i, y i), h, ⟨hx, rfl⟩, hy, rfl⟩

theorem pairs_coeff (E : V → V → Prop) (σ : V → V → Bool) (A B : Finset V) (N : ℕ) :
    PowerSeries.coeff N (F E σ A * F E σ B) = (pairs E σ A B N).card := by
  have hd : (↑(Finset.antidiagonal N) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p => labels E σ A p.1 ×ˢ labels E σ B p.2) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hi hj
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_product.mp hi
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_product.mp hj
    exact hij (Prod.ext ((mem_labels.mp hi₁).2.symm.trans (mem_labels.mp hj₁).2)
      ((mem_labels.mp hi₂).2.symm.trans (mem_labels.mp hj₂).2))
  unfold pairs
  rw [Finset.card_biUnion hd, PowerSeries.coeff_mul]
  simp only [Nat.cast_sum, Finset.card_product, Nat.cast_mul, F, PowerSeries.coeff_mk]

def cut (A : Finset V) (x : V → ℕ) (i : V) : ℕ := if i ∈ A then x i else 0

omit [Fintype V] in
theorem fits_cut (hA : A ⊆ I) (hx : Fits E σ I x) : Fits E σ A (cut A x) := by
  refine ⟨fun i hi => ite_eq_right hi, ?_⟩
  intro i j he hi hj
  simpa only [cut, ite_eq_left hi, ite_eq_left hj] using hx.2 i j he (hA hi) (hA hj)

omit [Fintype V] in
theorem add_cut (hd : Disjoint A B) (hx : Fits E σ (A ∪ B) x) :
    cut A x + cut B x = x := by
  funext i
  by_cases ha : i ∈ A
  · simp [cut, ha, Finset.disjoint_left.mp hd ha]
  by_cases hb : i ∈ B
  · simp [cut, ha, hb]
  · have hz := hx.1 i (by simp [ha, hb])
    simp [cut, ha, hb, hz]

omit [Fintype V] in
theorem cut_add (hd : Disjoint A B) (hx : Fits E σ A x) (hy : Fits E σ B y) :
    cut A (x + y) = x := by
  funext i
  by_cases hi : i ∈ A
  · simp [cut, hi, hy.1 i (Finset.disjoint_left.mp hd hi)]
  · simp [cut, hi, hx.1 i hi]

omit [Fintype V] in
theorem fits_add (hA : Ideal E A) (hB : Ideal E B) (hd : Disjoint A B)
    (hx : Fits E σ A x) (hy : Fits E σ B y) : Fits E σ (A ∪ B) (x + y) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_union, not_or] at hi
    simp [hx.1 i hi.1, hy.1 i hi.2]
  · intro i j he _ hj
    rcases Finset.mem_union.mp hj with ha | hb
    · have hi := hA i j he ha
      simpa only [Pi.add_apply, hy.1 i (Finset.disjoint_left.mp hd hi),
        hy.1 j (Finset.disjoint_left.mp hd ha), add_zero] using hx.2 i j he hi ha
    · have hi := hB i j he hb
      simpa only [Pi.add_apply, hx.1 i (Finset.disjoint_left.mp hd.symm hi),
        hx.1 j (Finset.disjoint_left.mp hd.symm hb), zero_add] using hy.2 i j he hi hb

/-- Disjoint ideals have no edges between them. Restriction to the two parts
and pointwise addition are inverse bijections in each total weight. -/
theorem disjoint_union (σ : V → V → Bool) (hA : Ideal E A) (hB : Ideal E B)
    (hd : Disjoint A B) : F E σ (A ∪ B) = F E σ A * F E σ B := by
  apply PowerSeries.ext
  intro N
  rw [pairs_coeff, F, PowerSeries.coeff_mk]
  apply congrArg (fun n : ℕ => (n : ℂ))
  apply Finset.card_bij' (fun z _ => (cut A z, cut B z)) (fun p _ => p.1 + p.2)
  · intro z hz
    obtain ⟨hf, hs⟩ := mem_labels.mp hz
    rw [mem_pairs]
    refine ⟨fits_cut Finset.subset_union_left hf, fits_cut Finset.subset_union_right hf, ?_⟩
    rw [← Finset.sum_add_distrib]
    change ∑ i, (cut A z + cut B z) i = N
    rw [add_cut hd hf, hs]
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv,hs⟩ := mem_pairs.mp hp
    exact mem_labels.mpr ⟨fits_add hA hB hd hu hv, by simp only [Pi.add_apply,
      Finset.sum_add_distrib, hs]⟩
  · intro z hz
    exact add_cut hd (mem_labels.mp hz).1
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv,_⟩ := mem_pairs.mp hp
    exact Prod.ext (cut_add hd hu hv) (by rw [add_comm u v]; exact cut_add hd.symm hv hu)

theorem split (σ : V → V → Bool) (hI : Ideal E I) (hn : ¬ Connected E I) :
    ∃ A B : Finset V, A ⊂ I ∧ B ⊂ I ∧ Ideal E A ∧ Ideal E B ∧
      F E σ I = F E σ A * F E σ B := by
  unfold Connected at hn
  push Not at hn
  obtain ⟨P, hp, i, hi, j, hj, hpi, hpj⟩ := hn
  have hA : Ideal E (I.filter P) := by
    intro a b he hb
    obtain ⟨hb,hpb⟩ := Finset.mem_filter.mp hb
    have ha := hI a b he hb
    exact Finset.mem_filter.mpr ⟨ha, (hp a b he ha hb).mpr hpb⟩
  have hB : Ideal E (I.filter fun a => ¬ P a) := by
    intro a b he hb
    obtain ⟨hb,hpb⟩ := Finset.mem_filter.mp hb
    have ha := hI a b he hb
    exact Finset.mem_filter.mpr ⟨ha, fun h => hpb ((hp a b he ha hb).mp h)⟩
  refine ⟨_, _, Finset.filter_ssubset.mpr ⟨j,hj,hpj⟩,
    Finset.filter_ssubset.mpr ⟨i,hi,not_not.mpr hpi⟩, hA, hB, ?_⟩
  rw [← disjoint_union σ hA hB (Finset.disjoint_filter_filter_not ..),
    Finset.filter_union_filter_not_eq]

end PathPeriods.IdealProduct
