module

public import PathPeriods.TiedWeight

@[expose] public section
noncomputable section

namespace PathPeriods.TiedSlice

open TiedWeight Geometry
open scoped Classical

variable {V : Type} [Fintype V] {R : V → V → Prop} {σ : V → V → Bool}
    {T : Finset (V × V)} {x y z : V → ℝ}

theorem slice (hT : T ∈ (strict R σ).powerset) :
    Slice (close R T) x ↔ Slice R x ∧ tie x T := by
  constructor
  · rintro ⟨⟨hx,hf⟩,hs⟩
    exact ⟨⟨⟨hx,fun i j h => hf i j (.inl h)⟩,hs⟩,fun e he =>
      le_antisymm (hf _ _ (.inr he)) (hf _ _ (.inl (chosen hT he).1))⟩
  · rintro ⟨⟨⟨hx,hf⟩,hs⟩,ht⟩
    exact ⟨⟨hx,fun i j h => h.elim (hf i j) (fun h' => (ht (j,i) h').le)⟩,hs⟩

theorem constant [Nonempty V] (R : V → V → Prop) :
    Slice R (fun _ => (Fintype.card V : ℝ)⁻¹) := by
  refine ⟨⟨fun i => by positivity,fun _ _ _ => le_rfl⟩,?_⟩
  have hp : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [hp]

theorem face (hT : T ∈ (strict R σ).powerset) (hx : Slice (close R T) x)
    (hy : Slice R y) (hz : Slice R z) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : ∀ i, x i = a*y i+b*z i) : Slice (close R T) y ∧ Slice (close R T) z := by
  have hh (e : V × V) (h : e ∈ T) : y e.1 = y e.2 ∧ z e.1 = z e.2 := by
    have hr := (chosen hT h).1
    have h1 := hy.1.2 _ _ hr
    have h2 := hz.1.2 _ _ hr
    have ht := ((slice hT).mp hx).2 e h
    rw [he,he] at ht
    have hm := mul_le_mul_of_nonneg_left h1 ha.le
    have hn := mul_le_mul_of_nonneg_left h2 hb.le
    exact ⟨mul_left_cancel₀ ha.ne' (by linarith),mul_left_cancel₀ hb.ne' (by linarith)⟩
  exact ⟨(slice hT).mpr ⟨hy,fun e h => (hh e h).1⟩,
    (slice hT).mpr ⟨hz,fun e h => (hh e h).2⟩⟩

theorem vertex (hT : T ∈ (strict R σ).powerset) (hx : Vertex (close R T) x) :
    Vertex R x := by
  refine ⟨((slice hT).mp hx.1).1,?_⟩
  intro y z a b hy hz ha hb hab he
  obtain ⟨hy',hz'⟩ := face hT hx.1 hy hz ha hb he
  exact hx.2 y z a b hy' hz' ha hb hab he

/-- A weight-N weak labelling is a point of the dilation of the
weight-one slice. At zero use the constant point as the witness. -/
theorem dilate [Nonempty V] (R : V → V → Prop) (N : ℕ) (y : V → ℝ) :
    (Cone R y ∧ (∑ i, y i) = (N : ℝ)) ↔
    ∃ u, Slice R u ∧ ∀ i, y i = (N : ℝ)*u i := by
  constructor
  · rintro ⟨hy,hs⟩
    cases N with
    | zero =>
      refine ⟨_,constant R,fun i => ?_⟩
      have hh := Finset.single_le_sum (f:=y) (fun j _ => hy.1 j) (Finset.mem_univ i)
      rw [hs,Nat.cast_zero] at hh
      rw [Nat.cast_zero,zero_mul]
      exact le_antisymm hh (hy.1 i)
    | succ N =>
      have hp : 0 < ∑ i, y i := by rw [hs]; positivity
      refine ⟨_,rescale hy hp,fun i => ?_⟩
      rw [← hs,mul_div_cancel₀ _ hp.ne']
  · rintro ⟨u,⟨⟨hu,ho⟩,hs⟩,he⟩
    unfold Cone
    simp_rw [he]
    exact ⟨⟨fun i => mul_nonneg (Nat.cast_nonneg _) (hu i),
      fun i j hij => mul_le_mul_of_nonneg_left (ho i j hij) (Nat.cast_nonneg _)⟩,
      by rw [← Finset.mul_sum,hs,mul_one]⟩

theorem lattice [Nonempty V] (R : V → V → Prop) (N : ℕ) (p : V → ℕ) :
    p ∈ IdealCount.labels R weak Finset.univ N ↔
    ∃ u, Slice R u ∧ ∀ i, (p i : ℝ) = (N : ℝ)*u i := by
  rw [← dilate,IdealCount.mem_labels]
  simp [IdealCount.Fits,weak,Cone,← Nat.cast_sum]

end PathPeriods.TiedSlice
