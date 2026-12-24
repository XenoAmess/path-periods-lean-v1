module

public import PathPeriods.WordGeometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

@[expose] public section
noncomputable section

namespace PathPeriods.WordDimension

open Geometry Reverse Module

/-- Directions of the unit slice are differences of equally weighted labels. -/
def slice (s : List Bool) : Set (V s → ℝ) := {x | Slice (edge s) x}

def total (s : List Bool) : (V s → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ i, y i
  map_add' := by intro x y; simp [Finset.sum_add_distrib]
  map_smul' := by intro r y; simp [Finset.mul_sum]

private def walk (s : List Bool) (b : ℝ) : ℕ → ℝ
  | 0 => (s.length+1 : ℝ) * b
  | i+1 => if s[i]? = some true then walk s b i - b else walk s b i + b

private theorem lower (s : List Bool) {b : ℝ} (hb : 0 ≤ b) (i : V s) :
    b ≤ walk s b i.val := by
  have h (k : ℕ) : (s.length+1 : ℝ)*b - k*b ≤ walk s b k := by
    induction k with
    | zero => simp [walk]
    | succ k ih =>
      rw [walk, Nat.cast_succ]
      split <;> linarith
  have hi : (i.val : ℝ) ≤ s.length := Nat.cast_le.mpr (by omega)
  linarith [h i.val, mul_le_mul_of_nonneg_right hi hb]

private theorem gap {s : List Bool} (b : ℝ) {i j : V s} (he : edge s i j) :
    walk s b i.val = walk s b j.val + b := by
  rcases he with ⟨h,hs⟩ | ⟨h,hs⟩
  · rw [← h, walk, ite_eq_left hs, sub_add_cancel]
  · rw [← h, walk, ite_eq_right (by rw [hs]; decide)]

/-- Accommodate any displacement by taking sufficiently large strict steps. -/
private theorem translate (s : List Bool) (v : V s → ℝ) :
    ∃ x : V s → ℝ, Cone (edge s) x ∧ Cone (edge s) (x+v) ∧ 0 < ∑ i, x i := by
  let B := ∑ i, |v i|
  have hb : 0 ≤ B := Finset.sum_nonneg (fun i _ => abs_nonneg (v i))
  have hi (i : V s) : |v i| ≤ B :=
    Finset.single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  let b := 2*B+1
  let x : V s → ℝ := fun i => walk s b i.val
  have hx (i : V s) : 2*B+1 ≤ x i := lower s (b := b) (by unfold b; linarith) i
  have hg (i j : V s) (he : edge s i j) : x i = x j + (2*B+1) := gap b he
  refine ⟨x, ⟨fun i => by linarith [hx i], fun i j e => by linarith [hg i j e]⟩, ⟨?_,?_⟩,?_⟩
  · intro i
    rw [Pi.add_apply]
    linarith [hx i, hi i, neg_le_abs (v i)]
  · intro i j e
    rw [Pi.add_apply, Pi.add_apply]
    linarith [hg i j e, hi i, hi j, neg_le_abs (v i), le_abs_self (v j)]
  · exact Finset.sum_pos (fun i _ => by linarith [hx i]) Finset.univ_nonempty

theorem direction (s : List Bool) :
    vectorSpan ℝ (slice s) = LinearMap.ker (total s) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    intro v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_vsub.mp hv
    rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub]
    exact sub_eq_zero.mpr (hx.2.trans hy.2.symm)
  · intro v hv
    have hsum : ∑ i, v i = 0 := LinearMap.mem_ker.mp hv
    obtain ⟨x,hx,hy,hpos⟩ := translate s v
    have he : ∑ i, (x+v) i = ∑ i, x i := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hsum, add_zero]
    have hy' := rescale hy (he.symm ▸ hpos)
    rw [he] at hy'
    have hm := vsub_mem_vectorSpan ℝ (s := slice s) hy' (rescale hx hpos)
    rw [vsub_eq_sub] at hm
    convert (vectorSpan ℝ (slice s)).smul_mem (∑ i, x i) hm using 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply,
      mul_sub, mul_div_cancel₀ _ hpos.ne']
    ring

theorem dimension (s : List Bool) :
    finrank ℝ (vectorSpan ℝ (slice s)) = s.length := by
  have hr : LinearMap.range (total s) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro r
    refine ⟨fun i => if i = (0 : V s) then r else 0, ?_⟩
    change (∑ i : V s, if i = (0 : V s) then r else 0) = r
    simp
  have h := (total s).finrank_range_add_finrank_ker
  rw [hr,finrank_top,finrank_self,finrank_pi, Fintype.card_fin] at h
  rw [direction]
  omega

end PathPeriods.WordDimension
