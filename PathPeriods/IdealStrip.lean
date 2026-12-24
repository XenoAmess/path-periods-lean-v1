module

public import PathPeriods.IdealCount

@[expose] public section
noncomputable section

namespace PathPeriods.IdealStrip

open scoped Classical
open IdealCount Geometry

variable {V : Type} {E : V → V → Prop} {σ : V → V → Bool} {I J : Finset V}

def peel (x : V → ℕ) (i : V) := x i - 1

def lift (J : Finset V) (y : V → ℕ) (i : V) := y i + if i ∈ J then 1 else 0

theorem lift_fits (hJI : J ⊆ I) (hJ : allowed E σ I J)
    {y : V → ℕ} (hy : Fits E σ J y) : Fits E σ I (lift J y) := by
  constructor
  · intro i hi
    have h : i ∉ J := fun h => hi (hJI h)
    simp [lift, h, hy.1 i h]
  intro i j he hi hj
  by_cases hj' : j ∈ J
  · have hi' := hJ.1 i j he hj'
    have h := hy.2 i j he hi' hj'
    simp only [lift, ite_eq_left hi', ite_eq_left hj']
    omega
  simp only [lift, hy.1 j hj', ite_eq_right hj']
  cases hs : σ i j with
  | false => simp
  | true => simp [hJ.2 i j he hi hj hs]

theorem peel_lift {y : V → ℕ} (hy : Fits E σ J y) : peel (lift J y) = y := by
  funext i
  by_cases hi : i ∈ J
  · simp [peel, lift, hi]
  · simp [peel, lift, hi, hy.1 i hi]

variable [Fintype V]

def pos (x : V → ℕ) : Finset V := Finset.univ.filter fun i => 0 < x i

theorem mem_pos {x : V → ℕ} {i : V} : i ∈ pos x ↔ 0 < x i := by
  simp [pos]

theorem pos_lift {y : V → ℕ} (hy : Fits E σ J y) : pos (lift J y) = J := by
  ext i
  by_cases hi : i ∈ J
  · simp [mem_pos, lift, hi]
  · simp [mem_pos, lift, hi, hy.1 i hi]

theorem lift_peel (x : V → ℕ) : lift (pos x) (peel x) = x := by
  funext i
  simp only [lift, peel, mem_pos]
  split <;> omega

theorem sum_lift (J : Finset V) (y : V → ℕ) :
    (∑ i, lift J y i) = (∑ i, y i) + J.card := by
  simp only [lift, Finset.sum_add_distrib,
    ← Finset.card_eq_sum_ite (Finset.subset_univ J)]

theorem pos_mem (hI : Ideal E I) {x : V → ℕ} (hx : Fits E σ I x) :
    pos x ∈ I.powerset.filter (allowed E σ I) := by
  have hsub : pos x ⊆ I := by
    intro i hi
    by_contra hout
    exact (mem_pos.mp hi).ne' (hx.1 i hout)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_, ?_⟩
  · intro i j he hj
    have h := hx.2 i j he (hI i j he (hsub hj)) (hsub hj)
    exact mem_pos.mpr ((mem_pos.mp hj).trans_le ((Nat.le_add_right _ _).trans h))
  · intro i j he hi hj hs
    have h := hx.2 i j he hi hj
    rw [hs, Bool.toNat_true] at h
    exact mem_pos.mpr (by omega)

theorem peel_fits {x : V → ℕ} (hx : Fits E σ I x) (hJI : J ⊆ I) (hp : pos x = J) :
    Fits E σ J (peel x) := by
  subst J
  constructor
  · intro i hi
    rw [mem_pos] at hi
    unfold peel
    omega
  · intro i j he hi hj
    have h := hx.2 i j he (hJI hi) (hJI hj)
    have := mem_pos.mp hj
    unfold peel
    omega

theorem fiber_coeff (hJI : J ⊆ I) (hJ : allowed E σ I J) (N : ℕ) :
    (((labels E σ I N).filter (fun x => pos x = J)).card : ℂ) =
      PowerSeries.coeff N (PowerSeries.X ^ J.card * F E σ J) := by
  have wt (x : V → ℕ) (hx : x ∈ labels E σ I N) (hp : pos x = J) :
      (∑ i, peel x i) + J.card = N := by
    rw [← sum_lift, ← hp, lift_peel, (mem_labels.mp hx).2]
  rw [PowerSeries.coeff_X_pow_mul', F, PowerSeries.coeff_mk]
  split
  · congr 1
    refine Finset.card_bij' (fun x _ => peel x) (fun y _ => lift J y) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
      exact mem_labels.mpr ⟨peel_fits (mem_labels.mp hx).1 hJI hp,
        Nat.eq_sub_of_add_eq (wt x hx hp)⟩
    · intro y hy
      obtain ⟨hf, hw⟩ := mem_labels.mp hy
      refine Finset.mem_filter.mpr ⟨mem_labels.mpr ⟨lift_fits hJI hJ hf, ?_⟩, pos_lift hf⟩
      rw [sum_lift, hw]
      omega
    · intro x hx
      rw [← (Finset.mem_filter.mp hx).2, lift_peel]
    · exact fun y hy => peel_lift (mem_labels.mp hy).1
  · have hempty : (labels E σ I N).filter (fun x => pos x = J) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
      have := wt x hx hp
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- Partition all labels by their positive support and remove its first layer. -/
theorem by_support (σ : V → V → Bool) (hI : Ideal E I) :
    F E σ I = ∑ J ∈ I.powerset.filter (allowed E σ I), PowerSeries.X ^ J.card * F E σ J := by
  apply PowerSeries.ext
  intro N
  have hm : (labels E σ I N : Set (V → ℕ)).MapsTo pos
      (I.powerset.filter (allowed E σ I)) :=
    fun _ hx => pos_mem hI (mem_labels.mp hx).1
  rw [map_sum, F, PowerSeries.coeff_mk, Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨hsub, ha⟩ := Finset.mem_filter.mp hJ
  exact fiber_coeff (Finset.mem_powerset.mp hsub) ha N

/-- Removing the full support gives a recurrence on proper ideals, even for I = ∅. -/
theorem strip (σ : V → V → Bool) (hI : Ideal E I) :
    F E σ I * (1 - PowerSeries.X ^ I.card) =
      ∑ J ∈ subs E σ I, PowerSeries.X ^ J.card * F E σ J := by
  have hi : I ∈ I.powerset.filter (allowed E σ I) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl I), hI,
      fun _ _ _ hi _ _ => hi⟩
  rw [mul_sub, mul_one, sub_eq_iff_eq_add, mul_comm (F E σ I), subs, Finset.filter_erase,
    Finset.sum_erase_add _ _ hi]
  exact by_support σ hI

end PathPeriods.IdealStrip
