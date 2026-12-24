module
public import PathPeriods.TorsionAverage

@[expose] public section
noncomputable section
namespace PathPeriods.TorsionRelation
open Finset Polynomial TorsionAverage

variable {ι : Type*} (s : Finset ι) (w : ι → ℤ) (x : ι → ℂ) {D : ℕ} [NeZero D]

def budget := (∑ i ∈ s, (w i).natAbs) + 1

theorem conjugates (hD : ∀ i, x i ^ D = 1) (h : ∑ i ∈ s, (w i : ℂ) * x i = 0)
    (u : (ZMod D)ˣ) : ∑ i ∈ s, (w i : ℂ) * x i ^ (u : ZMod D).val = 0 := by
  have hz := Complex.isPrimitiveRoot_exp D (NeZero.ne _)
  choose e _ he using fun i => hz.eq_pow_of_pow_eq_one (hD i)
  have ha := IntegerTest.conjugate_iff s w e (NeZero.pos D) 0 hz
    (hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))
  apply Eq.trans _ (ha.mp (by simpa [IntegerTest.atRoot,he] using h))
  unfold IntegerTest.atRoot
  refine sum_congr rfl fun i _ => ?_
  rw [pow_right_comm _ _ (e i),he]
  simp

theorem relation [DecidableEq ι] (hD : ∀ i, x i ^ D = 1)
    (h : ∑ i ∈ s, (w i : ℂ) * x i = 0) {j : ι} (hj : j ∈ s) (hw : w j ≠ 0) :
    ∃ i ∈ s, i ≠ j ∧ orderOf (x i / x j) ≤ 2 * budget s w ^ 2 := by
  let r := fun i => x i / x j
  have hr (i : ι) : r i ^ D = 1 := by simp [r,div_pow,hD]
  have he : ∑ i ∈ s, (w i : ℂ) * orbit D (r i) = 0 := by
    simp only [orbit,Finset.mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun u _ => ?_
    simp only [r,div_eq_mul_inv,mul_pow, ← mul_assoc]
    rw [← Finset.sum_mul,conjugates s w x hD h u,zero_mul]
  have hn : x j ≠ 0 := by
    intro hz
    simpa [hz,zero_pow (NeZero.ne D)] using hD j
  have hj' : r j = 1 := div_self hn
  rw [← add_sum_erase _ _ hj, hj',add_eq_zero_iff_eq_neg] at he
  let M : ℝ := Fintype.card (ZMod D)ˣ
  have hp : 0 < M := by unfold M; exact_mod_cast Fintype.card_pos
  have hleft : M ≤ ‖∑ i ∈ s.erase j, (w i : ℂ) * orbit D (r i)‖ := by
    rw [← norm_neg,← he,norm_mul, Complex.norm_intCast]
    have hb : 1 ≤ |(w j : ℝ)| := by exact_mod_cast Int.one_le_abs hw
    have hh : ‖orbit D 1‖ = M := by simp [orbit,M]
    rw [hh]
    exact le_mul_of_one_le_left hp.le hb
  by_contra! hbad
  let B : ℝ := ↑(budget s w)
  have hb : 0 < B := by unfold B budget; positivity
  have hup (i : ι) (hi : i ∈ s.erase j) : B * ‖orbit D (r i)‖ ≤ M := by
    obtain ⟨hij,his⟩ := mem_erase.mp hi
    by_contra! hgt
    exact (hbad i his hij).not_ge (order_bound (hr i) (budget s w) hgt.le)
  have ht : (∑ i ∈ s.erase j, |(w i : ℝ)|) < B := by
    have hcast (i : ι) : ((w i).natAbs : ℝ) = |(w i : ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    simp only [B,budget,Nat.cast_add,Nat.cast_sum,Nat.cast_one,hcast]
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (erase_subset j s)
      (fun i _ _ => abs_nonneg _)) (lt_add_one _)
  apply (lt_irrefl (B*M))
  calc
    _ ≤ B * ‖∑ i ∈ s.erase j, (w i : ℂ) * orbit D (r i)‖ :=
      mul_le_mul_of_nonneg_left hleft hb.le
    _ ≤ B * ∑ i ∈ s.erase j, ‖(w i : ℂ) * orbit D (r i)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hb.le
    _ ≤ (∑ i ∈ s.erase j, |(w i : ℝ)|) * M := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul,Complex.norm_intCast,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hup i hi) (abs_nonneg _)
    _ < B * M := (mul_lt_mul_of_pos_right ht hp)
end PathPeriods.TorsionRelation
