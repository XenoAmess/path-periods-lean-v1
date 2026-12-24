module

public import PathPeriods.Reverse
public import PathPeriods.SingleGaussian

@[expose] public section

namespace PathPeriods.ThreeBox

open Polynomial Fibres SingleGaussian
open scoped Classical
noncomputable section

/-- Partitions in an M by c rectangle, padded with zeros to length c. -/
def tails : ℕ → ℕ → Finset (List ℕ)
  | 0, c => {List.replicate c 0}
  | _+1, 0 => {[]}
  | M+1, c+1 =>
      tails M (c+1) ∪ (tails (M+1) c).image (List.cons (M+1))

theorem mem_tails {M c : ℕ} {ys : List ℕ} : ys ∈ tails M c ↔ Box M c ys := by
  induction M generalizing c ys with
  | zero =>
    induction c generalizing ys with
    | zero => cases ys <;> simp [tails, Box, Fits]
    | succ c ih =>
      cases ys with
      | nil => simp [tails, Box, List.replicate_succ, Fits]
      | cons y ys =>
        rw [tails, Finset.mem_singleton, List.replicate_succ, List.cons.injEq, box_succ]
        specialize ih (ys := ys)
        rw [tails, Finset.mem_singleton] at ih
        rw [ih, Nat.le_zero]
        exact and_congr_right fun he => by rw [he]
  | succ M ih =>
    induction c generalizing ys with
    | zero => cases ys <;> simp [tails, Box, Fits]
    | succ c ih' =>
      rw [tails, Finset.mem_union, ih, Finset.mem_image]
      cases ys with
      | nil => simp [Box, List.replicate_succ, Fits]
      | cons y ys =>
        rw [box_succ, box_succ]
        constructor
        · rintro (⟨hy,hb⟩|⟨zs,hz,he⟩)
          · exact ⟨Nat.le_succ_of_le hy,hb⟩
          · obtain ⟨rfl,rfl⟩ := List.cons.inj he
            exact ⟨le_rfl,ih'.mp hz⟩
        · rintro ⟨hy,hb⟩
          rcases hy.eq_or_lt with rfl | hlt
          · exact Or.inr ⟨ys,ih'.mpr hb,rfl⟩
          · exact Or.inl ⟨Nat.le_of_lt_succ hlt,hb⟩

/-- Pascal's two summands distinguish whether the first part is maximal. -/
theorem G_eq_tails (M c : ℕ) :
    G M c = ∑ ys ∈ tails M c, (X : ℂ[X]) ^ ys.sum := by
  induction M generalizing c with
  | zero => simp [G_zero_left, tails, List.sum_replicate]
  | succ M ih =>
    induction c with
    | zero => simp [G_zero_right, tails]
    | succ c ih' =>
      have hd : Disjoint (tails M (c+1)) ((tails (M+1) c).image (List.cons (M+1))) := by
        rw [Finset.disjoint_left]
        intro ys h h'
        obtain ⟨zs,_,rfl⟩ := Finset.mem_image.mp h'
        exact (Nat.not_succ_le_self M) (box_succ.mp (mem_tails.mp h)).1
      rw [pascal, ih, ih', tails, Finset.sum_union hd, Finset.sum_image
        (fun _ _ _ _ h => (List.cons.inj h).2), Finset.mul_sum]
      simp only [List.sum_cons, pow_add]

/-- Cut off each of the free parameters at N. The tail is kept in full. -/
def finite (a b c N : ℕ) : ℂ[X] :=
  ∑ t ∈ Finset.range (N+1), ∑ ds ∈ Count.box N a, ∑ es ∈ Count.box N b,
    X^(inc 1 ds + (a+b+1)*t + dec es) * G (t+es.sum) c

private abbrev Index := Σ _ : ℕ, Σ _ : List ℕ, Σ _ : List ℕ, List ℕ

private def indices (a b c N : ℕ) : Finset Index :=
  (Finset.range (N+1)).sigma fun t => (Count.box N a).sigma fun _ =>
    (Count.box N b).sigma fun es => tails (t+es.sum) c

private def param (x : Index) : Data := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩

private theorem param_injective : Function.Injective param := by
  rintro ⟨t,ds,es,ys⟩ ⟨t',ds',es',ys'⟩ he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Data.mk.inj he
  rfl

private theorem finite_eq_sum (a b c N : ℕ) :
    finite a b c N = ∑ x ∈ indices a b c N, (X : ℂ[X])^(param x).weight := by
  simp only [finite, indices, Finset.sum_sigma, param, Data.weight]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ds hd =>
    Finset.sum_congr rfl fun es he => ?_
  rw [(Count.mem_box.mp hd).1, (Count.mem_box.mp he).1, G_eq_tails, Finset.mul_sum]
  simp only [pow_add]

private theorem sum_le_dec (es : List ℕ) : es.sum ≤ dec es := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [List.sum_cons, dec, Nat.succ_mul]
    omega

/-- Every parameter of a fibre of weight at most N survives the truncation. -/
private theorem mem_weight {a b c N i : ℕ} (hi : i ≤ N) (x : Index) :
    x ∈ (indices a b c N).filter (fun z => i = (param z).weight) ↔
      (param x).valid a b c i := by
  rcases x with ⟨t,ds,es,ys⟩
  rw [Finset.mem_filter, indices, Finset.mem_sigma, Finset.mem_sigma, Finset.mem_sigma]
  simp only [Finset.mem_range, Count.mem_box, mem_tails, param, Data.valid]
  constructor
  · rintro ⟨⟨_,⟨ha,_⟩,⟨hb,_⟩,hc⟩,hw⟩
    exact ⟨ha,hb,hc,hw.symm⟩
  · rintro ⟨ha,hb,hc,hw⟩
    refine ⟨⟨?_,⟨ha,?_⟩,⟨hb,?_⟩,hc⟩,hw.symm⟩
    · simp only [Data.weight, Nat.succ_mul] at hw
      omega
    · intro d hd
      have := List.le_sum_of_mem hd
      simp only [Data.weight, inc_succ 0 ds] at hw
      omega
    · intro e he
      have := (List.le_sum_of_mem he).trans (sum_le_dec es)
      simp only [Data.weight] at hw
      omega

/-- All coefficients through N agree with the original path counts. -/
theorem coeff_finite (a b c N i : ℕ) (hi : i ≤ N) :
    (finite a b c N).coeff i = Reverse.counts (word a b c) i := by
  rw [finite_eq_sum, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, Reverse.counts]
  apply congrArg (fun m : ℕ => (m : ℂ))
  obtain ⟨hs,hb⟩ := fibre_bijection a b c i
  apply Finset.card_bij (fun x _ => (param x).read)
  · intro x hx
    exact Reverse.mem_labels.mpr (hs _ ((mem_weight hi x).mp hx))
  · intro x hx y hy he
    exact param_injective (data_injective ((mem_weight hi x).mp hx)
      ((mem_weight hi y).mp hy) he)
  · intro xs hxs
    obtain ⟨p,hp,he,_⟩ := hb xs (Reverse.mem_labels.mp hxs)
    exact ⟨⟨p.t,p.left,p.mid,p.last⟩,(mem_weight hi _).mpr hp,he⟩

end

end PathPeriods.ThreeBox
