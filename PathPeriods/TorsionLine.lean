module
public import PathPeriods.TorsionCoordinates

@[expose] public section
noncomputable section
namespace PathPeriods.WordTorsion
open Polynomial Word

/-- A zero away from vertical components and integral monomial graphs. -/
def residual (w : W) (x y : ℂ) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ value w x y = 0 ∧
  ¬ (∀ u : ℂ, u ≠ 0 → value w x u = 0) ∧
  ¬ ∃ k : ℤ, y = x ^ k ∧ ∀ u : ℂ, u ≠ 0 → value w u (u ^ k) = 0

theorem fibre (w : W) (x : ℂ) : {y | residual w x y}.Finite := by
  let p := (WordSub.neg 0 w).map (evalRingHom x)
  refine p.roots.finite_toSet.subset ?_
  intro y hy
  obtain ⟨hx,_,he,hn,_⟩ := hy
  have hp : p ≠ 0 := by
    intro h
    apply hn
    intro u _
    have hz : clear w x u = 0 := by change p.eval u = 0; rw [h,eval_zero]
    rw [factor _ hx] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero i hx)
  apply (mem_roots hp).mpr
  change clear w x y = 0
  rw [factor _ hx,he,mul_zero]

theorem roots {f : ℂ → ℂ} {ι : Type*} (s : Finset ι) (a : ι → ℂ) (e : ι → ℤ)
    (hf : ∀ t : ℂ, t ≠ 0 → f t = ∑ i ∈ s, a i * t ^ e i)
    (hn : ¬ ∀ t : ℂ, t ≠ 0 → f t = 0) : {t | t ≠ 0 ∧ f t = 0}.Finite := by
  let n := s.sup fun i => (e i).natAbs
  let p := ∑ i ∈ s, C (a i) * X ^ (e i + n).toNat
  have hp (t : ℂ) (ht : t ≠ 0) : p.eval t = f t * t ^ n := by
    rw [hf t ht,Finset.sum_mul]
    unfold p
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : (e i).natAbs ≤ n := Finset.le_sup (f := fun i => (e i).natAbs) hi
    rw [eval_mul,eval_C,eval_X_pow,← zpow_natCast,Int.toNat_of_nonneg (by omega),
      zpow_add₀ ht,zpow_natCast,mul_assoc]
  have hne : p ≠ 0 := by
    intro h
    apply hn
    intro t ht
    exact (mul_eq_zero.mp ((hp t ht).symm.trans (by rw [h,eval_zero]))).resolve_right
      (pow_ne_zero _ ht)
  refine p.roots.finite_toSet.subset ?_
  rintro t ⟨ht,he⟩
  exact (mem_roots hne).mpr (by rw [IsRoot,hp t ht,he,zero_mul])

theorem root_param {x : ℂ} (hx : x ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ t : ℂ, t ≠ 0 ∧ t^n = x := by
  refine ⟨Complex.exp (Complex.log x / n),Complex.exp_ne_zero _,?_⟩
  have hp : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Complex.exp_natCast_mul,mul_div_cancel₀ _ hp,Complex.exp_log hx]

theorem graph (b : Bool) (v : W) {n : ℕ} (hn : 0 < n) (k : ℤ)
    {η : ℂ}
    (h : ∀ t : ℂ, t ≠ 0 → value ((false,b)::v) (t^n) (η * t^k) = 0) :
    η = 1 ∧ ∃ j : ℤ, k = n*j ∧
      ∀ u : ℂ, u ≠ 0 → value ((false,b)::v) u (u^j) = 0 := by
  have hy (t : ℂ) (ht : t ≠ 0) (he : t^n = 1) : η * t^k = 1 := by
    apply at_one b v
    rw [← he,factor _ (pow_ne_zero _ ht),h t ht,mul_zero]
  have h1 : η = 1 := by simpa using hy 1 one_ne_zero (one_pow _)
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨j,hj⟩ := (hz.zpow_eq_one_iff_dvd k).mp
    (by simpa [h1] using hy _ (hz.ne_zero hn.ne') hz.pow_eq_one)
  refine ⟨h1,j,hj,?_⟩
  intro u hu
  obtain ⟨t,ht,rfl⟩ := root_param hu hn
  simpa only [h1,one_mul,hj,zpow_mul,zpow_natCast] using h t ht

theorem along (b : Bool) (v : W) {n : ℕ} (hn : 0 < n) (k : ℤ)
    {η : ℂ} :
    {t : ℂ | t ≠ 0 ∧ residual ((false,b)::v) (t^n) (η*t^k)}.Finite := by
  let w : W := (false,b)::v
  let f := fun t : ℂ => value w (t^n) (η*t^k)
  by_cases h : ∀ t : ℂ, t ≠ 0 → f t = 0
  · obtain ⟨h1,j,hj,he⟩ := graph b v hn k h
    refine Set.finite_empty.subset ?_
    rintro t ⟨_,_,_,_,_,hg⟩
    exact (hg ⟨j,by rw [h1,one_mul,hj,zpow_mul,zpow_natCast],he⟩).elim
  · apply (roots (support w) (fun i => (coeff w i : ℂ) * η^i.1)
        (fun i => (n:ℤ) * xp w i + k * i.1) ?_ h).subset
    · exact fun t ht => ⟨ht.1,ht.2.2.2.1⟩
    intro t ht
    unfold f
    rw [expand w (pow_ne_zero _ ht)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [term,zpow_add₀ ht,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,mul_pow]
    ring

end PathPeriods.WordTorsion
