module
public import PathPeriods.TorsionLine

@[expose] public section
noncomputable section
namespace PathPeriods.WordTorsion
open Polynomial Word WordArray

theorem power_curve (b : Bool) (v : W) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    {p : ℂ × ℂ | residual ((false,b)::v) p.1 p.2 ∧ p.2^n = p.1^k}.Finite := by
  let F (η : ℂ) := (fun t : ℂ => (t^n,η*t^k)) ''
    {t : ℂ | t ≠ 0 ∧ residual ((false,b)::v) (t^n) (η*t^k)}
  have hF (η : ℂ) : (F η).Finite := (along b v hn k).image _
  apply ((nthRootsFinset n (1:ℂ)).finite_toSet.biUnion
    (t := F) (fun η _ => hF η)).subset
  rintro ⟨x,y⟩ ⟨hr,he⟩
  change y^n = x^k at he
  obtain ⟨t,ht,htx⟩ := root_param (show x ≠ 0 from hr.1) hn
  have hne := zpow_ne_zero k ht
  have hm : y / t^k ∈ nthRootsFinset n (1:ℂ) := by
    apply (mem_nthRootsFinset hn 1).mpr
    rw [div_pow,he,← htx,← zpow_natCast,← zpow_mul,← zpow_natCast,← zpow_mul,
      mul_comm,div_self (zpow_ne_zero _ ht)]
  refine Set.mem_iUnion₂.mpr ⟨_,hm,t,⟨ht,?_⟩,?_⟩
  · rw [div_mul_cancel₀ _ hne,htx]
    exact hr
  · simp only [div_mul_cancel₀ _ hne,htx]

theorem vertical_curve (w : W) {i : ℤ} (hi : i ≠ 0) :
    {p : ℂ × ℂ | residual w p.1 p.2 ∧ p.1^i = 1}.Finite := by
  let F (x : ℂ) := (fun y => (x,y)) '' {y | residual w x y}
  have hF (x : ℂ) : (F x).Finite := (fibre w x).image _
  apply ((nthRootsFinset i.natAbs (1:ℂ)).finite_toSet.biUnion
    (t := F) (fun x _ => hF x)).subset
  rintro ⟨x,y⟩ ⟨hr,he⟩
  change x^i = 1 at he
  refine Set.mem_iUnion₂.mpr ⟨x,?_,y,hr,rfl⟩
  apply (mem_nthRootsFinset (Int.natAbs_pos.mpr hi) 1).mpr
  rw [← zpow_natCast,Int.natCast_natAbs]
  rcases le_total 0 i with h|h
  · rw [abs_of_nonneg h,he]
  · rw [abs_of_nonpos h,zpow_neg,he,inv_one]

theorem binomial_curve (b : Bool) (v : W) (i j : ℤ) (h : i ≠ 0 ∨ j ≠ 0) :
    {p : ℂ × ℂ | residual ((false,b)::v) p.1 p.2 ∧ p.1^i*p.2^j = 1}.Finite := by
  rcases lt_trichotomy j 0 with hj|rfl|hj
  · refine (power_curve b v (Int.natAbs_pos.mpr hj.ne) i).subset ?_
    rintro ⟨x,y⟩ ⟨hr,he⟩
    change x^i*y^j = 1 at he
    refine ⟨hr,?_⟩
    change y^j.natAbs = x^i
    rw [← zpow_natCast,Int.natCast_natAbs,abs_of_neg hj,zpow_neg]
    exact (eq_inv_of_mul_eq_one_left he).symm
  · apply (vertical_curve ((false,b)::v) (h.resolve_right (by simp))).subset
    exact fun p hp => ⟨hp.1,by simpa using hp.2⟩
  · refine (power_curve b v (Int.natAbs_pos.mpr hj.ne') (-i)).subset ?_
    rintro ⟨x,y⟩ ⟨hr,he⟩
    change x^i*y^j = 1 at he
    refine ⟨hr,?_⟩
    change y^j.natAbs = x^(-i)
    rw [← zpow_natCast,Int.natCast_natAbs,abs_of_pos hj,zpow_neg]
    exact eq_inv_of_mul_eq_one_right he

/-- The torsion points in the complement of the vertical and monomial components. -/
def points (w : W) : Set (ℂ × ℂ) :=
  {p | residual w p.1 p.2 ∧ (∃ d : ℕ, 0 < d ∧ p.1^d = 1) ∧
    ∃ e : ℕ, 0 < e ∧ p.2^e = 1}

theorem pair (w : W) {p : ℂ × ℂ} (h : p ∈ points w) {j : Index}
    (hj : j ∈ support w) :
    ∃ i ∈ support w, i ≠ j ∧ ∃ k ∈ Finset.Icc (1:ℕ) (2*TorsionRelation.budget
      (support w) (coeff w)^2), p.1^((xp w i - xp w j)*(k:ℤ)) *
        p.2^(((i.1:ℤ)-j.1)*(k:ℤ)) = 1 := by
  obtain ⟨hr,⟨d,hd,hx⟩,e,he,hy⟩ := h
  have : NeZero (d*e) := ⟨(Nat.mul_pos hd he).ne'⟩
  have ht (i : Index) : term w p.1 p.2 i ^ (d*e) = 1 := by
    rw [term,mul_pow,← zpow_natCast,← zpow_mul,mul_comm (xp w i),zpow_mul,zpow_natCast,
      pow_mul,hx,one_pow,one_zpow,one_mul,pow_right_comm,mul_comm d e,pow_mul,hy,
      one_pow,one_pow]
  obtain ⟨i,hi,hne,hle⟩ := TorsionRelation.relation (support w) (coeff w)
    (term w p.1 p.2) ht ((expand w hr.1 p.2).symm.trans hr.2.2.1) hj (coeff_ne_zero w hj)
  let r := term w p.1 p.2 i / term w p.1 p.2 j
  have hr' : r^(d*e) = 1 := by unfold r; rw [div_pow,ht,ht,div_one]
  have hpos := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hr') (Nat.mul_pos hd he)
  refine ⟨i,hi,hne,orderOf r,Finset.mem_Icc.mpr ⟨hpos,hle⟩,?_⟩
  rw [zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,← mul_pow]
  have heq : p.1^(xp w i - xp w j)*p.2^((i.1:ℤ)-j.1) = r := by
    rw [zpow_sub₀ hr.1,zpow_sub₀ hr.2.1,zpow_natCast,zpow_natCast]
    unfold r term
    ring
  rw [heq,pow_orderOf_eq_one]

theorem distinct (w : W) {i j : Index} (h : i ≠ j) {k : ℕ} (hk : 0 < k) :
    (xp w i - xp w j)*(k:ℤ) ≠ 0 ∨ ((i.1:ℤ)-j.1)*(k:ℤ) ≠ 0 := by
  have hn : (k:ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  by_cases he : i.1 = j.1
  · left
    apply mul_ne_zero _ hn
    apply sub_ne_zero.mpr
    intro hx
    apply h
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    change a = c at he
    subst c
    unfold xp original at hx
    simp at hx
    rw [hx]
  · exact Or.inr (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he)) hn)

/-- Qualitative finiteness for the specific path polynomial, proved by a
bounded-order relation among terms and restriction to monomial curves. -/
theorem finite (b : Bool) (v : W) : (points ((false,b)::v)).Finite := by
  let w := (false,b)::v
  obtain ⟨j,hj⟩ := supported w
  let B := 2 * TorsionRelation.budget (support w) (coeff w)^2
  let F (i : Index) (k : ℕ) := {p : ℂ × ℂ | residual w p.1 p.2 ∧
    p.1^((xp w i - xp w j)*(k:ℤ)) * p.2^(((i.1:ℤ)-j.1)*(k:ℤ)) = 1}
  have hf (i : Index) (hi : i ∈ (support w).erase j) :
      (⋃ k ∈ Finset.Icc 1 B, F i k).Finite := by
    apply (Finset.Icc 1 B).finite_toSet.biUnion
    intro k hk
    exact binomial_curve b v _ _ (distinct w (Finset.mem_erase.mp hi).1
      (show 0 < k from (Finset.mem_Icc.mp hk).1))
  apply ((Finset.finite_toSet ((support w).erase j)).biUnion hf).subset
  intro p hp
  obtain ⟨i,hi,hne,k,hk,he⟩ := pair w hp hj
  exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_erase.mpr ⟨hne,hi⟩,Set.mem_iUnion₂.mpr
    ⟨k,hk,hp.1,he⟩⟩

end PathPeriods.WordTorsion
