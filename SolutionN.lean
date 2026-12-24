module

public import PathPeriods.SingleProfile
public import PathPeriods.CyclotomicDivision
public import PathPeriods.SingleConjugate

@[expose] public section
noncomputable section

namespace PathPeriods.ScanCounts
open Polynomial SingleGaussian Poles

/-- The residue predicate in the one-reversal check, with n total vertices. -/
def dropAt (n m d : ℕ) : Bool :=
  let r := m % d
  let u := m / d
  ((u == 0 || u == n/d) && r != 0) &&
    (n%d == r || (n%d == d-1 && ((r+1)*r)%(2*d) == (r*d+(r+1)*2)%(2*d)))

theorem drop_iff (a m d : ℕ) : dropAt (a+m+1) m d = true ↔ SingleProfile.Drop (a+1) m d := by
  simp only [dropAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    SingleProfile.Drop, Single.Congruence, Nat.ModEq, Nat.pos_iff_ne_zero,
    show a+m+1 = a+1+m by omega, and_assoc]

theorem check (n m d : ℕ) (hm : 3 ≤ m) (hn : m < n) (hd : 0 < d)
    (z : ℂ) (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (Q ℂ n) - rootMultiplicity z (G (n-m) m - X^(n-m)) =
      n/d - (dropAt n m d).toNat := by
  let a := n-m-1
  have ha : n-m = a+1 := by omega
  rw [ha,show n = a+m+1 by omega, SingleProfile.poles hm hd hz,SingleProfile.mult]
  by_cases h : SingleProfile.Drop (a+1) m d
  · rw [ite_eq_left h,(drop_iff a m d).mpr h,Bool.toNat_true]
    rw [show a+1+m = a+m+1 by omega]
  · rw [ite_eq_right h,Bool.eq_false_iff.mpr (mt (drop_iff a m d).mp h),Bool.toNat_false]
    rw [show a+1+m = a+m+1 by omega,Nat.sub_zero]

/-- The integer residue calculation agrees with division of the actual
rational numerator by each monic cyclotomic polynomial. -/
theorem division (a m : ℕ) (hm : 3 ≤ m) :
    ∃ p : ℚ[X], p.map (algebraMap ℚ ℂ) = G (a+1) m - X^(a+1) ∧
      ∀ d : ℕ, 0 < d → ∀ k : ℕ, CyclotomicDivision.stops d p k ↔
        k = (dropAt (a+m+1) m d).toNat := by
  obtain ⟨p,hp⟩ := SingleConjugate.rational_G (a+1) m
  have hmap : (p-X^(a+1)).map (algebraMap ℚ ℂ) = G (a+1) m - X^(a+1) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, hp]
  refine ⟨_,hmap,?_⟩
  intro d hd k
  let z := Complex.exp (2 * Real.pi * Complex.I / d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hn := SingleClear.numerator_ne_zero a hm
  rw [CyclotomicDivision.iff_mult hd hz _ (by rw [hmap]; exact hn),hmap]
  have hr := rootMultiplicity_pos (x := z) hn
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,sub_eq_zero] at hr
  have ht : 0 < rootMultiplicity z (G (a+1) m - X^(a+1)) ↔
      dropAt (a+m+1) m d = true := by
    rw [hr,drop_iff]
    by_cases hd1 : d = 1
    · subst d
      have hz1 : z = 1 := by simpa using hz.pow_eq_one
      rw [hz1,one_pow]
      simp [SingleProfile.Drop, at_one_ne_one (Nat.succ_pos a) (by omega : 0 < m),
        show m ≠ 0 by omega]
    exact SingleProfile.root_iff (Nat.succ_pos a) (by omega) (by omega) hz
  have hl := SingleRoot.single_edge (reciprocal (a+1) m) (real_eval (a+1) m)
    (Nat.succ_pos a) hm hd hz
  have he : rootMultiplicity z (G (a+1) m - X^(a+1)) = (dropAt (a+m+1) m d).toNat := by
    cases h : dropAt (a+m+1) m d
    · rw [h] at ht
      rw [Bool.toNat_false]
      exact Nat.eq_zero_of_not_pos (fun e => Bool.false_ne_true (ht.mp e))
    · rw [Bool.toNat_true]
      exact le_antisymm hl (ht.mpr h)
  rw [he,eq_comm]

/-- Computational presentation of sums over the first n natural numbers. -/
def addUp (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + f i) n

theorem sum_range (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [Finset.sum_range_succ,← ih]; rfl

/-- Indices are n=i+4, m=j+3, d=k+2. Order one never drops. -/
def drops (N : ℕ) :=
  addUp (fun i => addUp (fun j => addUp (fun k =>
    (dropAt (i+4) (j+3) (k+2)).toNat) (i+3)) (i+1)) N

theorem coordinates :
    drops 62 = ∑ i ∈ Finset.range 62, ∑ j ∈ Finset.range (i+1),
      ∑ k ∈ Finset.range (i+3), (dropAt (i+4) (j+3) (k+2)).toNat := by
  simp only [drops,sum_range]

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem paths :
    (∑ i ∈ Finset.range 62, (i+1)) = 1953 ∧
    (∑ i ∈ Finset.range 62, (i+1)*(i+3)) = 85281 ∧
    (∑ i ∈ Finset.range 62, (i+1)*(i+4)) = 87234 := by
  simp only [← sum_range]
  decide +kernel

theorem small :
    (∑ i ∈ Finset.range 10, 2^i) = 1023 ∧
    (∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range (i+1), (i+1-j)) = 1330 := by
  simp only [← sum_range]
  decide +kernel

/-- Total over the specified suffix and prefix counts, with one exception removed
at each length. No conclusion about poles is built into this arithmetic check. -/
theorem scan_total :
    (∑ i ∈ Finset.range 14, (2^(i+2)-1)*(12*(i+3)-1)) +
    (∑ i ∈ Finset.range 20, ((i+16)+(i+16)*(i+15)/2)*(12*(i+17)-1)) =
      14184328 := by
  simp only [← sum_range]
  decide +kernel

theorem fallback :
    20/7*7 = 14 ∧
    dropAt 27 6 14 = true ∧ 27/14 - (dropAt 27 6 14).toNat = 0 ∧
    dropAt 27 6 7 = true ∧ 27/7 - (dropAt 27 6 7).toNat = 2 ∧
    Single.D 20 6 = Single.T 20 6 := by decide +kernel

theorem two_examples :
    Single.D 44 8 = 3 * Single.T 44 8 ∧ Single.T 44 8 < Single.D 44 8 ∧
    Single.D 134 26 = 3 * Single.T 134 26 ∧ Single.T 134 26 < Single.D 134 26 := by
  have h : Single.D 44 8 = 3 * Single.T 44 8 := Single.sharp_lcm 2 le_rfl
  have g : Single.D 134 26 = 3 * Single.T 134 26 := Single.sharp_lcm 3 (by decide)
  have := Single.T_pos 44 8
  have := Single.T_pos 134 26
  omega

theorem reductions : drops 62 = 1610 := by decide +kernel

end PathPeriods.ScanCounts
