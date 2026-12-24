module

public import PathPeriods.WordDominance
public import PathPeriods.WordAllOrders

@[expose] public section
noncomputable section

namespace PathPeriods.WordFar

open Polynomial Word WordArc WordFull WordSub SingleGaussian

/-- For the reduced length, the cut denominator is regular. -/
private theorem regular (w : W) (a d : ℕ) (hd : a+w.length+1 < d)
    (hz : IsPrimitiveRoot (z d) d) :
    (WordCut.den a w).eval (z d) ≠ 0 := by
  rw [WordCut.den,eval_mul,eval_mul,WordCut.R,eval_prod]
  refine mul_ne_zero (mul_ne_zero (eval_Q_ne_zero hz (by omega))
    (eval_Q_ne_zero hz (by omega))) (Finset.prod_ne_zero_iff.mpr ?_)
  intro i hi
  have := WordCut.le hi
  rw [Poles.factor,eval_sub,eval_one,eval_X_pow]
  exact sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm

/-- Nonvanishing on the actual length n, with no variance or extension input. -/
theorem nonzero (b : Bool) (v : W) (n d : ℕ) (m : ℕ) (hv : m = v.length+1)
    (hd : 3*m^2 < d) (hl : m < n%d) (hu : n%d + m < d) :
    (WordCut.H ((false,b)::v) n).eval (z d) ≠ 0 := by
  have hz : IsPrimitiveRoot (z d) d := Complex.isPrimitiveRoot_exp d (by omega)
  have h0 := hz.ne_zero (by omega)
  by_cases hm : 2 ≤ m
  · let w := (false,b)::v
    have hw : w.length = m := hv.symm
    let a := n%d-m-1
    have ht : a+w.length+1 = n%d := by unfold a; omega
    have hpow : z d^n = z d^(a+w.length+1) := by
      rw [ht]
      conv_lhs => rw [← Nat.mod_add_div n d, pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
    have hp := WordDominance.nonzero b v a d m hm hv hd (by omega)
    have hr := regular w a d (by omega) hz
    have hpr := mul_ne_zero hp hr
    change (P a w).eval _ * _ ≠ 0 at hpr
    rw [← eval_mul,WordExpansion.expand,eval_mul] at hpr
    have hne := left_ne_zero_of_mul hpr
    have hn := Nat.mod_le n d
    rw [ne_eq, WordReflect.positive w n (a+w.length+1) (by omega) _ h0 hpow,
      ← WordReflect.positive w (a+w.length+1) (a+w.length+1) (by omega) _ h0 rfl]
    exact hne
  have he : v = [] := List.length_eq_zero_iff.mp (by omega)
  subst v
  simpa [WordCut.H, WordCut.R, cuts] using WordNonneg.coeff_zero [(false,b)] h0

theorem far (b : Bool) (v : W) (n : ℕ) : WordStable.Far ((false,b)::v) n := by
  intro d hd hl hu
  exact ⟨z d,Complex.isPrimitiveRoot_exp d (by omega), nonzero b v n d _ rfl hd hl hu⟩

/-- All marked, nonexceptional suffixes. -/
theorem stable (b : Bool) (v : W) (a : ℕ)
    (ha : 6*(v.length+1)^2 ≤ a)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v))) :
    T a ((false,b)::v) = D (signs a ((false,b)::v)) := by
  by_cases hm : 2 ≤ v.length+1
  · exact WordStable.stable b v a hm ha hw (far b v _)
  have h : v = [] := List.length_eq_zero_iff.mp (by omega)
  subst v
  exact WordStable.one b a (by simpa using ha)

theorem marked (b : Bool) (v : W) (a : ℕ)
    (ha : 6*(v.length+1)^2 ≤ a)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v))) (t : ℕ) :
    Quasi.HasPeriod (Quasi.seq (F a ((false,b)::v))) t ↔
      0 < t ∧ D (signs a ((false,b)::v)) ∣ t :=
  WordStable.marked b v a ha hw (far b v _) t

theorem weak_case (v : List Bool) (a : ℕ)
    (ha : 6*(v.length+1)^2 ≤ a) (hw : Inversions.I (false::v) ≠ 1) (t : ℕ) :
    Quasi.HasPeriod (Quasi.seq (F a (Word.weak (false::v)))) t ↔
      0 < t ∧ D (signs a (Word.weak (false::v))) ∣ t :=
  WordStable.weak_case v a ha hw (far false (Word.weak v) _) t

/-- The stronger all-orders assertion at its own threshold. -/
theorem retain (b : Bool) (v : W) (a d : ℕ)
    (ha : 8*WordAllOrders.h ((false,b)::v)*(v.length+1)^4 ≤ a)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)))
    (hs : ∃ j, Word.size (signs a ((false,b)::v)) j ∧ d ∣ j) :
    WordFull.hit a ((false,b)::v) d :=
  WordAllOrders.retain b v a d ha hw (far b v _) hs

end PathPeriods.WordFar
