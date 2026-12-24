module

public import PathPeriods.WordExpansion
public import PathPeriods.StrictLimit

@[expose] public section
noncomputable section

namespace PathPeriods.WordLimit

open Polynomial hiding factor
open Word hiding D
open WordCut StrictLimit WordExpansion Poles

def L (s : ℕ) (w : W) : ℂ :=
  ∑ j ∈ cuts w, (A w j).eval 1 / ((s+j : ℕ) : ℂ)

def g (s i : ℕ) := (s+i-1).choose i

/-- Cancel the common factor 1-X before setting X=1. -/
theorem entry_one (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    (nextEntry w j).eval 1 * ((w.length+1-j : ℕ) : ℂ) =
    (A w j).eval 1 * ((w.length+1 : ℕ) : ℂ) := by
  let G (n : ℕ) := ∑ i ∈ Finset.range n, (X : ℂ[X]) ^ i
  have he (n : ℕ) : (G n).eval 1 = (n : ℂ) := by
    simp [G, eval_finsetSum]
  have hg (n : ℕ) : G n * (1-X) = factor ℂ n := geom_sum_mul_neg X n
  have hh : nextEntry w j * G (w.length+1-j) = A w j * G (w.length+1) := by
    have hc : (1-X : ℂ[X]) ≠ 0 := by
      simpa only [factor, pow_one] using factor_ne_zero (K:=ℂ) (Nat.succ_pos 0)
    apply mul_right_cancel₀ hc
    rw [mul_assoc, mul_assoc (A w j), hg, hg]
    exact entry_eq w hj
  simpa only [eval_mul, he] using congrArg (eval (1 : ℂ)) hh

theorem entry_sum (w : W) :
    ∑ j ∈ cuts w, (nextEntry w j).eval 1 = (P 0 w).eval 1 := by
  have h := (entry_constant w false).symm
  simp only [A, List.length_cons, Nat.sub_self, SingleGaussian.G_zero_left, B,
    ite_true, one_mul] at h
  rw [← eval_finsetSum, h]

theorem minus {s : ℕ} (hs : 0 < s) (w : W) (b : Bool) :
    ((s+w.length+1 : ℕ) : ℂ) * L s ((false,b)::w) =
      (P 0 w).eval 1 + ((w.length+1 : ℕ) : ℂ) * L s w := by
  rw [← entry_sum, L, cuts, L, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(entry_shift w b hj).1, eval_mul, eval_X_pow, one_pow, one_mul]
  have hj' := WordCut.le hj
  have hb : ((s+j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he := entry_one w hj
  rw [← mul_div_assoc, ← mul_div_assoc, add_div' _ _ _ hb]
  congr 1
  rw [Nat.cast_sub (by omega)] at he
  push_cast at he ⊢
  linear_combination he

theorem plus {s : ℕ} (hs : 0 < s) (w : W) (b : Bool) :
    ((s+w.length+1 : ℕ) : ℂ) * L s ((true,b)::w) =
      -(((w.length+1 : ℕ) : ℂ) * L s w) := by
  have hn : w.length+1 ∉ cuts w := by
    intro h
    have := WordCut.le h
    omega
  have hu : L s ((true,b)::w) = (P 0 w).eval 1 / ((s+w.length+1 : ℕ) : ℂ) -
      L s ((false,b)::w) := by
    rw [L, cuts, Finset.sum_insert hn, entry_constant, eval_finsetSum,
      entry_sum, ← Nat.add_assoc, L, cuts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [(entry_shift w b hj).1, (entry_shift w b hj).2]
      simp only [eval_neg, eval_mul, eval_X_pow, one_pow, one_mul, neg_div]
  rw [hu, mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_pos _).ne'), minus hs]
  ring


def scale (s m : ℕ) := (s+m).choose m * s

theorem lower_scale (s m : ℕ) : g s (m+1) * (m+1) = scale s m := by
  rw [g, scale, ← Nat.add_assoc, Nat.add_sub_cancel,
    Nat.choose_succ_right_eq, Nat.add_sub_cancel]

theorem upper_scale (s m : ℕ) : g s (m+1) * (s+m+1) = scale s (m+1) := by
  rw [g, scale, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.choose_mul_succ_eq]
  rw [show s + m + 1 - (m + 1) = s by omega]

/-- The finite weighted sum satisfies the signed recurrence after scaling. -/
theorem scaled {s : ℕ} (hs : 0 < s) (E : List Bool → ℕ)
    (hE : ∀ w : W, (P 0 w).eval 1 = (E (w.map Prod.fst) : ℂ)) (w : W) :
    (scale s w.length : ℂ) * L s w = (D E (g s) (w.map Prod.fst) : ℂ) := by
  induction w with
  | nil =>
    have hn : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    simp [scale, L, cuts, A, B, SingleGaussian.G_zero_left, D, hn]
  | cons e w ih =>
    obtain ⟨c,b⟩ := e
    rw [List.length_cons, ← upper_scale, Nat.cast_mul, mul_assoc,
      List.map_cons]
    cases c with
    | false =>
      rw [minus hs, mul_add, ← mul_assoc _ (_ : ℂ) (L s w), ← Nat.cast_mul,
        lower_scale, hE, ih, D]
      simp only [List.length_map, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    | true =>
      rw [plus hs, mul_neg, ← mul_assoc, ← Nat.cast_mul, lower_scale, ih, D, Int.cast_neg]

theorem to_D {s : ℕ} (hs : 0 < s) (E : List Bool → ℕ)
    (hE : ∀ w : W, (P 0 w).eval 1 = (E (w.map Prod.fst) : ℂ)) (w : W)
    (h : L s w = 0) : D E (g s) (w.map Prod.fst) = 0 := by
  have he := scaled hs E hE w
  rw [h, mul_zero] at he
  exact Int.cast_eq_zero.mp he.symm

end PathPeriods.WordLimit
