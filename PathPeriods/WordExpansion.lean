module

public import PathPeriods.WordCut

@[expose] public section
noncomputable section

namespace PathPeriods.WordExpansion

open Polynomial hiding factor
open Poles Word WordCut SingleGaussian

/-- The full product with the factor at the complementary index omitted. -/
private def omitFactor (n j : ℕ) :=
  ∏ i ∈ (Finset.range n).erase (n-j-1), factor ℂ (i+1)

private theorem restore {n j : ℕ} (hj : j < n) :
    omitFactor n j * factor ℂ (n-j) = Q ℂ n := by
  have h : n-j-1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hp := Finset.prod_erase_mul _ (fun i => factor ℂ (i+1)) h
  rw [show n-j-1+1 = n-j by omega] at hp
  exact hp

private def core (a : ℕ) (w : W) := P a w * Q ℂ a * Q ℂ w.length

private def total (n : ℕ) (w : W) := ∑ j ∈ cuts w, A w j * omitFactor n j

private def E (w : W) (j : ℕ) := G (w.length+1-j) j * B w j

/-- Moving one step in the first parameter of the Gaussian polynomial. -/
private theorem step (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    E w j * factor ℂ (w.length+1-j) = A w j * factor ℂ (w.length+1) := by
  have h := WordCut.le hj
  let k := w.length-j
  have hk : w.length+1-j = k+1 := by unfold k; omega
  have hs : k+j = w.length := Nat.sub_add_cancel h
  rw [E, A, hk]
  apply mul_right_cancel₀ (Q_ne_zero (K := ℂ) j)
  apply mul_right_cancel₀ (Q_ne_zero (K := ℂ) k)
  calc
    _ = (G (k+1) j * Q ℂ (k+1) * Q ℂ j) * B w j := by rw [Q_step k]; ac_rfl
    _ = (G k j * Q ℂ k * Q ℂ j) * B w j * factor ℂ (w.length+1) := by
      rw [product, product, hs, show k+1+j = w.length+1 by omega, Q_step w.length]
      ac_rfl
    _ = _ := by unfold k; ac_rfl

/-- At zero initial length the omitted factors recombine into the next Gaussian. -/
private theorem at_zero (w : W) (ih : core 0 w = total (w.length+1) w) :
    P 0 w = ∑ j ∈ cuts w, E w j := by
  apply mul_right_cancel₀ (Q_ne_zero (K := ℂ) w.length)
  have hq : Q ℂ 0 = 1 := by simp [Q]
  rw [core, hq, mul_one] at ih
  rw [ih, total, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := WordCut.le hj
  apply mul_right_cancel₀ (factor_ne_zero (K := ℂ) (show 0 < w.length+1-j by omega))
  rw [mul_assoc, restore (show j < w.length+1 by omega), Q_step, mul_right_comm (E w j), step w hj]
  ac_rfl

private theorem split (L h : ℕ) (b : Bool) :
    factor ℂ (L+h) - X^(L*(!b).toNat) * factor ℂ h =
      X^(h*b.toNat) * factor ℂ L := by
  cases b <;> simp [factor, pow_add] <;> ring

private theorem top (a : ℕ) (w : W) :
    G (a+1) (w.length+1) * P 0 w * Q ℂ a * Q ℂ (w.length+1) * factor ℂ (a+1) =
      Q ℂ (a+1+(w.length+1)) * P 0 w := by
  rw [← product (a+1) (w.length+1), Q_step a]
  ac_rfl

private theorem minus_term (L : ℕ) (b : Bool) (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    Q ℂ (L+(w.length+1)) * E w j -
      X^(L*(!b).toNat) * factor ℂ (w.length+1) * (A w j * omitFactor (L+(w.length+1)) j) =
    A ((false,b)::w) j * omitFactor (L+(w.length+1)) j * factor ℂ L := by
  let n := L+(w.length+1)
  let h := w.length+1-j
  have hle := WordCut.le hj
  have he : n-j = L+h := by unfold n h; omega
  have hr := restore (show j < n by unfold n; omega)
  rw [he] at hr
  have hA : A ((false,b)::w) j = X^(h*b.toNat) * E w j := by
    rw [A, B, List.length_cons, E]
    unfold h
    ac_rfl
  calc
    _ = omitFactor n j * factor ℂ (L+h) * E w j -
        X^(L*(!b).toNat) * (A w j * factor ℂ (w.length+1)) * omitFactor n j := by
      rw [hr]
      unfold n
      ring
    _ = (factor ℂ (L+h) - X^(L*(!b).toNat) * factor ℂ h) * E w j * omitFactor n j := by
      rw [← step w hj]
      unfold h
      ring
    _ = _ := by rw [split, hA]; unfold n; ac_rfl

/-- For a minus edge, combine the disconnected product with the shifted suffix
one cut at a time. -/
private theorem minus (a : ℕ) (b : Bool) (w : W)
    (ih₀ : core 0 w = total (w.length+1) w)
    (ih : core (a+1) w = total (a+1+(w.length+1)) w) :
    core a ((false,b)::w) = total (a+1+(w.length+1)) ((false,b)::w) := by
  apply mul_right_cancel₀ (factor_ne_zero (K := ℂ) (Nat.succ_pos a))
  have h : X^((a+1)*(!b).toNat) * P (a+1) w * Q ℂ a * Q ℂ (w.length+1) *
      factor ℂ (a+1) = X^((a+1)*(!b).toNat) * factor ℂ (w.length+1) * core (a+1) w := by
    rw [core, Q_step a, Q_step w.length]
    ac_rfl
  rw [core, P, List.length_cons, sub_mul, sub_mul, sub_mul, top, h, ih, at_zero w ih₀,
    total, total, cuts, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj => minus_term (a+1) b w hj

/-- A plus edge restores the outermost cut and negates all the terms of its
complementary minus edge. -/
private theorem complement (n : ℕ) (b : Bool) (w : W) :
    total n ((true,b)::w) + total n ((false,!b)::w) =
      P 0 w * omitFactor n (w.length+1) := by
  have hn : w.length+1 ∉ cuts w := fun h => Nat.not_succ_le_self _ (WordCut.le h)
  rw [total, cuts, Finset.sum_insert hn, total, cuts, add_assoc, ← Finset.sum_add_distrib]
  have ha : A ((true,b)::w) (w.length+1) = P 0 w := by
    rw [A, List.length_cons, Nat.sub_self, G_zero_left, one_mul, B, ite_eq_left rfl]
  rw [ha, add_eq_left]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h := WordCut.le hj
  rw [A, A, B, ite_eq_right (show j ≠ w.length+1 by omega), B, List.length_cons,
    List.length_cons, mul_neg, neg_mul, neg_add_cancel]

private theorem plus (a : ℕ) (b : Bool) (w : W)
    (hm : core a ((false,!b)::w) = total (a+1+(w.length+1)) ((false,!b)::w)) :
    core a ((true,b)::w) = total (a+1+(w.length+1)) ((true,b)::w) := by
  apply add_right_cancel (b := core a ((false,!b)::w))
  have h : core a ((true,b)::w) + core a ((false,!b)::w) =
      G (a+1) (w.length+1) * P 0 w * Q ℂ a * Q ℂ (w.length+1) := by
    simp only [core, P, List.length_cons, Bool.not_not]
    ring
  rw [h, hm, complement]
  apply mul_right_cancel₀ (factor_ne_zero (K := ℂ) (Nat.succ_pos a))
  have hr := restore (show w.length+1 < a+1+(w.length+1) by omega)
  rw [Nat.add_sub_cancel] at hr
  rw [top, mul_assoc (P 0 w), hr, mul_comm]

/-- Clearing each cut by the same full product makes the induction independent
of the change of the cut set at the leading edge. -/
private theorem full (a : ℕ) (w : W) :
    core a w = total (a+w.length+1) w := by
  induction w generalizing a with
  | nil =>
    have he : omitFactor (a+1) 0 = Q ℂ a := by
      apply mul_right_cancel₀ (factor_ne_zero (K := ℂ) (Nat.succ_pos a))
      simpa only [Nat.sub_zero, Q_step a] using restore (show 0 < a+1 by omega)
    have hq : Q ℂ 0 = 1 := by simp [Q]
    simp [core, total, P, cuts, A, B, G_zero_left, he, hq]
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    have ih₀ := ih 0
    rw [Nat.zero_add] at ih₀
    have ih₁ := ih (a+1)
    rw [Nat.add_assoc (a+1)] at ih₁
    rw [List.length_cons, show a+(w.length+1)+1 = a+1+(w.length+1) by omega]
    cases s with
    | false => exact minus a b w ih₀ ih₁
    | true => exact plus a b w (minus a (!b) w ih₀ ih₁)

/-- The cut expansion with both denominators cleared in the polynomial ring. -/
theorem expand (a : ℕ) (w : Word.W) :
    Word.P a w * WordCut.den a w = WordCut.H w (a+w.length+1) * Poles.Q ℂ (a+w.length+1) := by
  let n := a+w.length+1
  calc
    _ = core a w * R n (cuts w) := by unfold core n WordCut.den; ac_rfl
    _ = _ := by
      rw [full, total, H, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h := WordCut.le hj
      have hr : factor ℂ (n-j) * R n ((cuts w).erase j) = R n (cuts w) :=
        Finset.mul_prod_erase _ (fun i => factor ℂ (n-i)) hj
      unfold n at hr ⊢
      rw [← hr, ← mul_assoc, mul_assoc (A w j) (omitFactor _ _),
        restore (show j < a+w.length+1 by omega)]
      ac_rfl

/-- Entries before the sign and strictness shift in the cleared transfer. -/
def nextEntry (w : W) (j : ℕ) := G (w.length+1-j) j * B w j

theorem entry_eq (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    nextEntry w j * factor ℂ (w.length+1-j) = A w j * factor ℂ (w.length+1) :=
  step w hj

/-- The two shifted terms of the transfer, with e = length w + 1 - j. -/
theorem entry_shift (w : W) (b : Bool) {j : ℕ} (hj : j ∈ cuts w) :
    A ((false,b)::w) j = X^((w.length+1-j)*b.toNat) * nextEntry w j ∧
    A ((true,b)::w) j = -(X^((w.length+1-j)*(!b).toNat) * nextEntry w j) := by
  have h := WordCut.le hj
  simp only [A, B, nextEntry, List.length_cons, ite_eq_right (show j ≠ w.length+1 by omega)]
  constructor <;> ring

/-- Only a plus edge introduces a constant, the sum of the unshifted entries. -/
theorem entry_constant (w : W) (b : Bool) :
    A ((true,b)::w) (w.length+1) = ∑ j ∈ cuts w, nextEntry w j := by
  have h := full 0 w
  rw [Nat.zero_add] at h
  simpa only [A, List.length_cons, Nat.sub_self, G_zero_left, one_mul,
    B, ite_true, nextEntry, E] using at_zero w h

end PathPeriods.WordExpansion
