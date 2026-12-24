module

public import PathPeriods.WordFull

@[expose] public section
noncomputable section

namespace PathPeriods.WordValuation

open Polynomial Poles Word WordFull

private def binom (k a : ℕ) : ℂ := ((a+k).choose k : ℂ)

/-- Nonempty sums of binomial coefficients in the initial length. -/
private inductive PositiveSum (m : ℕ) : (ℕ → ℂ) → Prop where
  | term {k : ℕ} (hk : k ≤ m) : PositiveSum m (binom k)
  | add {f g : ℕ → ℂ} (hf : PositiveSum m f) (hg : PositiveSum m g) :
      PositiveSum m (fun a => f a + g a)

private theorem binom_zero : binom 0 = fun _ => 1 := by
  funext a
  simp [binom]

private theorem pascal (k a : ℕ) :
    binom (k+1) (a+1) = binom k (a+1) + binom (k+1) a := by
  unfold binom
  rw [← Nat.add_assoc, Nat.choose_succ_succ', Nat.cast_add, show a+1+k = a+(k+1) by omega]

private theorem shift {k m : ℕ} (hk : k ≤ m) :
    PositiveSum m (fun a => binom k (a+1)) := by
  induction k with
  | zero =>
    simpa [binom_zero] using (PositiveSum.term (m := m) (Nat.zero_le m))
  | succ k ih =>
    simp_rw [pascal k]
    exact .add (ih (by omega)) (.term hk)

private theorem difference {k l m : ℕ} (hk : k < l) (hl : l ≤ m) :
    PositiveSum m (fun a => binom l (a+1) - binom k (a+1)) := by
  induction l with
  | zero => omega
  | succ l ih =>
    simp_rw [pascal l, add_sub_right_comm]
    by_cases h : k = l
    · subst k
      simp only [sub_self, zero_add]
      exact .term hl
    · exact .add (ih (by omega) (by omega)) (.term hl)

/-- At one, adjoining an edge retains either the initial or the terminal
part of the Pascal sum for each summand. -/
private theorem extend {m : ℕ} {f : ℕ → ℂ} (h : PositiveSum m f) :
    PositiveSum (m+1) (fun a => f (a+1)) ∧
    PositiveSum (m+1) (fun a => binom (m+1) (a+1) * f 0 - f (a+1)) := by
  induction h with
  | @term k hk =>
    have he : binom k 0 = 1 := by simp [binom]
    simp only [he, mul_one]
    exact ⟨shift (by omega), difference (by omega) le_rfl⟩
  | @add f g _ _ hf hg =>
    refine ⟨.add hf.1 hg.1, ?_⟩
    simp_rw [mul_add, add_sub_add_comm]
    exact .add hf.2 hg.2

private theorem positive (w : W) :
    PositiveSum w.length (fun a => (P a w).eval 1) := by
  induction w with
  | nil => simpa [P, binom_zero] using (PositiveSum.term (m := 0) le_rfl)
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    cases s with
    | true =>
      simp only [List.length_cons, P, eval_mul, eval_X_pow, one_pow, one_mul]
      exact (extend ih).1
    | false =>
      simp only [List.length_cons, P, eval_sub, eval_mul, SingleGaussian.at_one,
        eval_X_pow, one_pow, one_mul]
      exact (extend ih).2

private theorem of_sum {m : ℕ} {f : ℕ → ℂ} (h : PositiveSum m f) (a : ℕ) :
    ∃ c : ℕ, 0 < c ∧ f a = (c : ℂ) := by
  induction h with
  | @term k _ => exact ⟨_, Nat.choose_pos (show k ≤ a+k by omega), rfl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨c,hc,he⟩ := ih₁
    obtain ⟨d,hd,hf⟩ := ih₂
    exact ⟨c+d, by omega, by simp only [he,hf,Nat.cast_add]⟩

theorem eval_one_pos (a : ℕ) (w : W) :
    ∃ c : ℕ, 0 < c ∧ (P a w).eval 1 = (c : ℂ) :=
  of_sum (positive w) a

theorem hit_one (a : ℕ) (w : W) : hit a w 1 := by
  have hz : IsPrimitiveRoot (1 : ℂ) 1 := by
    constructor
    · simp
    · exact fun _ _ => one_dvd _
  obtain ⟨c,hc,he⟩ := eval_one_pos a w
  have hn : ¬ IsRoot (P a w) 1 := by
    rw [IsRoot.def, he]
    exact Nat.cast_ne_zero.mpr hc.ne'
  apply (pole_iff (by decide : 0 < 1) hz).mp
  rw [rootMultiplicity_eq_zero hn, Q_mult (by decide) hz, Nat.div_one]
  exact Nat.succ_pos _

/-- Supported orders are automatically positive and within the original range. -/
theorem supported_bounds {a d : ℕ} {w : W}
    (h : ∃ j, Word.size (signs a w) j ∧ d ∣ j) :
    0 < d ∧ d ≤ a+w.length+1 := by
  obtain ⟨j,hj,hdiv⟩ := h
  obtain ⟨hl,hu⟩ := WordGeometry.size_bounds hj
  simp only [signs, prepend, List.length_map, List.length_append, List.length_replicate] at hu
  exact ⟨Nat.pos_of_dvd_of_pos hdiv hl, le_trans (Nat.le_of_dvd hl hdiv) hu⟩

open scoped Classical

def orders (a : ℕ) (w : W) : Finset ℕ :=
  (Finset.Icc 1 (a+w.length+1)).filter (hit a w)

theorem mem_orders {a d : ℕ} {w : W} :
    d ∈ orders a w ↔ 0 < d ∧ d ≤ a+w.length+1 ∧ hit a w d := by
  rw [orders, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  rfl

theorem orders_nonempty (a : ℕ) (w : W) : (orders a w).Nonempty :=
  ⟨1, mem_orders.mpr ⟨by decide, by omega, hit_one a w⟩⟩

theorem hit_dvd {a d : ℕ} {w : W} (hd : 0 < d) (hh : hit a w d) : d ∣ T a w :=
  One.fold_dvd_iff.mp (dvd_refl (T a w)) d hd
    (supported_bounds (supported hd hh)).2 (decide_eq_true hh)

/-- The maximal exponent is attained, including when the period is prime to p. -/
theorem attained (a : ℕ) (w : W) {p : ℕ} (hp : Nat.Prime p) :
    ∃ d ∈ orders a w, (T a w).factorization p = d.factorization p := by
  by_cases hk : 0 < (T a w).factorization p
  · have hp' : One.Prime p := ⟨hp.one_lt, hp.eq_one_or_self_of_dvd⟩
    have hpow : p ^ (T a w).factorization p ∣ T a w := Nat.ordProj_dvd _ _
    obtain ⟨d,hd,hu,hh,hm⟩ := One.power_fold hp' hk hpow
    have hx : hit a w d := of_decide_eq_true hh
    refine ⟨d, mem_orders.mpr ⟨hd,hu,hx⟩, le_antisymm ?_ ?_⟩
    · exact (hp.pow_dvd_iff_le_factorization hd.ne').mp hm
    · exact (hp.pow_dvd_iff_le_factorization (T_pos a w).ne').mp
        (dvd_trans (Nat.ordProj_dvd _ _) (hit_dvd hd hx))
  · refine ⟨1, mem_orders.mpr ⟨by decide, by omega, hit_one a w⟩, ?_⟩
    simp [Nat.eq_zero_of_not_pos hk]

/-- The p-adic valuation of the minimum period is the maximum over the hit orders. -/
theorem valuation (a : ℕ) (w : W) {p : ℕ} (hp : Nat.Prime p) :
    (T a w).factorization p = (orders a w).sup (fun d => d.factorization p) := by
  apply le_antisymm
  · obtain ⟨d,hd,he⟩ := attained a w hp
    rw [he]
    exact Finset.le_sup (f := fun d => d.factorization p) hd
  · refine Finset.sup_le fun d hd => ?_
    obtain ⟨hl,_,hh⟩ := mem_orders.mp hd
    exact (hp.pow_dvd_iff_le_factorization (T_pos a w).ne').mp
      (dvd_trans (Nat.ordProj_dvd _ _) (hit_dvd hl hh))

/-- Testing all supported multiples suffices, even if a multiple is not itself
the size of a connected ideal. -/
theorem lost_iff_supported (a : ℕ) (w : W) :
    Lost a w ↔ ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
      ∀ d, (∃ j, Word.size (signs a w) j ∧ d ∣ j) →
        p^(D (signs a w)).factorization p ∣ d → ¬ hit a w d := by
  constructor
  · rintro ⟨p,hp,hk,h⟩
    refine ⟨p,hp,hk,?_⟩
    intro d hs
    obtain ⟨hd,hu⟩ := supported_bounds hs
    exact h d hd hu
  · rintro ⟨p,hp,hk,h⟩
    exact ⟨p,hp,hk, fun d hd _ hm hh => h d (supported hd hh) hm hh⟩

theorem collapse_iff_supported (a : ℕ) (w : W) :
    T a w < D (signs a w) ↔ ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
      ∀ d, (∃ j, Word.size (signs a w) j ∧ d ∣ j) →
        p^(D (signs a w)).factorization p ∣ d → ¬ hit a w d :=
  (collapse_iff a w).trans (lost_iff_supported a w)

/-- The criterion also applies to an arbitrary power, without a maximality
assumption or a separate assumption that the power divides the denominator. -/
theorem prime_power_missing (a : ℕ) (w : W) {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    ¬ p^e ∣ T a w ↔
      ∀ d, (∃ j, Word.size (signs a w) j ∧ d ∣ j) → p^e ∣ d → ¬ hit a w d := by
  constructor
  · intro hn d hs hm hh
    exact hn (dvd_trans hm (hit_dvd (supported_bounds hs).1 hh))
  · intro h hm
    obtain ⟨d,hd,he⟩ := attained a w hp
    obtain ⟨hl,_,hh⟩ := mem_orders.mp hd
    apply h d (supported hl hh) _ hh
    rw [hp.pow_dvd_iff_le_factorization hl.ne', ← he]
    exact (hp.pow_dvd_iff_le_factorization (T_pos a w).ne').mp hm

open WordMoments IntegerTest

theorem not_hit_iff_zero (a : ℕ) (w : W) {d : ℕ} (hd : 0 < d) :
    ¬ hit a w d ↔
      ∀ k < min (WordMoments.order a w d) (HZ w (a+w.length+1)).support.card,
        energy (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k = 0 := by
  constructor
  · intro h k hk
    refine le_antisymm (le_of_not_gt fun hp => h ⟨k,hk,hp⟩) ?_
    rw [← Int.cast_nonneg_iff (R := ℝ), energy_eq _ _ _ hd k]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  · rintro h ⟨k,hk,he⟩
    exact he.ne (h k hk).symm

/-- After collecting equal exponents, the integer test needs only the supported
multiples of the candidate maximal prime power. -/
theorem collapse_iff_zero (a : ℕ) (w : W) :
    T a w < D (signs a w) ↔ ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
      ∀ d, (∃ j, Word.size (signs a w) j ∧ d ∣ j) →
        p^(D (signs a w)).factorization p ∣ d →
        ∀ k < min (WordMoments.order a w d) (HZ w (a+w.length+1)).support.card,
          energy (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k = 0 := by
  rw [collapse_iff_supported]
  constructor
  · rintro ⟨p,hp,hk,h⟩
    exact ⟨p,hp,hk, fun d hs hm =>
      (not_hit_iff_zero a w (supported_bounds hs).1).mp (h d hs hm)⟩
  · rintro ⟨p,hp,hk,h⟩
    exact ⟨p,hp,hk, fun d hs hm =>
      (not_hit_iff_zero a w (supported_bounds hs).1).mpr (h d hs hm)⟩

end PathPeriods.WordValuation
