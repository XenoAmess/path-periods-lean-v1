module

public import PathPeriods.WordValuation

@[expose] public section
noncomputable section

namespace PathPeriods.WordArray

open Polynomial Word WordMoments

/-- Use Z = q^(-m)Y. This makes the first exponents nonnegative. -/
def shifted (w : W) : Polynomial ℤ[X] :=
  ∑ j ∈ cuts w, C (ThreeNumerator.GZ (w.length-j) j * BZ w j) *
    ∏ i ∈ (cuts w).erase j, (1 - C (X^(w.length-i)) * X)

theorem specialize (a : ℕ) (w : W) :
    (shifted w).eval (X^(a+1)) = HZ w (a+w.length+1) := by
  unfold shifted HZ
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul,eval_C,eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hl := WordCut.le (Finset.mem_erase.mp hi).2
  rw [eval_sub,eval_one,eval_mul,eval_C,eval_X,← pow_add,
    show w.length-i+(a+1) = a+w.length+1-i by omega]

abbrev Index := Σ _ : ℕ, ℕ

def cells (P : Polynomial ℤ[X]) : Finset Index :=
  P.support.sigma (fun j => (P.coeff j).support)

def weight (P : Polynomial ℤ[X]) (b : Index) := (P.coeff b.1).coeff b.2

def exponent (a : ℕ) (b : Index) := b.2 + (a+1)*b.1

/-- Signed q-exponent in the unshifted Laurent polynomial. -/
def original (m : ℕ) (b : Index) : ℤ := b.2 - (m : ℤ) * b.1

theorem exponent_eq (m a : ℕ) (b : Index) :
    (exponent a b : ℤ) = original m b + ((a+m+1 : ℕ) : ℤ) * b.1 := by
  unfold exponent original
  push_cast
  ring

theorem expansion (P : Polynomial ℤ[X]) (a : ℕ) :
    P.eval (X^(a+1)) = ∑ b ∈ cells P, C (weight P b) * X ^ exponent a b := by
  conv_lhs => rw [as_sum_support_C_mul_X_pow P]
  rw [eval_finsetSum, cells, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,← pow_mul]
  conv_lhs => rw [as_sum_support_C_mul_X_pow (P.coeff j)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [weight, exponent, pow_add, mul_assoc]

open IntegerTest

variable {ι : Type*} (u : Finset ι) (c : ι → ℤ) (e : ι → ℕ)

theorem collect {P : ℤ[X]} (hP : P = ∑ i ∈ u, C (c i) * X ^ e i) (d k r : ℕ) :
    moment P.support P.coeff id d k r = moment u c e d k r := by
  classical
  let f (x : ℕ) := if x % d = r then P.coeff x * (x : ℤ)^k else 0
  have hf (x : ℕ) : P.coeff x = ∑ i ∈ u, if e i = x then c i else 0 := by
    rw [hP,finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, eq_comm]
  have hs : P.support ⊆ u.image e := by
    intro x hx
    by_contra hn
    rw [Finset.mem_image, not_exists] at hn
    apply (mem_support_iff.mp hx)
    rw [hf]
    exact Finset.sum_eq_zero fun i hi => ite_eq_right (fun he => hn i ⟨hi,he⟩)
  unfold moment
  rw [Finset.sum_filter, Finset.sum_filter]
  change ∑ x ∈ P.support, f x = _
  rw [Finset.sum_subset hs (show ∀ x ∈ u.image e, x ∉ P.support → f x = 0 from
    fun x _ hx => by simp [f, notMem_support_iff.mp hx])]
  unfold f
  simp only [hf, Finset.sum_mul]
  have hi (x : ℕ) : (if x % d = r then ∑ i ∈ u, (if e i = x then c i else 0) * (x : ℤ)^k else 0) =
      ∑ i ∈ u, if x % d = r then (if e i = x then c i else 0) * (x : ℤ)^k else 0 := by
    by_cases h : x % d = r <;> simp [h]
  simp only [hi]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (e i) (Finset.mem_image_of_mem e hi)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]

theorem raw (a : ℕ) (w : W) :
    HZ w (a+w.length+1) =
      ∑ b ∈ cells (shifted w), C (weight (shifted w) b) * X ^ exponent a b :=
  (specialize a w).symm.trans (expansion (shifted w) a)

theorem moments (a : ℕ) (w : W) (d k r : ℕ) :
    moment (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k r =
      moment (cells (shifted w)) (weight (shifted w)) (exponent a) d k r :=
  collect _ _ _ (raw a w) d k r

theorem energies (a : ℕ) (w : W) (d k : ℕ) :
    energy (HZ w (a+w.length+1)).support (HZ w (a+w.length+1)).coeff id d k =
      energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k := by
  simp only [energy, moments]

theorem as_numerator (a : ℕ) (w : W) :
    WordCut.H w (a+w.length+1) =
      numerator (cells (shifted w)) (weight (shifted w)) (exponent a) := by
  rw [← map_HZ,raw]
  simp only [numerator, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  rfl

theorem pole_iff (a : ℕ) (w : W) {d u : ℕ} {z : ℂ} (hd : 0 < d) (hu : 0 < u)
    (hz : IsPrimitiveRoot z d) :
    rootMultiplicity z (WordCut.den a w) - rootMultiplicity z (WordCut.H w (a+w.length+1)) = u ↔
      ∃ k < min (WordMoments.order a w d) (cells (shifted w)).card,
        WordMoments.order a w d = k + u ∧
        (∀ i < k, ¬ 0 < energy (cells (shifted w)) (weight (shifted w)) (exponent a) d i) ∧
        0 < energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k := by
  have hp := WordFull.H_ne a w
  rw [as_numerator] at hp
  rw [den_mult a w hd hz, as_numerator]
  constructor
  · intro h
    have hcut := Cutoff.bound (cells (shifted w)) (fun i => (weight (shifted w) i : ℂ))
      (exponent a) (hz.ne_zero hd.ne') hp
    change rootMultiplicity z (numerator (cells (shifted w)) (weight (shifted w))
      (exponent a)) < _ at hcut
    exact ⟨_,lt_min (by omega) hcut,by omega,(IntegerTest.first _ _ _ hd hz hp _).mp rfl⟩
  · rintro ⟨k,_,hk,h⟩
    rw [(IntegerTest.first _ _ _ hd hz hp k).mpr h,hk]
    omega

theorem hit_iff (a : ℕ) (w : W) {d : ℕ} (hd : 0 < d) :
    WordFull.hit a w d ↔ ∃ k < min (WordMoments.order a w d) (cells (shifted w)).card,
      0 < energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k := by
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  have hp := WordFull.H_ne a w
  have h := WordTest.pole_test (HZ w (a+w.length+1)).support
    (HZ w (a+w.length+1)).coeff id hd hz
    (by rw [← integer]; exact hp) (WordMoments.order a w d)
  rw [← integer, as_numerator] at h
  rw [as_numerator] at hp
  exact h.symm.trans (WordTest.pole_test _ _ _ hd hz hp _)

open WordFull WordValuation

theorem zero_iff (a : ℕ) (w : W) {d : ℕ} (hd : 0 < d) :
    ¬ hit a w d ↔
      ∀ k < min (WordMoments.order a w d) (cells (shifted w)).card,
        energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k = 0 := by
  rw [hit_iff a w hd]
  constructor
  · intro h k hk
    refine le_antisymm (le_of_not_gt fun hp => h ⟨k,hk,hp⟩) ?_
    rw [← Int.cast_nonneg_iff (R := ℝ), energy_eq _ _ _ hd k]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  · rintro h ⟨k,hk,he⟩
    exact he.ne (h k hk).symm

/-- Before collecting equal exponents, the integer test needs only the supported
multiples of the candidate maximal prime power. -/
theorem collapse_iff_zero (a : ℕ) (w : W) :
    T a w < D (signs a w) ↔ ∃ p : ℕ, Nat.Prime p ∧ 0 < (D (signs a w)).factorization p ∧
      ∀ d, (∃ j, Word.size (signs a w) j ∧ d ∣ j) →
        p^(D (signs a w)).factorization p ∣ d →
        ∀ k < min (WordMoments.order a w d) (cells (shifted w)).card,
          energy (cells (shifted w)) (weight (shifted w)) (exponent a) d k = 0 := by
  rw [collapse_iff_supported]
  constructor
  · rintro ⟨p,hp,hk,h⟩
    exact ⟨p,hp,hk, fun d hs hm =>
      (zero_iff a w (supported_bounds hs).1).mp (h d hs hm)⟩
  · rintro ⟨p,hp,hk,h⟩
    exact ⟨p,hp,hk, fun d hs hm =>
      (zero_iff a w (supported_bounds hs).1).mpr (h d hs hm)⟩

end PathPeriods.WordArray
