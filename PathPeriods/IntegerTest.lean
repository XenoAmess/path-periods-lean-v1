module

public import PathPeriods.Quasi
public import PathPeriods.SingleConjugate
public import PathPeriods.Ramanujan
public import PathPeriods.Cutoff

@[expose] public section

namespace PathPeriods.IntegerTest

open Polynomial Quasi Poles

variable {ι : Type*} (s : Finset ι) (w : ι → ℤ) (e : ι → ℕ)

/-- Fold an Euler moment by the residues of its exponents. -/
def moment (d k r : ℕ) : ℤ :=
  ∑ i ∈ s with e i % d = r, w i * (e i : ℤ)^k

noncomputable def atRoot (k : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, (w i : ℂ) * (e i : ℂ)^k * z ^ e i

theorem fold {d : ℕ} (hd : 0 < d) (k : ℕ) {z : ℂ} (hz : IsPrimitiveRoot z d) :
    ∑ r ∈ Finset.range d, (moment s w e d k r : ℂ) * z ^ r = atRoot s w e k z := by
  have hmap (i : ι) (_ : i ∈ s) : e i % d ∈ Finset.range d :=
    Finset.mem_range.mpr (Nat.mod_lt _ hd)
  unfold atRoot
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => e i % d) hmap]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [moment, Int.cast_sum, Finset.sum_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hi
  rw [hz.eq_orderOf, pow_mod_orderOf]

/-- An integer quadratic form. Only the proof uses complex roots. -/
def energy (d k : ℕ) : ℤ :=
  ∑ r ∈ Finset.range d, ∑ t ∈ Finset.range d,
    moment s w e d k r * moment s w e d k t * Ramanujan.value d r t

theorem energy_eq {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (energy s w e d k : ℝ) =
      ∑ z ∈ primitiveRoots d ℂ, Complex.normSq (atRoot s w e k z) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast, Complex.ofReal_sum]
  unfold energy
  simp only [Int.cast_sum, Int.cast_mul, fun r t => Ramanujan.eval d r t hd, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext r
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← fold s w e hd k ((mem_primitiveRoots hd).mp hz), ← Complex.mul_conj]
  change _ = _ * star _
  rw [star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  rw [star_mul, star_intCast]
  ring

theorem positive_iff {d : ℕ} (hd : 0 < d) (k : ℕ) :
    0 < energy s w e d k ↔ ∃ z : ℂ, IsPrimitiveRoot z d ∧ atRoot s w e k z ≠ 0 := by
  rw [← Int.cast_pos (R := ℝ), energy_eq s w e hd k]
  constructor
  · intro h
    by_contra! hn
    have h0 := Finset.sum_eq_zero (s := primitiveRoots d ℂ)
      (f := fun z => Complex.normSq (atRoot s w e k z))
      fun z hz => Complex.normSq_eq_zero.mpr (hn z ((mem_primitiveRoots hd).mp hz))
    exact h.ne' h0
  · rintro ⟨z,hz,hn⟩
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨z,(mem_primitiveRoots hd).mpr hz,lt_of_le_of_ne (Complex.normSq_nonneg _)
        (Ne.symm (mt Complex.normSq_eq_zero.mp hn))⟩

theorem conjugate_iff {d : ℕ} (hd : 0 < d) (k : ℕ)
    {z u : ℂ} (hz : IsPrimitiveRoot z d) (hu : IsPrimitiveRoot u d) :
    atRoot s w e k z = 0 ↔ atRoot s w e k u = 0 := by
  let P : ℚ[X] := ∑ i ∈ s, C ((w i : ℚ) * (e i : ℚ)^k) * X ^ e i
  have ev (y : ℂ) :
      (P.map (algebraMap ℚ ℂ)).eval y = atRoot s w e k y := by
    rw [← eval₂_eq_eval_map, ← aeval_def]
    simp [P, atRoot]
  rw [← ev z, ← ev u]
  exact SingleConjugate.rational_root_iff P hd hz hu

theorem root_test {d : ℕ} (hd : 0 < d) (k : ℕ) {z : ℂ} (hz : IsPrimitiveRoot z d) :
    0 < energy s w e d k ↔ atRoot s w e k z ≠ 0 := by
  rw [positive_iff s w e hd k]
  constructor
  · rintro ⟨u,hu,h⟩
    exact mt (conjugate_iff s w e hd k hz hu).mp h
  · exact fun h => ⟨z,hz,h⟩

noncomputable def numerator : ℂ[X] := ∑ i ∈ s, C (w i : ℂ) * X ^ e i

theorem first {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : IsPrimitiveRoot z d)
    (hp : numerator s w e ≠ 0) (k : ℕ) :
    rootMultiplicity z (numerator s w e) = k ↔
      (∀ i < k, ¬ 0 < energy s w e d i) ∧ 0 < energy s w e d k := by
  have hm (L : ℕ) : L ≤ rootMultiplicity z (numerator s w e) ↔
      ∀ i < L, ¬ 0 < energy s w e d i := by
    simp only [root_test s w e hd _ hz, not_not]
    exact Moments.multiplicity_iff_moments s (fun i => (w i : ℂ)) e (hz.ne_zero hd.ne') hp L
  constructor
  · intro h
    refine ⟨(hm k).mp h.ge, ?_⟩
    by_contra hn
    have hb : k+1 ≤ rootMultiplicity z (numerator s w e) := by
      refine (hm _).mpr fun i hi => ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
      · exact (hm _).mp h.ge i hlt
      · exact hn
    omega
  · rintro ⟨h,hpos⟩
    exact le_antisymm (Nat.le_of_not_gt fun gt =>
      (hm _).mp (Nat.succ_le_of_lt gt) k (Nat.lt_succ_self _) hpos) ((hm k).mpr h)

/-- Denominator multiplicity for J = [0,c]. -/
def order (a m n c d : ℕ) := a / d + m / d + (n / d - (n - (c+1)) / d)

def witness (a m n c d : ℕ) : Prop :=
  ∃ k < min (order a m n c d) s.card, 0 < energy s w e d k

instance (a m n c d : ℕ) : Decidable (witness s w e a m n c d) := by
  unfold witness
  infer_instance

def period (a m n c : ℕ) : ℕ :=
  One.foldLcm (fun d => decide (witness s w e a m n c d)) n

theorem witness_iff {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : IsPrimitiveRoot z d)
    (hp : numerator s w e ≠ 0) (a m n c : ℕ) :
    witness s w e a m n c d ↔
      ∃ k < order a m n c d, atRoot s w e k z ≠ 0 := by
  have hc : rootMultiplicity z (numerator s w e) < s.card :=
    Cutoff.bound s (fun i => (w i : ℂ)) e (hz.ne_zero hd.ne') hp
  have hf := (first s w e hd hz hp _).mp rfl
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨k,(lt_min_iff.mp hk).1,(root_test s w e hd k hz).mp h⟩
  · rintro ⟨k,hk,h⟩
    refine ⟨_,lt_min (lt_of_le_of_lt ?_ hk) hc,hf.2⟩
    exact Nat.le_of_not_gt fun hlt => hf.1 k hlt ((root_test s w e hd k hz).mpr h)

variable {a m n c t : ℕ} {F : PowerSeries ℂ}

/-- Exact positive pole order, with the same cutoff used in the integer test. -/
theorem pole_iff {d u : ℕ} (hd : 0 < d) (hu : 0 < u) (hc : c < n)
    {z : ℂ} (hz : IsPrimitiveRoot z d) (hp : numerator s w e ≠ 0) :
    rootMultiplicity z (den ℂ a m n c) - rootMultiplicity z (numerator s w e) = u ↔
      ∃ k < min (order a m n c d) s.card, order a m n c d = k + u ∧
        (∀ i < k, ¬ 0 < energy s w e d i) ∧ 0 < energy s w e d k := by
  have hden : rootMultiplicity z (den ℂ a m n c) = order a m n c d :=
    den_mult hd hz a m hc
  rw [hden]
  constructor
  · intro h
    have hcut : rootMultiplicity z (numerator s w e) < s.card :=
      Cutoff.bound s (fun i => (w i : ℂ)) e (hz.ne_zero hd.ne') hp
    exact ⟨_,lt_min (by omega) hcut,by omega,(first s w e hd hz hp _).mp rfl⟩
  · rintro ⟨k,_,hk,h⟩
    rw [(first s w e hd hz hp k).mpr h, hk]
    omega

theorem regular_iff {d : ℕ} (hd : 0 < d) (hc : c < n)
    {z : ℂ} (hz : IsPrimitiveRoot z d) (hp : numerator s w e ≠ 0) :
    rootMultiplicity z (den ℂ a m n c) - rootMultiplicity z (numerator s w e) = 0 ↔
      ¬ witness s w e a m n c d := by
  rw [Nat.sub_eq_zero_iff_le, ← not_lt, witness_iff s w e hd hz hp]
  exact not_congr (pole_iff_moment s (fun i => (w i : ℂ)) e hp hd hz hc)

/-- The procedure requires a proper presentation. No pole, cutoff, or
primitive-root assumptions are needed as inputs. -/
theorem period_iff (ha : a ≤ n) (hm : m ≤ n) (hc : c < n) (ht : 0 < t)
    (hp : numerator s w e ≠ 0)
    (hdeg : (numerator s w e).natDegree < (den ℂ a m n c).natDegree)
    (hF : F * (den ℂ a m n c : PowerSeries ℂ) = (numerator s w e : PowerSeries ℂ)) :
    HasPeriod (seq F) t ↔ period s w e a m n c ∣ t := by
  rw [Quasi.hasPeriod_iff_moments s (fun i => (w i : ℂ)) e ha hm hc ht hp rfl hdeg hF,
    period, One.fold_dvd_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro h d hd hl hw
    have hz := Complex.isPrimitiveRoot_exp d hd.ne'
    exact h d _ hd hl hz ((witness_iff s w e hd hz hp a m n c).mp hw)
  · intro h d z hd hl hz hw
    exact h d hd hl ((witness_iff s w e hd hz hp a m n c).mpr hw)

theorem least (ha : a ≤ n) (hm : m ≤ n) (hc : c < n)
    (hp : numerator s w e ≠ 0)
    (hdeg : (numerator s w e).natDegree < (den ℂ a m n c).natDegree)
    (hF : F * (den ℂ a m n c : PowerSeries ℂ) = (numerator s w e : PowerSeries ℂ)) :
    HasPeriod (seq F) (period s w e a m n c) ∧
      ∀ u, HasPeriod (seq F) u → period s w e a m n c ≤ u := by
  have hpos : 0 < period s w e a m n c := One.fold_pos _ _
  refine ⟨(period_iff s w e ha hm hc hpos hp hdeg hF).mpr (dvd_refl _), ?_⟩
  intro u hu
  exact Nat.le_of_dvd hu.1 ((period_iff s w e ha hm hc hu.1 hp hdeg hF).mp hu)

theorem regroup (d f k r : ℕ) (hd : 0 < d) (hf : f ∣ d) :
    ∑ t ∈ Finset.range d with t % f = r, moment s w e d k t = moment s w e f k r := by
  have hmap (i : ι) (hi : i ∈ s.filter (fun i => e i % f = r)) :
      e i % d ∈ (Finset.range d).filter (fun t => t % f = r) := by
    rw [Finset.mem_filter, Nat.mod_mod_of_dvd _ hf]
    exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd), (Finset.mem_filter.mp hi).2⟩
  unfold moment
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => e i % d) hmap]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hi,he⟩ => ⟨⟨hi,?_⟩,he⟩, fun ⟨⟨hi,_⟩,he⟩ => ⟨hi,he⟩⟩
  rw [← Nat.mod_mod_of_dvd (e i) hf, he]
  exact (Finset.mem_filter.mp ht).2

theorem squares (d f k : ℕ) (hd : 0 < d) (hf : f ∣ d) :
    (∑ r ∈ Finset.range d, ∑ t ∈ Finset.range d with r ≡ t [MOD f],
      moment s w e d k r * moment s w e d k t) =
      ∑ r ∈ Finset.range f, moment s w e f k r ^ 2 := by
  have hmap (i : ℕ) (_ : i ∈ Finset.range d) : i % f ∈ Finset.range f :=
    Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hf hd))
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => i % f) hmap]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sq, ← regroup s w e d f k r hd hf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Nat.ModEq, (Finset.mem_filter.mp ht).2, eq_comm (a := r)]

open scoped ArithmeticFunction.Moebius

/-- One residue table at a time suffices. -/
theorem divisor_sum (d k : ℕ) (hd : 0 < d) :
    energy s w e d k =
      ∑ f ∈ d.divisors, ((f : ℤ) * μ (d/f)) *
        ∑ r ∈ Finset.range f, moment s w e f k r ^ 2 := by
  unfold energy
  simp only [Ramanujan.value, Finset.sum_filter, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext r
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [← Finset.mul_sum, ← squares s w e d f k hd (Nat.mem_divisors.mp hf).1]
  simp only [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  split <;> simp [mul_comm]

end PathPeriods.IntegerTest
