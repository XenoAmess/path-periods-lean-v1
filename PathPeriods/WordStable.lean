module

public import PathPeriods.WordShort
public import PathPeriods.WordWindow
public import PathPeriods.WordAbove
public import PathPeriods.WordPoleHit

@[expose] public section
noncomputable section

namespace PathPeriods.WordStable

open Polynomial Word WordSub WordFull

/-- The only analytic assumption in the stability reduction. It suffices
to have one primitive root per large order with a distant residue. -/
def Far (w : W) (n : ℕ) : Prop :=
  ∀ d : ℕ, 3*w.length^2 < d → w.length < n%d → n%d + w.length < d →
    ∃ z : ℂ, IsPrimitiveRoot z d ∧ (WordCut.H w n).eval z ≠ 0

private theorem far_period {a d : ℕ} {w : W} (h : Far w (a+w.length+1))
    (ha : d ≤ a) (hd : 3*w.length^2 < d)
    (hl : w.length < (a+w.length+1)%d) (hr : (a+w.length+1)%d+w.length < d) :
    d ∣ T a w := by
  obtain ⟨z,hz,hne⟩ := h d hd hl hr
  have hp : 0 < d := by omega
  exact WordValuation.hit_dvd hp (WordPoleHit.hit w a d hp z hz hne (.inl ha))

theorem negative (b : Bool) (v : W) (n s d : ℕ) (z : ℂ)
    (hn : v.length+1 < n) (hs : 0 < s) (hd : s+(v.length+1) < d)
    (hz : IsPrimitiveRoot z d) (he : z^(n+s) = 1)
    (hφ : (v.length+1)*(v.length+2)+2*(v.length+1)*s < 2*d.totient)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v))) :
    (WordCut.H ((false,b)::v) n).eval z ≠ 0 := by
  intro h
  have hh := (WordShort.negative ((false,b)::v) n s d z hn hs hd hz he hφ).mp h
  apply hw
  apply ((WordIdentity.classify b v (-(s : ℤ))).mp ?_).2
  simpa [Root, hs] using hh

theorem safe (b : Bool) (v : W) (a d : ℕ)
    (ha : d ≤ a) (h : WordWindow.Safe (v.length+1) (a+(v.length+1)+1) d)
    (hφ : d ≤ 2*d.totient)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)))
    (hf : Far ((false,b)::v) (a+(v.length+1)+1)) :
    d ∣ T a ((false,b)::v) := by
  let n := a+(v.length+1)+1
  obtain ⟨hd,h⟩ := h
  have hp : 0 < d := by omega
  have hn : v.length+1 < n := by omega
  let z := Complex.exp (2*Real.pi*Complex.I/d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hp.ne'
  rcases h with ⟨hl,hr⟩ | ⟨hl,hg⟩ | ⟨s,hs,hsm,he,hg⟩
  · exact far_period hf ha hd hl hr
  · apply WordValuation.hit_dvd hp
    apply WordPoleHit.hit _ a d hp z hz _ (.inl ha)
    have he : z^n = z^(n%d) := by
      conv_lhs => rw [← Nat.mod_add_div n d, pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
    exact WordShort.positive b v n _ d z hn hl hz he (by nlinarith)
  · apply WordValuation.hit_dvd hp
    apply WordPoleHit.hit _ a d hp z hz _ (.inl ha)
    have heq : z^(n+s) = 1 := by rw [show n+s = 2*d from he, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    exact negative b v n s d z hn hs (by nlinarith) hz heq (by nlinarith) hw

/-- Every prime power above a must come from a single complementary cut. -/
theorem above (b : Bool) (v : W) (a d : ℕ) (ha : 6*(v.length+1)^2 ≤ a)
    (hd : a < d) (hφ : d ≤ 2*d.totient)
    (hs : ∃ j, Word.size (signs a ((false,b)::v)) j ∧ d ∣ j) :
    d ∣ T a ((false,b)::v) := by
  let n := a+(v.length+1)+1
  have hm : v.length+1+1 < a := by nlinarith
  have hp : 0 < d := by omega
  obtain ⟨j,hj,he⟩ := WordAbove.above ((false,b)::v) a d hm hd hs
  have hz := Complex.isPrimitiveRoot_exp d hp.ne'
  let z := Complex.exp (2*Real.pi*Complex.I/d)
  have hn : z^n = z^j := by
    rw [show n = d+j from he.symm, pow_add, show z^d = 1 from hz.pow_eq_one, one_mul]
  exact WordValuation.hit_dvd hp (WordPoleHit.hit _ a _ hp _ hz
    (WordShort.positive b v n j d z (by omega) (WordCut.le (w := (false,b)::v) hj) hz hn (by nlinarith))
    (.inr ⟨j,hj,he⟩))

theorem stable (b : Bool) (v : W) (a : ℕ) (hm : 2 ≤ v.length+1)
    (ha : 6*(v.length+1)^2 ≤ a)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)))
    (hf : Far ((false,b)::v) (a+(v.length+1)+1)) :
    T a ((false,b)::v) = D (signs a ((false,b)::v)) := by
  apply WordPoleHit.eq_of_powers
  intro p i hp hi hs
  have hφ := WordCyclo.prime_half hp hi
  by_cases hd : p^i ≤ a
  · exact WordWindow.retain hm ha hd (pow_pos hp.pos _)
      (fun _ hba hbl hl hr => far_period hf hba hbl hl hr)
      (fun h => safe b v a _ hd h hφ hw hf)
  exact above b v a _ ha (by omega) hφ hs

/-- A one-edge suffix has a single complementary cut. -/
theorem one (b : Bool) (a : ℕ) (ha : 6 ≤ a) :
    T a [(false,b)] = D (signs a [(false,b)]) := by
  apply WordPoleHit.eq_of_powers
  intro p i hp _ hs
  have hd : 0 < p^i := pow_pos hp.pos _
  have hz := Complex.isPrimitiveRoot_exp (p^i) hd.ne'
  apply WordValuation.hit_dvd hd
  refine WordPoleHit.hit _ _ _ hd _ hz ?_ ?_
  · simpa [WordCut.H, WordCut.R, cuts] using
      WordNonneg.coeff_zero [(false,b)] (hz.ne_zero hd.ne')
  · exact or_iff_not_imp_left.mpr (fun h => WordAbove.above _ a _
      (by simp; omega) (by omega) hs)

/-- Under the large-residue estimate, all remaining markings have
exactly the period dictated by the unit slice. -/
theorem marked (b : Bool) (v : W) (a : ℕ)
    (ha : 6*(v.length+1)^2 ≤ a)
    (hw : ¬ (InFirst ((false,b)::v) ∨ InSecond ((false,b)::v)))
    (hf : Far ((false,b)::v) (a+(v.length+1)+1)) (t : ℕ) :
    Quasi.HasPeriod (Quasi.seq (F a ((false,b)::v))) t ↔
      0 < t ∧ D (signs a ((false,b)::v)) ∣ t := by
  rw [period_iff]
  by_cases hm : 2 ≤ v.length+1
  · rw [stable b v a hm ha hw hf]
  have h : v = [] := List.length_eq_zero_iff.mp (by omega)
  subst v
  rw [one b a (by simpa using ha)]

theorem weak_case (v : List Bool) (a : ℕ)
    (ha : 6*(v.length+1)^2 ≤ a) (hw : Inversions.I (false::v) ≠ 1)
    (hf : Far (Word.weak (false::v)) (a+(v.length+1)+1)) (t : ℕ) :
    Quasi.HasPeriod (Quasi.seq (F a (Word.weak (false::v)))) t ↔
      0 < t ∧ D (signs a (Word.weak (false::v))) ∣ t := by
  have h : ¬ (InFirst (Word.weak (false::v)) ∨ InSecond (Word.weak (false::v))) := by
    intro hh
    apply hw
    exact ((WordField.weak_iff v (-1)).mp ((WordField.classify false (Word.weak v) (-1)).mpr
      ⟨rfl,hh⟩)).2
  have he : (Word.weak v).length = v.length := by simp [Word.weak]
  exact marked false (Word.weak v) a (by rwa [he]) h (by rwa [he]) t

end PathPeriods.WordStable
