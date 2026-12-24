module

public import PathPeriods.WordTransfer
public import PathPeriods.WordValuation

@[expose] public section
noncomputable section

namespace PathPeriods.WordCoefficient

open Word WordCut WordTransfer WordNonneg Polynomial ThreeNumerator WordMoments

def integral (w : W) : Polynomial ℤ[X] :=
  ∑ j ∈ cuts w, C (GZ (w.length-j) j * BZ w j) * X^(w.length-j)

private theorem map_int (p : ℤ[X]) :
    Polynomial.mapRingHom (Int.castRingHom ℂ) p = p.map (Int.castRingHom ℂ) := rfl

theorem lift_int (w : W) :
    (integral w).map (Polynomial.mapRingHom (Int.castRingHom ℂ)) = cleared w := by
  simp only [integral,cleared,A,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,map_int,map_GZ,map_BZ]

theorem coeff (w : W) (e : ℕ) :
    (integral w).coeff e =
      if e ≤ w.length ∧ w.length-e ∈ cuts w then GZ e (w.length-e) * BZ w (w.length-e)
      else 0 := by
  rw [integral,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem _ h.2]
    · rw [Nat.sub_sub_self h.1,ite_eq_left rfl]
    · intro i hi hne
      have := WordCut.le hi
      rw [ite_eq_right (by omega : ¬e = w.length-i)]
  next h =>
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : ¬e = w.length-j := by
      intro he
      apply h
      rw [he,Nat.sub_sub_self (WordCut.le hj)]
      exact ⟨Nat.sub_le _ _,hj⟩
    rw [ite_eq_right hne]

/-- Side lengths (e,m-e) give the Gaussian binomial with top index m. -/
theorem gaussian (w : W) (e : ℕ) : GZ e (w.length-e) ∣ (integral w).coeff e := by
  rw [coeff]
  split
  · exact dvd_mul_right _ _
  · exact dvd_zero _

theorem at_cut (w : W) {j : ℕ} (hj : j ∈ cuts w) :
    (cleared w).coeff (w.length-j) = A w j := by
  rw [← lift_int,coeff_map,coeff,Nat.sub_sub_self (WordCut.le hj),
    ite_eq_left ⟨Nat.sub_le _ _,hj⟩,map_int,Polynomial.map_mul,
    map_GZ,map_BZ]
  rfl

theorem locations (w : W) (e : ℕ) :
    (e ≤ w.length ∧ w.length-e ∈ cuts w) ↔
      e = w.length ∨ ∃ b, w[e]? = some (true,b) := by
  induction w generalizing e with
  | nil => simp [cuts]
  | cons h w ih =>
    obtain ⟨s,b⟩ := h
    cases e with
    | zero =>
      have hn : w.length+1 ∉ cuts w := by intro h; have := WordCut.le h; omega
      cases s <;> simp [cuts,hn]
    | succ e =>
      have hn : w.length-e ≠ w.length+1 := by omega
      cases s <;> simp [cuts,hn,ih]

theorem support (w : W) (e : ℕ) :
    (cleared w).coeff e ≠ 0 ↔ e = w.length ∨ ∃ b, w[e]? = some (true,b) := by
  rw [← locations]
  constructor
  · intro hn
    by_contra he
    rw [← lift_int,coeff_map,coeff,ite_eq_right he,map_zero] at hn
    exact hn rfl
  · rintro ⟨he,hj⟩
    have hh := at_cut w hj
    rw [Nat.sub_sub_self he] at hh
    rw [hh]
    exact A_ne_zero _ _

private theorem top_B (w : W) :
    ∃ r : ℕ, B w 0 = X^r ∨ B w 0 = -(X^r) := by
  induction w with
  | nil => exact ⟨0,Or.inl (by simp [B])⟩
  | cons e v ih =>
    obtain ⟨s,b⟩ := e
    obtain ⟨r,h⟩ := ih
    cases s with
    | false =>
      refine ⟨(v.length+1)*b.toNat+r,?_⟩
      rcases h with h|h <;> simp [B,h,pow_add]
    | true =>
      refine ⟨(v.length+1)*(!b).toNat+r,?_⟩
      rcases h with h|h <;> simp [B,h,pow_add]

theorem top (w : W) :
    ∃ r : ℕ, (cleared w).coeff w.length = X^r ∨ (cleared w).coeff w.length = -(X^r) := by
  have he := at_cut w (zero_mem w)
  rw [Nat.sub_zero,A,SingleGaussian.G_zero_right,one_mul] at he
  rw [he]
  exact top_B w

end PathPeriods.WordCoefficient
