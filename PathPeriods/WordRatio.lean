module

public import PathPeriods.WordFar

@[expose] public section
noncomputable section

namespace PathPeriods.WordRatio

open Word WordFull
open scoped Classical

/-- Only supported orders contribute to the comparison. -/
def Missing (a : ℕ) (w : W) (d : ℕ) : Prop :=
  (∃ j, Word.size (signs a w) j ∧ d ∣ j) ∧ ¬ hit a w d

/-- The order profile common to both exceptional families in the long range. -/
def Profile (a : ℕ) (w : W) : Prop :=
  ∀ d, Missing a w d ↔ a+w.length+2 = 2*d

variable {a d p i : ℕ} {w : W}

/-- Every positive length through a occurs as an initial interval size. -/
theorem initial_size (w : W) (hd : 0 < d) (hu : d ≤ a) : Word.size (signs a w) d := by
  rw [show signs a w = List.replicate a true ++ w.map Prod.fst by simp [signs, prepend]]
  refine ⟨0,d-1,Nat.zero_le _,by simp; omega,.inl rfl,.inr ?_,by omega⟩
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
    ite_eq_left (by omega)]

theorem profile (ha : 2*(w.length+1) ≤ a)
    (h : ∀ d, 0 < d → (∃ j, Word.size (signs a w) j ∧ d ∣ j) →
      (hit a w d ↔ a+w.length+2 ≠ 2*d)) : Profile a w := by
  intro d
  constructor
  · rintro ⟨hs,hn⟩
    have hd : 0 < d := by
      obtain ⟨j,hj,hdiv⟩ := hs
      exact Nat.pos_of_dvd_of_pos hdiv (WordGeometry.size_bounds hj).1
    exact of_not_not fun hne => hn ((h d hd hs).mpr hne)
  · intro he
    have hs : ∃ j, Word.size (signs a w) j ∧ d ∣ j :=
      ⟨d,initial_size w (by omega) (by omega),dvd_refl _⟩
    exact ⟨hs,fun hh => ((h d (by omega) hs).mp hh) he⟩

theorem parity (h : Profile a w) (d : ℕ) :
    Missing a w d ↔ Odd (a+w.length+1) ∧ d = (a+w.length+2)/2 := by
  rw [h d, Nat.odd_iff]
  omega

/-- No larger multiple of the missing order fits in the path. -/
private theorem not_dvd (h : Profile a w) (hp : Nat.Prime p) (hi : 0 < i)
    (he : a+w.length+2 = 2*p^i) : ¬ p^i ∣ T a w := by
  intro hdiv
  have hp' : One.Prime p := ⟨hp.one_lt, hp.eq_one_or_self_of_dvd⟩
  obtain ⟨k,hk,hl,hh,hd⟩ := One.power_fold hp' hi hdiv
  have heq : k = p^i := Nat.eq_of_dvd_of_lt_two_mul hk.ne' hd (by omega)
  subst k
  exact ((h _).mpr he).2 (of_decide_eq_true hh)

/-- The missing order is restored after multiplication of the period by p. -/
theorem prime (h : Profile a w) (hp : Nat.Prime p) (hi : 0 < i)
    (he : a+w.length+2 = 2*p^i) : D (signs a w) = p * T a w := by
  have hm := (h _).mpr he
  have hdiv : D (signs a w) ∣ p * T a w := by
    apply (WordGeometry.D_dvd_iff _ _).mpr
    intro j hj
    have hjp := (WordGeometry.size_bounds hj).1
    by_cases hh : hit a w j
    · exact dvd_mul_of_dvd_right (WordValuation.hit_dvd hjp hh) _
    have hj' := (h j).mp ⟨⟨j,hj,dvd_refl _⟩,hh⟩
    have eq : j = p^i := by omega
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hlt : p^e < p^(e+1) := pow_lt_pow_right₀ hp.one_lt (by omega)
    rw [eq, pow_succ', mul_dvd_mul_iff_left hp.ne_zero]
    apply WordValuation.hit_dvd (pow_pos hp.pos _)
    by_contra hn
    have hl := (h (p^e)).mp ⟨⟨j,hj,by rw [eq,pow_succ]; exact dvd_mul_right _ _⟩,hn⟩
    exact (ne_of_lt hlt) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hl.symm.trans he))
  obtain ⟨r,hr⟩ := T_dvd_D a w
  rw [hr, Nat.mul_comm p, Nat.mul_dvd_mul_iff_left (T_pos _ _)] at hdiv
  rcases hp.eq_one_or_self_of_dvd _ hdiv with h1 | h1
  · obtain ⟨j,hj,hj'⟩ := hm.1
    have ht := dvd_trans hj' (WordGeometry.size_dvd_D hj)
    rw [hr,h1,mul_one] at ht
    exact (not_dvd h hp hi he ht).elim
  · rw [hr,h1,Nat.mul_comm]

/-- Every prime power of the geometric denominator is retained unless
it is itself the missing order. -/
theorem otherwise (h : Profile a w)
    (hn : ¬ ∃ p i : ℕ, Nat.Prime p ∧ 0 < i ∧ a+w.length+2 = 2*p^i) :
    T a w = D (signs a w) := by
  apply WordPoleHit.eq_of_powers
  intro p i hp hi hs
  apply WordValuation.hit_dvd (pow_pos hp.pos _)
  by_contra hh
  exact hn ⟨p,i,hp,hi,(h _).mp ⟨hs,hh⟩⟩

theorem ratio (h : Profile a w) :
    (∀ p i : ℕ, Nat.Prime p → 0 < i → a+w.length+1 = 2*p^i-1 →
      D (signs a w) / T a w = p) ∧
    ((¬ ∃ p i : ℕ, Nat.Prime p ∧ 0 < i ∧ a+w.length+1 = 2*p^i-1) →
      D (signs a w) / T a w = 1) := by
  constructor
  · intro p i hp hi he
    exact Nat.div_eq_of_eq_mul_left (T_pos _ _) (prime h hp hi (by omega))
  · intro hn
    have he := otherwise h (by
      rintro ⟨p,i,hp,hi,he⟩
      exact hn ⟨p,i,hp,hi,by omega⟩)
    rw [← he,Nat.div_self (T_pos _ _)]

end PathPeriods.WordRatio
