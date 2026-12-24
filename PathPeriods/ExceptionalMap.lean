module

public import PathPeriods.ExceptionalIdeals
public import PathPeriods.ExceptionalCount

@[expose] public section
noncomputable section

namespace PathPeriods.ExceptionalMap

open ExceptionalIdeals ExceptionalGeometry
open scoped Classical

variable {a k : ℕ}

abbrev x (a k : ℕ) : V a k := ⟨a,by omega⟩
abbrev z (a k : ℕ) : V a k := ⟨a+1,by omega⟩
abbrev y (a k : ℕ) : V a k := ⟨a+2,by omega⟩
abbrev lo (j : Fin a) : V a k := ⟨j.val,by omega⟩
abbrev li (j : Fin a) : V a k := ⟨j.val+1,by omega⟩
abbrev ro (j : Fin k) : V a k := ⟨a+2+k-j.val,by omega⟩
abbrev ri (j : Fin k) : V a k := ⟨a+2+k-(j.val+1),by omega⟩

/-- Sum of the actual ideal indicators with the given coefficients. -/
def image {R : Type} [AddCommMonoid R] (c : Idx a k → R) (v : V a k) :=
  ∑ i, if v ∈ gen i then c i else 0

variable {R : Type} [AddCommMonoid R]

private theorem gap (c : Idx a k → R) (i : Idx a k) (v w : V a k)
    (h : ∀ j : Idx a k, v ∈ gen j ↔ w ∈ gen j ∨ j = i) (hw : w ∉ gen i) :
    image c v = image c w + c i := by
  have ee (j : Idx a k) :
      (if v ∈ gen j then c j else 0) =
        (if w ∈ gen j then c j else 0) + (if j = i then c j else 0) := by
    by_cases hj : j = i
    · subst j
      simp [h,hw]
    · simp [h,hj]
  simp only [image,ee,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem left (c : Idx a k → R) (j : Fin a) :
    image c (lo j) = image c (li j) + c (pre j) := by
  apply gap
  · intro i
    rcases i with u|u|b|b <;> try cases b
    all_goals simp [mem,lo,li,pre,ends,Fin.ext_iff]
    all_goals omega
  · simp [mem,li,ends]

theorem right (c : Idx a k → R) (j : Fin k) :
    image c (ro j) = image c (ri j) + c (suf j) := by
  apply gap
  · intro i
    rcases i with u|u|b|b <;> try cases b
    all_goals simp [mem,ro,ri,suf,ends,Fin.ext_iff]
    all_goals omega
  · simp [mem,ri,ends]
    omega

private theorem core (c : Idx a k → R) (v : V a k) (hl : a ≤ v.val) (hu : v.val ≤ a+2) :
    image c v = (if v ∈ gen lhs then c lhs else 0) + (if v ∈ gen rhs then c rhs else 0) +
      (if v ∈ gen valley then c valley else 0) + (if v ∈ gen whole then c whole else 0) := by
  have hp (j : Fin a) : v ∉ gen (pre j) := by simp [mem,ends]; omega
  have hs (j : Fin k) : v ∉ gen (suf j) := by simp [mem,ends]; omega
  rw [image,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_bool,Fintype.sum_bool]
  simp only [show ∀ j : Fin a, v ∉ gen (Sum.inl j) from hp,
    show ∀ j : Fin k, v ∉ gen (Sum.inr (Sum.inl j)) from hs,ite_false,
    Finset.sum_const_zero,zero_add,lhs,rhs,whole,valley]
  ac_rfl

theorem middle (c : Idx a k → R) :
    image c (x a k) = c lhs + c whole ∧
    image c (y a k) = c rhs + c whole ∧
    image c (z a k) = c lhs + c rhs + c valley + c whole := by
  rw [core c (x a k) (by simp) (by simp),
      core c (y a k) (by simp) (by simp),
      core c (z a k) (by simp) (by simp)]
  simp [mem,x,y,z,ends,show a ≤ a+2+k by omega,show a < a+2+k by omega]

omit [AddCommMonoid R] in
/-- Read a vector from the three central entries and steps out along both arms. -/
theorem propagate {f g : V a k → R}
    (hx : f (x a k) = g (x a k)) (hy : f (y a k) = g (y a k))
    (hz : f (z a k) = g (z a k))
    (hl : ∀ j : Fin a, f (li j) = g (li j) → f (lo j) = g (lo j))
    (hr : ∀ j : Fin k, f (ri j) = g (ri j) → f (ro j) = g (ro j)) :
    f = g := by
  funext v
  suffices ∀ d : ℕ, ∀ w : V a k, a ≤ w.val+d → w.val ≤ a+2+d → f w = g w by
    exact this (a+k) v (by omega) (by omega)
  intro d
  induction d with
  | zero =>
    intro w hw hw'
    rcases show w = x a k ∨ w = y a k ∨ w = z a k by
      simp only [Fin.ext_iff,x,y,z]; omega with h|h|h
    · exact h.symm ▸ hx
    · exact h.symm ▸ hy
    · exact h.symm ▸ hz
  | succ d ih =>
    intro w hw hw'
    by_cases he : w.val < a
    · let j : Fin a := ⟨w.val,he⟩
      have hh := hl j (ih _ (by simp only [j]; omega) (by simp only [j]; omega))
      exact hh
    by_cases hf : a+2 < w.val
    · let j : Fin k := ⟨a+2+k-w.val,by omega⟩
      have hh := hr j (ih _ (by simp only [j]; omega) (by simp only [j]; omega))
      have eq : ro (a:=a) j = w := Fin.ext (by simp only [j]; omega)
      rwa [eq] at hh
    exact ih w (by omega) (by omega)

def relation (r : ℝ) : Idx a k → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => r
  | .inr (.inr (.inr _)) => -r

/-- The full real kernel is spanned by lhs + rhs - valley - whole. -/
theorem kernel (c : Idx a k → ℝ) :
    image c = 0 ↔ ∃ r : ℝ, c = relation r := by
  obtain ⟨hx,hy,hz⟩ := middle c
  constructor
  · intro h
    rw [h,Pi.zero_apply] at hx hy hz
    refine ⟨c lhs,?_⟩
    funext i
    rcases i with j|j|b|b
    · have hh := left c j
      rw [h,Pi.zero_apply,Pi.zero_apply,zero_add] at hh
      exact hh.symm
    · have hh := right c j
      rw [h,Pi.zero_apply,Pi.zero_apply,zero_add] at hh
      exact hh.symm
    · cases b
      · rfl
      · change c rhs = c lhs
        linarith
    · cases b
      · change c valley = - c lhs
        linarith
      · change c whole = - c lhs
        linarith
  · rintro ⟨r,rfl⟩
    apply propagate
    · rw [hx]
      simp [relation]
    · rw [hy]
      simp [relation]
    · rw [hz]
      simp [relation]
    · intro j hj
      rw [left,hj]
      simp [relation]
    · intro j hj
      rw [right,hj]
      simp [relation]

def Label (p : V a k → ℕ) : Prop := ∀ i j, edge a k i j → p j ≤ p i

theorem feasible (c : Idx a k → ℕ) : Label (image c) := by
  intro i j he
  apply Finset.sum_le_sum
  intro u _
  by_cases hj : j ∈ gen u
  · simp [hj,(good u).2.1 i j he hj]
  · simp [hj]

theorem weight (c : Idx a k → ℕ) :
    ∑ v, image c v = ∑ i, size i * c i := by
  unfold image
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const,smul_eq_mul]
  have hf : Finset.univ.filter (fun v => v ∈ gen i) = gen i := by ext; simp
  rw [hf,cardinality]

end PathPeriods.ExceptionalMap
