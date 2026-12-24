module

public import PathPeriods.ExceptionalNormal

@[expose] public section
noncomputable section

namespace PathPeriods.ExceptionalProduct

open ExceptionalIdeals ExceptionalNormal ExceptionalMap Exceptional Poles
open scoped Classical

variable {a k : ℕ}

/-- Count coefficient arrays before identifying arrays with the same image. -/
def series (p : (Idx a k → ℕ) → Prop) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => ((fibre a k N).filter p).card)

theorem wt_add (u v : Idx a k → ℕ) : wt (u+v) = wt u + wt v := by
  simp only [wt,Pi.add_apply,Nat.mul_add,Finset.sum_add_distrib]

/-- Translation by u counts the excluded orthant in each weight, even below wt u. -/
theorem shift_count (p : (Idx a k → ℕ) → Prop) (u : Idx a k → ℕ)
    (hp : ∀ c, p (c+u) ↔ p c) (N : ℕ) :
    ((((fibre a k N).filter p).filter (fun c => u ≤ c)).card : ℂ) =
      if wt u ≤ N then (((fibre a k (N-wt u)).filter p).card : ℂ) else 0 := by
  have inv (c : Idx a k → ℕ) (h : u ≤ c) : c-u+u = c := by
    funext i
    exact Nat.sub_add_cancel (h i)
  have lower (c : Idx a k → ℕ) (h : u ≤ c) : wt u ≤ wt c := by
    have hw := wt_add (c-u) u
    rw [inv c h] at hw
    omega
  split
  next h =>
    symm
    apply congrArg (fun n : ℕ => (n : ℂ))
    apply Finset.card_bij (fun c _ => c+u)
    · intro c hc
      simp only [Finset.mem_filter,mem_fibre] at hc ⊢
      refine ⟨⟨by rw [wt_add,hc.1,Nat.sub_add_cancel h],(hp c).mpr hc.2⟩,?_⟩
      exact fun i => Nat.le_add_left _ _
    · intro c _ d _ he
      exact add_right_cancel he
    · intro c hc
      simp only [Finset.mem_filter,mem_fibre] at hc
      refine ⟨c-u,Finset.mem_filter.mpr ⟨mem_fibre.mpr ?_,(hp _).mp ?_⟩,inv c hc.2⟩
      · have hw := wt_add (c-u) u
        rw [inv c hc.2,hc.1.1] at hw
        omega
      · rw [inv c hc.2]
        exact hc.1.2
  next h =>
    have h0 : ((fibre a k N).filter p).filter (fun c => u ≤ c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      simp only [Finset.mem_filter,mem_fibre] at hc
      exact h (hc.1.1 ▸ lower c hc.2)
    rw [h0,Finset.card_empty,Nat.cast_zero]

theorem remove (p : (Idx a k → ℕ) → Prop) (u : Idx a k → ℕ)
    (hp : ∀ c, p (c+u) ↔ p c) :
    series p * (factor ℂ (wt u) : PowerSeries ℂ) = series (fun c => p c ∧ ¬u ≤ c) := by
  apply PowerSeries.ext
  intro N
  rw [factor,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X,
    mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',series,series]
  simp only [PowerSeries.coeff_mk]
  rw [← shift_count p u hp,sub_eq_iff_eq_add, add_comm,← Nat.cast_add]
  apply congrArg (fun n : ℕ => (n : ℂ))
  refine (Finset.card_filter_add_card_filter_not (s := (fibre a k N).filter p)
    (fun c => u ≤ c)).symm.trans (congrArg (fun s =>
      (((fibre a k N).filter p).filter (fun c => u ≤ c)).card + Finset.card s) ?_)
  ext c
  simp [and_assoc]

def unit (i : Idx a k) : Idx a k → ℕ := fun j => if j = i then 1 else 0

theorem wt_unit (i : Idx a k) : wt (unit i) = size i := by
  simp [wt,unit]

theorem le_unit (i : Idx a k) (c : Idx a k → ℕ) : unit i ≤ c ↔ 0 < c i := by
  refine ⟨fun h => ?_,fun h j => ?_⟩
  · simpa [unit,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero] using h i
  · by_cases he : j = i
    · subst j
      simpa [unit,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero] using h
    · simp [unit,he]

def uses (s : Finset (Idx a k)) (c : Idx a k → ℕ) : Prop :=
  ∀ j, j ∉ s → c j = 0

theorem step (i : Idx a k) (s : Finset (Idx a k)) :
    series (uses (insert i s)) * (factor ℂ (size i) : PowerSeries ℂ) =
      series (uses (s.erase i)) := by
  have hp (c : Idx a k → ℕ) : uses (insert i s) (c+unit i) ↔ uses (insert i s) c := by
    unfold uses
    constructor <;> intro h j hj <;> have he : j ≠ i := by intro hh; exact hj (hh ▸ Finset.mem_insert_self _ _)
    all_goals simpa [unit,he] using h j hj
  rw [← wt_unit,remove _ _ hp]
  congr 1
  funext c
  rw [le_unit]
  apply propext
  constructor
  · rintro ⟨hc,h0⟩ j hj
    by_cases he : j = i
    · subst j
      omega
    · apply hc
      simp at hj ⊢
      exact ⟨he,fun h => hj he h⟩
  · intro hc
    exact ⟨fun j hj => hc j (fun he => hj (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase he))),
      by rw [hc i (Finset.notMem_erase _ _)]; simp⟩

theorem empty (a k : ℕ) : series (a:=a) (k:=k) (uses ∅) = 1 := by
  apply PowerSeries.ext
  intro N
  rw [series,PowerSeries.coeff_mk,PowerSeries.coeff_one]
  have hn : (fibre a k N).filter (uses ∅) = if N = 0 then {0} else ∅ := by
    ext c
    rw [Finset.mem_filter,mem_fibre]
    have hu : uses ∅ c ↔ c = 0 := by simp [uses,funext_iff]
    rw [hu]
    by_cases h : c = 0
    · subst c
      split <;> simp_all [wt,eq_comm]
    · split <;> simp [h]
  rw [hn]
  split <;> simp

theorem free (s : Finset (Idx a k)) :
    series (uses s) * ((∏ i ∈ s, factor ℂ (size i) : Polynomial ℂ) : PowerSeries ℂ) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [empty]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Polynomial.coe_mul,← mul_assoc,step,Finset.erase_eq_of_notMem hi,ih]

def pair (a k : ℕ) : Idx a k → ℕ := unit lhs + unit rhs

theorem pair_weight (a k : ℕ) : wt (pair a k) = S a k := by
  rw [pair,wt_add,wt_unit,wt_unit]
  unfold S
  simp only [size]

theorem pair_le (c : Idx a k → ℕ) :
    ¬pair a k ≤ c ↔ ExceptionalNormal.Normal c := by
  have he : pair a k ≤ c ↔ 0 < c lhs ∧ 0 < c rhs := by
    constructor
    · intro h
      have l := h lhs
      have r := h rhs
      simp [pair,unit,lhs,rhs] at l r ⊢
      omega
    · rintro ⟨l,r⟩ i
      by_cases hl : i = lhs
      · subst i
        simp [pair,unit,lhs,rhs] at l ⊢
        omega
      by_cases hr : i = rhs
      · subst i
        simp [pair,unit,lhs,rhs] at r ⊢
        omega
      simp [pair,unit,hl,hr]
  rw [he,ExceptionalNormal.Normal]
  omega

theorem subtract_once (a k : ℕ) :
    weak a k = series (uses (Finset.univ : Finset (Idx a k))) *
      (factor ℂ (S a k) : PowerSeries ℂ) := by
  have h (c : Idx a k → ℕ) : uses Finset.univ c := by simp [uses]
  rw [← pair_weight,remove _ _ (fun c => iff_of_true (h _) (h _))]
  have hs : (fun c : Idx a k → ℕ => uses Finset.univ c ∧ ¬pair a k ≤ c) = ExceptionalNormal.Normal := by
    funext c
    exact propext (by rw [pair_le,and_iff_right (h c)])
  rw [hs]
  apply PowerSeries.ext
  intro N
  rw [count,series,PowerSeries.coeff_mk]

def denom (a k : ℕ) :=
  Q ℂ a * Q ℂ k * factor ℂ 1 * factor ℂ (a+2) * factor ℂ (k+2) * factor ℂ (S a k-1)

theorem factors (a k : ℕ) :
    ∏ i : Idx a k, factor ℂ (gen i).card = denom a k := by
  simp only [cardinality,Fintype.prod_sum_type,Fintype.prod_bool,size]
  have h (n : ℕ) : (∏ i : Fin n, factor ℂ (i.val+1)) = Q ℂ n :=
    Fin.prod_univ_eq_prod_range (fun i => factor ℂ (i+1)) n
  rw [h,h,denom, show S a k - 1 = a+2+k+1 by unfold S; omega]
  ac_rfl

/-- Derived directly from the ideal indicators, with all multiplicities. -/
theorem product (a k : ℕ) :
    weak a k * (denom a k : PowerSeries ℂ) = (factor ℂ (S a k) : PowerSeries ℂ) := by
  have h := factors a k
  simp only [cardinality] at h
  rw [subtract_once,← h,mul_right_comm,free,one_mul]

/-- Compare the result with the independent two-arm encoding. -/
theorem agree (a k : ℕ) : weak a k = ExceptionalCount.path a k := by
  have hn : denom a k ≠ 0 := by
    rw [← factors]
    apply Finset.prod_ne_zero_iff.mpr
    exact fun i _ => factor_ne_zero (Finset.card_pos.mpr (good i).1)
  apply mul_right_cancel₀ (show (denom a k : PowerSeries ℂ) ≠ 0 from
    fun h => hn (Polynomial.coe_eq_zero_iff.mp h))
  rw [product]
  exact (ExceptionalCount.formula a k).symm

theorem label_count (a k N : ℕ) :
    ((fibre a k N).filter ExceptionalNormal.Normal).card = (ExceptionalCount.labels a k N).card := by
  have he := count a k N
  rw [agree,ExceptionalCount.coeff_labels] at he
  exact Nat.cast_injective (R := ℂ) he.symm

end PathPeriods.ExceptionalProduct
