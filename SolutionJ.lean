module

public import PathPeriods.ExceptionalIdeals
public import PathPeriods.ExceptionalMap
public import PathPeriods.ExceptionalNormal
public import PathPeriods.ExceptionalProduct

@[expose] public section
noncomputable section

namespace PathPeriods.ExceptionalIdeals

open Geometry ExceptionalGeometry
variable {a k : ℕ}

theorem verifyJ_mem (i : Idx a k) (v : V a k) :
    v ∈ gen i ↔ (ends i).1 ≤ v.val+1 ∧ v.val+1 ≤ (ends i).2 :=
  mem i v

theorem verifyJ_injective : Function.Injective (gen (a:=a) (k:=k)) :=
  injective

theorem verifyJ_exhaustive {I : Finset (V a k)} (h : Good I) : ∃ i : Idx a k, gen i = I :=
  exhaustive h

theorem verifyJ_cardinality (i : Idx a k) : (gen i).card = size i :=
  cardinality i

theorem verifyJ_sizes (a k : ℕ) :
    ∃ e : Idx a k ≃ {I : Finset (V a k) // Good I}, ∀ i, (e i).val.card = size i :=
  sizes a k

theorem verifyJ_union_inter (a k : ℕ) :
    gen (a:=a) (k:=k) lhs ∪ gen rhs = gen whole ∧
    gen (a:=a) (k:=k) lhs ∩ gen rhs = gen valley :=
  union_inter a k

theorem verifyJ_cross_iff (i j : Idx a k) :
    Cross i j ↔ (i = lhs ∧ j = rhs) ∨ (i = rhs ∧ j = lhs) :=
  cross_iff i j

end PathPeriods.ExceptionalIdeals

namespace PathPeriods.ExceptionalMap

open ExceptionalIdeals ExceptionalGeometry
open scoped Classical
variable {a k : ℕ}
variable {R : Type} [AddCommMonoid R]

theorem verifyJ_kernel (c : Idx a k → ℝ) :
    image c = 0 ↔ ∃ r : ℝ, c = relation r :=
  kernel c

theorem verifyJ_feasible (c : Idx a k → ℕ) : Label (image c) :=
  feasible c

theorem verifyJ_weight (c : Idx a k → ℕ) :
    ∑ v, image c v = ∑ i, size i * c i :=
  weight c

end PathPeriods.ExceptionalMap

namespace PathPeriods.ExceptionalNormal

open ExceptionalIdeals ExceptionalGeometry ExceptionalMap
open scoped Classical
variable {a k : ℕ}

theorem verifyJ_normal (p : V a k → ℕ) : Normal (recover p) :=
  normal p

theorem verifyJ_image_recover {p : V a k → ℕ} (hp : Label p) : image (recover p) = p :=
  image_recover hp

theorem verifyJ_recover_image (c : Idx a k → ℕ) : recover (image c) = reduce c :=
  recover_image c

theorem verifyJ_same (c : Idx a k → ℕ) : image (reduce c) = image c :=
  same c

theorem verifyJ_fixed {c : Idx a k → ℕ} (hc : Normal c) : recover (image c) = c :=
  fixed hc

theorem verifyJ_unique (p : V a k → ℕ) :
    Label p ↔ ∃! c : Idx a k → ℕ, Normal c ∧ image c = p :=
  unique p

theorem verifyJ_wt_le (c : Idx a k → ℕ) (i : Idx a k) : c i ≤ wt c :=
  wt_le c i

theorem verifyJ_mem_fibre {c : Idx a k → ℕ} {N : ℕ} :
    c ∈ fibre a k N ↔ wt c = N :=
  mem_fibre

theorem verifyJ_count (a k N : ℕ) :
    PowerSeries.coeff N (weak a k) = (((fibre a k N).filter Normal).card : ℂ) :=
  count a k N

end PathPeriods.ExceptionalNormal

namespace PathPeriods.ExceptionalProduct

open ExceptionalIdeals ExceptionalNormal ExceptionalMap Exceptional Poles
open scoped Classical
variable {a k : ℕ}

theorem verifyJ_wt_add (u v : Idx a k → ℕ) : wt (u+v) = wt u + wt v :=
  wt_add u v

theorem verifyJ_shift_count (p : (Idx a k → ℕ) → Prop) (u : Idx a k → ℕ)
    (hp : ∀ c, p (c+u) ↔ p c) (N : ℕ) :
    ((((fibre a k N).filter p).filter (fun c => u ≤ c)).card : ℂ) =
      if wt u ≤ N then (((fibre a k (N-wt u)).filter p).card : ℂ) else 0 :=
  shift_count p u hp N

theorem verifyJ_remove (p : (Idx a k → ℕ) → Prop) (u : Idx a k → ℕ)
    (hp : ∀ c, p (c+u) ↔ p c) :
    series p * (factor ℂ (wt u) : PowerSeries ℂ) = series (fun c => p c ∧ ¬u ≤ c) :=
  remove p u hp

theorem verifyJ_wt_unit (i : Idx a k) : wt (unit i) = size i :=
  wt_unit i

theorem verifyJ_le_unit (i : Idx a k) (c : Idx a k → ℕ) : unit i ≤ c ↔ 0 < c i :=
  le_unit i c

theorem verifyJ_step (i : Idx a k) (s : Finset (Idx a k)) :
    series (uses (insert i s)) * (factor ℂ (size i) : PowerSeries ℂ) =
      series (uses (s.erase i)) :=
  step i s

theorem verifyJ_empty (a k : ℕ) : series (a:=a) (k:=k) (uses ∅) = 1 :=
  empty a k

theorem verifyJ_free (s : Finset (Idx a k)) :
    series (uses s) * ((∏ i ∈ s, factor ℂ (size i) : Polynomial ℂ) : PowerSeries ℂ) = 1 :=
  free s

theorem verifyJ_pair_weight (a k : ℕ) : wt (pair a k) = S a k :=
  pair_weight a k

theorem verifyJ_pair_le (c : Idx a k → ℕ) :
    ¬pair a k ≤ c ↔ ExceptionalNormal.Normal c :=
  pair_le c

theorem verifyJ_subtract_once (a k : ℕ) :
    weak a k = series (uses (Finset.univ : Finset (Idx a k))) *
      (factor ℂ (S a k) : PowerSeries ℂ) :=
  subtract_once a k

theorem verifyJ_factors (a k : ℕ) :
    ∏ i : Idx a k, factor ℂ (gen i).card = denom a k :=
  factors a k

theorem verifyJ_product (a k : ℕ) :
    weak a k * (denom a k : PowerSeries ℂ) = (factor ℂ (S a k) : PowerSeries ℂ) :=
  product a k

theorem verifyJ_agree (a k : ℕ) : weak a k = ExceptionalCount.path a k :=
  agree a k

theorem verifyJ_label_count (a k N : ℕ) :
    ((fibre a k N).filter ExceptionalNormal.Normal).card = (ExceptionalCount.labels a k N).card :=
  label_count a k N

end PathPeriods.ExceptionalProduct
