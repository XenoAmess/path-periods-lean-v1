module

public import PathPeriods.ExceptionalMap
public import PathPeriods.IdealCount

@[expose] public section
noncomputable section

namespace PathPeriods.ExceptionalNormal

open ExceptionalIdeals ExceptionalGeometry ExceptionalMap
open scoped Classical

variable {a k : ℕ}

/-- A normal expression never uses both of the incomparable overlapping ideals. -/
def Normal (c : Idx a k → ℕ) : Prop := c lhs = 0 ∨ c rhs = 0

def recover (p : V a k → ℕ) : Idx a k → ℕ
  | .inl j => p (lo j) - p (li j)
  | .inr (.inl j) => p (ro j) - p (ri j)
  | .inr (.inr (.inl false)) => p (x a k) - p (y a k)
  | .inr (.inr (.inl true)) => p (y a k) - p (x a k)
  | .inr (.inr (.inr false)) => p (z a k) - max (p (x a k)) (p (y a k))
  | .inr (.inr (.inr true)) => min (p (x a k)) (p (y a k))

theorem normal (p : V a k → ℕ) : Normal (recover p) := by
  change p (x a k) - p (y a k) = 0 ∨ p (y a k) - p (x a k) = 0
  omega

theorem image_recover {p : V a k → ℕ} (hp : Label p) : image (recover p) = p := by
  have hxz := hp (z a k) (x a k) (.inr (by simp [minus]))
  have hyz := hp (z a k) (y a k) (.inl (by simp [minus]))
  obtain ⟨hx,hy,hz⟩ := middle (recover p)
  simp only [recover] at hx hy hz
  apply propagate
  · omega
  · omega
  · omega
  · intro j hj
    have h := hp (lo j) (li j) (.inl ⟨rfl,by change ¬ minus a (j.val+1); unfold minus; omega⟩)
    rw [left,hj]
    change p (li j) + (p (lo j)-p (li j)) = p (lo j)
    omega
  · intro j hj
    have h := hp (ro j) (ri j) (.inr (by simp only [minus]; omega))
    rw [right,hj]
    change p (ri j) + (p (ro j)-p (ri j)) = p (ro j)
    omega

/-- Subtract the smaller coefficient from both and give it to intersection and union. -/
def reduce (c : Idx a k → ℕ) (i : Idx a k) :=
  let t := min (c lhs) (c rhs)
  if i = lhs ∨ i = rhs then c i - t
  else if i = valley ∨ i = whole then c i + t else c i

theorem recover_image (c : Idx a k → ℕ) : recover (image c) = reduce c := by
  obtain ⟨hx,hy,hz⟩ := middle c
  funext i
  rcases i with j|j|b|b
  · change image c (lo j) - image c (li j) = _
    rw [left]
    simp [reduce,pre,lhs,rhs,whole,valley]
  · change image c (ro j) - image c (ri j) = _
    rw [right]
    simp [reduce,suf,lhs,rhs,whole,valley]
  · cases b <;> simp [recover,reduce,hx,hy,lhs,rhs,whole] <;> omega
  · cases b <;> simp [recover,reduce,hx,hy,hz,lhs,rhs,whole,valley] <;> omega

theorem same (c : Idx a k → ℕ) : image (reduce c) = image c := by
  rw [← recover_image,image_recover (feasible c)]

theorem fixed {c : Idx a k → ℕ} (hc : Normal c) : recover (image c) = c := by
  have hm : min (c lhs) (c rhs) = 0 := by unfold Normal at hc; omega
  rw [recover_image]
  funext i
  simp [reduce,hm]

theorem unique (p : V a k → ℕ) :
    Label p ↔ ∃! c : Idx a k → ℕ, Normal c ∧ image c = p := by
  constructor
  · intro hp
    refine ⟨recover p,⟨normal p,image_recover hp⟩,?_⟩
    rintro c ⟨hc,rfl⟩
    exact (fixed hc).symm
  · rintro ⟨c,⟨_,rfl⟩,_⟩
    exact feasible c

/-- The weight used in counting monomials is the sum of the labels. -/
def wt (c : Idx a k → ℕ) := ∑ i, size i * c i

theorem wt_le (c : Idx a k → ℕ) (i : Idx a k) : c i ≤ wt c := by
  have h := Finset.card_pos.mpr (good i).1
  rw [cardinality] at h
  exact (Nat.le_mul_of_pos_left _ h).trans
    (Finset.single_le_sum (f:=fun j => size j * c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

def fibre (a k N : ℕ) : Finset (Idx a k → ℕ) :=
  (Fintype.piFinset (fun _ => Finset.range (N+1))).filter (fun c => wt c = N)

theorem mem_fibre {c : Idx a k → ℕ} {N : ℕ} :
    c ∈ fibre a k N ↔ wt c = N := by
  rw [fibre, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro i
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h ▸ wt_le c i))

def weak (a k : ℕ) := IdealCount.F (edge a k) (fun _ _ => false) Finset.univ

theorem count (a k N : ℕ) :
    PowerSeries.coeff N (weak a k) = (((fibre a k N).filter Normal).card : ℂ) := by
  rw [weak,IdealCount.F,PowerSeries.coeff_mk]
  symm
  apply congrArg (fun n : ℕ => (n : ℂ))
  have hm (p : V a k → ℕ) :
      p ∈ IdealCount.labels (edge a k) (fun _ _ => false) Finset.univ N ↔
      Label p ∧ (∑ i, p i) = N := by
    simp [IdealCount.mem_labels,IdealCount.Fits,Label]
  apply Finset.card_bij (fun c _ => image c)
  · intro c hc
    rw [hm,weight]
    exact ⟨feasible c,mem_fibre.mp (Finset.mem_filter.mp hc).1⟩
  · intro c hc d hd he
    rw [← fixed (Finset.mem_filter.mp hc).2,← fixed (Finset.mem_filter.mp hd).2,he]
  · intro p hp
    obtain ⟨h₁,h₂⟩ := (hm p).mp hp
    refine ⟨recover p,Finset.mem_filter.mpr ⟨mem_fibre.mpr ?_,normal p⟩,image_recover h₁⟩
    rw [wt,← weight,image_recover h₁,h₂]

end PathPeriods.ExceptionalNormal
