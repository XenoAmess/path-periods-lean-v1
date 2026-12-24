module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PathPeriods.Geometry

variable {V : Type*} [Fintype V] {E : V → V → Prop} {x y z : V → ℝ}

open scoped Classical

/-- Weak order-reversing labels for a finite directed graph. -/
def Cone (E : V → V → Prop) (x : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i j, E i j → x j ≤ x i

def Slice (E : V → V → Prop) (x : V → ℝ) : Prop :=
  Cone E x ∧ ∑ i, x i = 1

/-- No open segment with distinct endpoints contains x. -/
def Vertex (E : V → V → Prop) (x : V → ℝ) : Prop :=
  Slice E x ∧ ∀ (y z : V → ℝ) (a b : ℝ), Slice E y → Slice E z →
    0 < a → 0 < b → a + b = 1 →
    (∀ i, x i = a * y i + b * z i) → y = z

def Ideal (E : V → V → Prop) (I : Finset V) : Prop :=
  ∀ i j, E i j → j ∈ I → i ∈ I

/-- Every cut of the induced graph with no crossing edge is trivial. -/
def Connected (E : V → V → Prop) (I : Finset V) : Prop :=
  ∀ P : V → Prop, (∀ i j, E i j → i ∈ I → j ∈ I → (P i ↔ P j)) →
    ∀ i ∈ I, ∀ j ∈ I, P i → P j

def normalized (I : Finset V) (i : V) : ℝ :=
  if i ∈ I then 1 / (I.card : ℝ) else 0

theorem rescale (hy : Cone E y) (h : 0 < ∑ i, y i) :
    Slice E (fun i => y i / ∑ j, y j) := by
  refine ⟨⟨fun i => div_nonneg (hy.1 i) h.le, ?_⟩, ?_⟩
  · exact fun i j he => div_le_div_of_nonneg_right (hy.2 i j he) h.le
  · simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ h.ne']

theorem no_split (hx : Vertex E x) (hy : Cone E y) (hz : Cone E z)
    (hs : ∀ i, x i = y i + z i) {i j : V} (hi : 0 < y i)
    (hj : y j = 0) (hk : 0 < z j) : False := by
  have ha : 0 < ∑ k, y k :=
    Finset.sum_pos' (fun k _ => hy.1 k) ⟨i, Finset.mem_univ _, hi⟩
  have hb : 0 < ∑ k, z k :=
    Finset.sum_pos' (fun k _ => hz.1 k) ⟨j, Finset.mem_univ _, hk⟩
  have h₁ : (∑ k, y k) + (∑ k, z k) = 1 := by
    rw [← Finset.sum_add_distrib, ← hx.1.2]
    exact Finset.sum_congr rfl fun k _ => (hs k).symm
  have h₂ := hx.2 _ _ _ _ (rescale hy ha) (rescale hz hb) ha hb h₁
    (fun k => by rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', ← hs])
  have h₃ : y j / (∑ k, y k) = z j / (∑ k, z k) := congrFun h₂ j
  rw [hj, zero_div] at h₃
  exact (div_pos hk hb).ne h₃

theorem vertex_flat (hx : Vertex E x) {i j : V} (hj : 0 < x j) :
    x i ≤ x j := by
  by_contra! hgt
  let y (k : V) := max (x k - x j) 0
  let z (k : V) := min (x k) (x j)
  have hy : Cone E y := ⟨fun _ => le_max_right _ _, fun a b h =>
    max_le_max (sub_le_sub_right (hx.1.1.2 a b h) _) le_rfl⟩
  have hz : Cone E z := ⟨fun k => le_min (hx.1.1.1 k) hj.le, fun a b h =>
    min_le_min (hx.1.1.2 a b h) le_rfl⟩
  have hs : ∀ k, x k = y k + z k := by
    intro k
    unfold y z
    rcases le_total (x k) (x j) with ht | ht
    · rw [max_eq_right (sub_nonpos.mpr ht), min_eq_left ht, zero_add]
    · rw [max_eq_left (sub_nonneg.mpr ht), min_eq_right ht, sub_add_cancel]
  exact no_split hx hy hz hs (lt_of_lt_of_le (sub_pos.mpr hgt) (le_max_left _ _))
    (show y j = 0 by simp [y]) (show 0 < z j by simpa [z] using hj)

def supp (x : V → ℝ) := Finset.univ.filter (fun i => 0 < x i)

theorem mem_supp (i : V) : i ∈ supp x ↔ 0 < x i := by simp [supp]

theorem support_ideal (hx : Cone E x) : Ideal E (supp x) := by
  intro i j he h
  exact (mem_supp i).mpr (lt_of_lt_of_le ((mem_supp j).mp h) (hx.2 i j he))

theorem support_nonempty (hx : Slice E x) : (supp x).Nonempty := by
  by_contra h
  have h₀ : ∑ i, x i = 0 := Finset.sum_eq_zero fun i _ =>
    le_antisymm (le_of_not_gt fun hi => h ⟨i,(mem_supp i).mpr hi⟩) (hx.1.1 i)
  exact one_ne_zero (hx.2.symm.trans h₀)

theorem vertex_connected (hx : Vertex E x) : Connected E (supp x) := by
  intro P hp i hi j hj hpi
  by_contra hpj
  let y (k : V) := if P k then x k else 0
  let z (k : V) := if P k then 0 else x k
  have edge (a b : V) (he : E a b) : y b ≤ y a ∧ z b ≤ z a := by
    have hm := hx.1.1.2 a b he
    by_cases hb : 0 < x b
    · have heq := hp a b he ((mem_supp a).mpr (lt_of_lt_of_le hb hm)) ((mem_supp b).mpr hb)
      unfold y z
      rw [propext heq]
      by_cases hv : P b <;> simp [hv, hm]
    · have hzero := le_antisymm (le_of_not_gt hb) (hx.1.1.1 b)
      by_cases hv : P a <;> simp [y, z, hzero, hv, hx.1.1.1 a]
  have hy : Cone E y := ⟨fun k => by unfold y; split <;> simp [hx.1.1.1 k],
    fun a b h => (edge a b h).1⟩
  have hz : Cone E z := ⟨fun k => by unfold z; split <;> simp [hx.1.1.1 k],
    fun a b h => (edge a b h).2⟩
  have hs : ∀ k, x k = y k + z k := by
    intro k
    by_cases h : P k <;> simp [y,z,h]
  exact no_split hx hy hz hs (show 0 < y i by simpa [y,hpi] using (mem_supp i).mp hi)
    (show y j = 0 by simp [y,hpj]) (show 0 < z j by simpa [z,hpj] using (mem_supp j).mp hj)

theorem sum_support {I : Finset V} {v : ℝ}
    (h : ∀ i ∈ I, y i = v) (hz : ∀ i, i ∉ I → y i = 0) :
    ∑ i, y i = (I.card : ℝ) * v := by
  have he : ∀ i, y i = if i ∈ I then v else 0 := by
    intro i
    split
    · exact h i ‹_›
    · exact hz i ‹_›
  simp only [he, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

theorem unique_normalized {I : Finset V} (hI : I.Nonempty)
    (hs : ∑ i, y i = 1) (hout : ∀ i, i ∉ I → y i = 0)
    (hflat : ∀ i ∈ I, ∀ j ∈ I, y i = y j) :
    y = normalized I := by
  funext i
  by_cases hi : i ∈ I
  · rw [normalized, ite_eq_left hi]
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hI).ne')).mpr
    rw [mul_comm, ← sum_support (fun j hj => hflat j hj i hi) hout, hs]
  · simp [hout i hi, normalized, hi]

theorem vertex_normalized (hx : Vertex E x) : x = normalized (supp x) := by
  apply unique_normalized (support_nonempty hx.1) hx.1.2
  · intro i hi
    exact le_antisymm (le_of_not_gt fun h => hi ((mem_supp i).mpr h)) (hx.1.1.1 i)
  · intro i hi j hj
    exact le_antisymm (vertex_flat hx ((mem_supp j).mp hj))
      (vertex_flat hx ((mem_supp i).mp hi))

theorem normalized_slice {I : Finset V} (hI : I.Nonempty) (hi : Ideal E I) :
    Slice E (normalized I) := by
  have hc : (0 : ℝ) < I.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  have hn : ∀ i, 0 ≤ normalized I i := by
    intro i
    unfold normalized
    split
    · exact (div_pos one_pos hc).le
    · exact le_rfl
  refine ⟨⟨hn, ?_⟩, ?_⟩
  · intro i j he
    by_cases hj : j ∈ I
    · simp [normalized, hj, hi i j he hj]
    · rw [show normalized I j = 0 by simp [normalized,hj]]
      exact hn _
  · rw [sum_support (I := I) (v := 1 / (I.card : ℝ))
      (fun i h => by simp [normalized,h]) (fun i h => by simp [normalized,h]),
      mul_div_cancel₀ _ hc.ne']

theorem summand_normalized {I : Finset V} (hI : I.Nonempty) (hc : Connected E I)
    {a b : ℝ} (hy : Slice E y) (hz : Slice E z) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ i, normalized I i = a * y i + b * z i) :
    y = normalized I := by
  apply unique_normalized hI hy.2
  · intro i hi
    have h₁ := h i
    simp only [normalized, ite_eq_right hi] at h₁
    apply le_antisymm _ (hy.1.1 i)
    by_contra! hp
    exact (add_pos_of_pos_of_nonneg (mul_pos ha hp) (mul_nonneg hb.le (hz.1.1 i))).ne h₁
  · have hed : ∀ i j, E i j → i ∈ I → j ∈ I → y i = y j := by
      intro i j he hi hj
      have heq := (h i).symm.trans ((show normalized I i = normalized I j
        by simp [normalized,hi,hj]).trans (h j))
      apply le_antisymm _ (hy.1.2 i j he)
      by_contra! hylt
      exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hylt ha)
        (mul_le_mul_of_nonneg_left (hz.1.2 i j he) hb.le)).ne heq.symm
    intro i hi j hj
    exact hc (fun k => y i = y k) (fun u v huv hu hv => by rw [hed u v huv hu hv])
      i hi j hj rfl

theorem normalized_vertex {I : Finset V} (hI : I.Nonempty) (hi : Ideal E I)
    (hc : Connected E I) : Vertex E (normalized I) := by
  refine ⟨normalized_slice hI hi, ?_⟩
  intro y z a b hy hz ha hb _ h
  have h₁ := summand_normalized hI hc hy hz ha hb h
  have h₂ := summand_normalized hI hc hz hy hb ha (fun i => (h i).trans (add_comm _ _))
  exact h₁.trans h₂.symm

/-- Vertices of the unit-weight slice are exactly normalized connected ideals. -/
theorem vertex_iff :
    Vertex E x ↔ ∃ I : Finset V, I.Nonempty ∧ Ideal E I ∧ Connected E I ∧ x = normalized I := by
  constructor
  · intro hx
    exact ⟨supp x, support_nonempty hx.1, support_ideal hx.1.1, vertex_connected hx,
      vertex_normalized hx⟩
  · rintro ⟨I,hI,hi,hc,rfl⟩
    exact normalized_vertex hI hi hc

/-- Coordinates are nonnegative, so clearing means landing in the natural lattice. -/
def Clears (r : ℕ) (x : V → ℝ) : Prop := ∀ i, ∃ k : ℕ, (r : ℝ) * x i = k

omit [Fintype V] in
theorem normalized_clears {I : Finset V} (hI : I.Nonempty) {r : ℕ} :
    Clears r (normalized I) ↔ I.card ∣ r := by
  have hc : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hI).ne'
  constructor
  · intro h
    obtain ⟨i,hi⟩ := hI
    obtain ⟨k,hk⟩ := h i
    rw [normalized, ite_eq_left hi, ← mul_div_assoc, mul_one, div_eq_iff hc, mul_comm] at hk
    refine ⟨k, Nat.cast_injective (R := ℝ) ?_⟩
    rw [Nat.cast_mul, hk]
  · rintro ⟨k,rfl⟩ i
    by_cases hi : i ∈ I
    · refine ⟨k, ?_⟩
      rw [normalized, ite_eq_left hi, Nat.cast_mul, mul_comm (I.card : ℝ), mul_assoc,
        mul_div_cancel₀ _ hc, mul_one]
    · exact ⟨0, by simp [normalized,hi]⟩

theorem clears_vertices_iff (r : ℕ) :
    (∀ x : V → ℝ, Vertex E x → Clears r x) ↔
    (∀ I : Finset V, I.Nonempty → Ideal E I → Connected E I → I.card ∣ r) := by
  constructor
  · exact fun h _ hI hi hc => (normalized_clears hI).mp (h _ (normalized_vertex hI hi hc))
  · intro h x hx
    obtain ⟨I,hI,hi,hc,rfl⟩ := vertex_iff.mp hx
    exact (normalized_clears hI).mpr (h I hI hi hc)

end PathPeriods.Geometry
