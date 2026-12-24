module

public import PathPeriods.Exceptional
public import PathPeriods.PathGeometry

/-!
The vertex denominators of the exceptional word +^a - + -^k.
Either or both outer runs may have length zero.
-/

@[expose] public section

namespace PathPeriods.ExceptionalGeometry

open Geometry Exceptional

/-- Vertices start at zero. There are a+k+3 vertices, or S-1. -/
abbrev V (a k : ℕ) := PathGeometry.V a 2 k

/-- Edge positions start at one. The last k edges, and edge a+1, are negative. -/
def minus (a i : ℕ) : Prop := i = a+1 ∨ a+3 ≤ i

def edge (a k : ℕ) (i j : V a k) : Prop :=
  (i.val+1 = j.val ∧ ¬ minus a (i.val+1)) ∨
  (j.val+1 = i.val ∧ minus a (j.val+1))

variable {a k l r d m : ℕ}

private theorem transfer_connected {α : Type*} {E F : α → α → Prop} {I : Finset α}
    (h : ∀ i j, E i j → F i j ∨ F j i) (hc : Connected E I) : Connected F I := by
  intro P hp
  apply hc P
  intro i j he hi hj
  rcases h i j he with h₁ | h₂
  · exact hp i j h₁ hi hj
  · exact (hp j i h₂ hj hi).symm

/-- The orientation does not change which nonempty sets are intervals. -/
theorem connected_iff (I : Finset (V a k)) :
    Connected (edge a k) I ↔ Connected (PathGeometry.edge a 2 k) I := by
  constructor <;> apply transfer_connected <;> intro i j he <;>
    unfold edge PathGeometry.edge minus Intervals.minus at * <;> omega

theorem segment_ideal (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ a+2+k+1) :
    Ideal (edge a k) (PathGeometry.segment a 2 k l r) ↔
      (l = 1 ∨ l = a+2 ∨ a+4 ≤ l) ∧ (r ≤ a ∨ r = a+2 ∨ r = a+2+k+1) := by
  constructor
  · intro h
    constructor
    · by_contra! ht
      let i : V a k := ⟨l-2, by omega⟩
      let j : V a k := ⟨l-1, by omega⟩
      have hij : edge a k i j := .inl (by simp only [minus,i,j]; omega)
      have hh := (PathGeometry.mem_segment i).mp
        (h i j hij ((PathGeometry.mem_segment j).mpr (by simp only [j]; omega)))
      simp only [i] at hh
      omega
    · by_contra! ht
      let i : V a k := ⟨r, by omega⟩
      let j : V a k := ⟨r-1, by omega⟩
      have hij : edge a k i j := .inr (by simp only [minus,i,j]; omega)
      have hh := (PathGeometry.mem_segment i).mp
        (h i j hij ((PathGeometry.mem_segment j).mpr (by simp only [j]; omega)))
      simp only [i] at hh
      omega
  · intro h i j he hj
    rw [PathGeometry.mem_segment] at hj ⊢
    unfold edge minus at he
    omega

/-- The central singleton is present even if both arms are empty. -/
theorem sizes :
    (∃ I : Finset (V a k), I.Nonempty ∧ Ideal (edge a k) I ∧
      Connected (edge a k) I ∧ I.card = d) ↔
    0 < d ∧ (d = 1 ∨ d ≤ a ∨ d ≤ k ∨ d = a+2 ∨ d = k+2 ∨ d = S a k - 1) := by
  constructor
  · rintro ⟨I,hI,hi,hc,rfl⟩
    obtain ⟨l,r,hl,hlr,hr,rfl⟩ :=
      PathGeometry.exists_segment hI ((connected_iff I).mp hc)
    rw [segment_ideal hl hlr hr] at hi
    rw [PathGeometry.segment_card hl hr, Intervals.block_length, S]
    omega
  · have mk (l r : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ a+2+k+1)
        (hi : (l = 1 ∨ l = a+2 ∨ a+4 ≤ l) ∧ (r ≤ a ∨ r = a+2 ∨ r = a+2+k+1))
        (h : r+1-l = d) :
        ∃ I : Finset (V a k), I.Nonempty ∧ Ideal (edge a k) I ∧
          Connected (edge a k) I ∧ I.card = d := by
      refine ⟨PathGeometry.segment a 2 k l r, ?_, (segment_ideal hl hlr hr).mpr hi,
        (connected_iff _).mpr (PathGeometry.connected_segment hl hlr hr), ?_⟩
      · exact ⟨⟨l-1, by omega⟩, (PathGeometry.mem_segment _).mpr (by simp; omega)⟩
      · rw [PathGeometry.segment_card hl hr, Intervals.block_length, h]
    rw [S]
    rintro ⟨hd,he | he | he | he | he | he⟩
    · apply mk (a+2) (a+2) <;> omega
    · apply mk 1 d <;> omega
    · apply mk (a+2+k+2-d) (a+2+k+1) <;> omega
    · apply mk 1 (a+2) <;> omega
    · apply mk (a+2) (a+2+k+1) <;> omega
    · apply mk 1 (a+2+k+1) <;> omega

theorem W_pos (hd : 0 < d) :
    0 < W a k d ↔ d ≤ a ∨ d ≤ k ∨ d ∣ a+2 ∨ d ∣ k+2 ∨ d ∣ S a k - 1 := by
  have div_pos (n : ℕ) : 0 < n/d ↔ d ≤ n := by
    change 1 ≤ n/d ↔ d ≤ n
    rw [Nat.le_div_iff_mul_le hd, Nat.one_mul]
  rw [← div_pos a, ← div_pos k, W]
  have ha := Nat.zero_le (a/d)
  have hk := Nat.zero_le (k/d)
  split <;> split <;> split <;> omega

/-- The order d occurs in the exceptional product exactly when some
connected ideal has cardinality divisible by d. -/
theorem supported (hd : 0 < d) :
    0 < W a k d ↔ ∃ I : Finset (V a k), I.Nonempty ∧ Ideal (edge a k) I ∧
      Connected (edge a k) I ∧ d ∣ I.card := by
  rw [W_pos hd]
  constructor
  · have mk (e : ℕ) (he : 0 < e)
        (h : e = 1 ∨ e ≤ a ∨ e ≤ k ∨ e = a+2 ∨ e = k+2 ∨ e = S a k - 1)
        (hdv : d ∣ e) :
        ∃ I : Finset (V a k), I.Nonempty ∧ Ideal (edge a k) I ∧
          Connected (edge a k) I ∧ d ∣ I.card := by
      obtain ⟨I,hI,hi,hc,hcard⟩ := sizes.mpr ⟨he,h⟩
      exact ⟨I,hI,hi,hc,hcard.symm ▸ hdv⟩
    rintro (h | h | h | h | h)
    · exact mk d hd (by omega) (dvd_refl _)
    · exact mk d hd (by omega) (dvd_refl _)
    · exact mk (a+2) (by omega) (by omega) h
    · exact mk (k+2) (by omega) (by omega) h
    · exact mk (S a k - 1) (by unfold S; omega) (by omega) h
  · rintro ⟨I,hI,hi,hc,hdv⟩
    obtain ⟨hp,h⟩ := sizes.mp ⟨I,hI,hi,hc,rfl⟩
    have hle := Nat.le_of_dvd hp hdv
    rcases h with h | h | h | h | h | h
    · simp [show d = 1 by omega]
    · omega
    · omega
    · exact .inr (.inr (.inl (h ▸ hdv)))
    · exact .inr (.inr (.inr (.inl (h ▸ hdv))))
    · exact .inr (.inr (.inr (.inr (h ▸ hdv))))

/-- Equivalence for all dilation factors m, including zero. -/
theorem clears_iff :
    (∀ x : V a k → ℝ, Vertex (edge a k) x → Clears m x) ↔
    ∀ d, 1 < d → 0 < W a k d → d ∣ m := by
  rw [clears_vertices_iff]
  constructor
  · intro h d hd hw
    obtain ⟨I,hI,hi,hc,hdv⟩ := (supported (by omega : 0 < d)).mp hw
    exact dvd_trans hdv (h I hI hi hc)
  · intro h I hI hi hc
    have hp := Finset.card_pos.mpr hI
    by_cases he : I.card = 1
    · rw [he]
      exact one_dvd _
    exact h _ (by omega) ((supported hp).mpr ⟨I,hI,hi,hc,dvd_refl _⟩)

end PathPeriods.ExceptionalGeometry
