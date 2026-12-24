module
public import Std

/-! Connected order ideals of a three-run path, in one-based coordinates. -/

@[expose] public section
namespace PathPeriods.Intervals

/-- Edge i joins vertices i and i+1. Its orientation is negative exactly on
the middle run. Bounds on the edge index are part of the order relation. -/
def minus (a b i : Nat) : Prop := a < i ∧ i ≤ a + b

/-- Reflexive, transitive closure of the oriented edges on the path.
Outside vertices have only reflexive comparisons. -/
inductive Below (a b c : Nat) : Nat → Nat → Prop
  | refl (i : Nat) : Below a b c i i
  | plus {i : Nat} (h₁ : 1 ≤ i) (h₂ : i < a+b+c+1) (h : ¬ minus a b i) :
      Below a b c i (i+1)
  | neg {i : Nat} (h₁ : 1 ≤ i) (h₂ : i < a+b+c+1) (h : minus a b i) :
      Below a b c (i+1) i
  | trans {i j k : Nat} (h : Below a b c i j) (g : Below a b c j k) :
      Below a b c i k

def inside (l r i : Nat) : Prop := l ≤ i ∧ i ≤ r

def ideal (a b c l r : Nat) : Prop :=
  ∀ i j, Below a b c i j → inside l r j → inside l r i

def block (l r : Nat) := List.range' l (r+1-l)

theorem block_nodup (l r : Nat) : (block l r).Nodup := List.nodup_range'

theorem block_mem {l r i : Nat} : i ∈ block l r ↔ inside l r i := by
  rw [block, List.mem_range']
  simp only [Nat.one_mul,inside]
  constructor
  · rintro ⟨j,hj,h⟩
    omega
  · intro h
    exact ⟨i-l,by omega,by omega⟩

theorem block_length (l r : Nat) : (block l r).length = r+1-l := List.length_range'

theorem endpoints {a b c l r : Nat} (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ a+b+c+1) :
    ideal a b c l r ↔
      (l = 1 ∨ minus a b (l-1)) ∧ (r = a+b+c+1 ∨ ¬ minus a b r) := by
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro he
      have hn : ¬ minus a b (l-1) := fun hm => he (.inr hm)
      have hx := h _ _ (.plus (i := l-1) (by omega) (by omega) hn) (by unfold inside; omega)
      unfold inside at hx
      omega
    · apply Classical.byContradiction
      intro he
      have hm : minus a b r := Classical.byContradiction fun hn => he (.inr hn)
      have hx := h _ _ (.neg (i := r) (by omega) (by omega) hm) ⟨hlr,Nat.le_refl _⟩
      unfold inside at hx
      omega
  · rintro ⟨hleft,hright⟩ i j hij
    induction hij with
    | refl => exact id
    | plus h₁ h₂ h =>
      unfold inside minus at *
      omega
    | neg h₁ h₂ h =>
      unfold inside minus at *
      omega
    | trans _ _ ih₁ ih₂ => exact fun hx => ih₁ (ih₂ hx)

/-- A nonempty connected vertex set in a path is a closed interval. -/
def hasSize (a b c d : Nat) : Prop :=
  ∃ l r, 1 ≤ l ∧ l ≤ r ∧ r ≤ a+b+c+1 ∧ ideal a b c l r ∧ (block l r).length = d

theorem sizes {a b c d : Nat} (hb : 1 ≤ b) :
    hasSize a b c d ↔
      (1 ≤ d ∧ d ≤ max a (b+c)) ∨ (a+b+1 ≤ d ∧ d ≤ a+b+c+1) := by
  constructor
  · rintro ⟨l,r,hl,hlr,hr,hi,hd⟩
    rw [endpoints hl hlr hr] at hi
    rw [block_length] at hd
    unfold minus at hi
    omega
  · have mk (l r : Nat) (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ a+b+c+1)
        (hi : (l = 1 ∨ minus a b (l-1)) ∧ (r = a+b+c+1 ∨ ¬ minus a b r))
        (hd : r+1-l = d) : hasSize a b c d :=
      ⟨l,r,hl,hlr,hr,(endpoints hl hlr hr).mpr hi,(block_length l r).trans hd⟩
    rintro (hd | hd)
    · by_cases h : d ≤ a
      · exact mk 1 d (by omega) (by omega) (by omega) (by unfold minus; omega) (by omega)
      · by_cases h' : d ≤ c+1
        · exact mk (a+b+1) (a+b+d) (by omega) (by omega) (by omega)
            (by unfold minus; omega) (by omega)
        · exact mk (a+b+c+2-d) (a+b+c+1) (by omega) (by omega) (by omega)
            (by unfold minus; omega) (by omega)
    · exact mk 1 d (by omega) (by omega) (by omega) (by unfold minus; omega) (by omega)

theorem one_weights {a m : Nat} :
    (∀ d, hasSize a 1 1 d → d ∣ m) ↔
      (∀ d, 0 < d → d ≤ a ∨ d ≤ 2 → d ∣ m) ∧ a+2 ∣ m ∧ a+3 ∣ m := by
  simp only [sizes (b := 1) (by decide)]
  constructor
  · intro h
    exact ⟨fun d hd he => h d (by omega), h (a+2) (by omega), h (a+3) (by omega)⟩
  · rintro ⟨h,h₂,h₃⟩ d (hd|hd)
    · exact h d (by omega) (by omega)
    · have : d = a+2 ∨ d = a+3 := by omega
      rcases this with rfl | rfl
      · exact h₂
      · exact h₃

end PathPeriods.Intervals
