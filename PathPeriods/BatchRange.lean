module

public import PathPeriods.BatchTree

@[expose] public section
noncomputable section

namespace PathPeriods.PathBatch
open SearchRegion SearchIndex

def Block (m l n : ℕ) :=
  ∀ a, l ≤ a → a < l+n → Row m a

theorem merge {m l n k : ℕ} (f : Block m l n) (g : Block m (l+n) k) :
    Block m l (n+k) := by
  intro a ha hb
  by_cases h : a < l+n
  · exact f _ ha h
  · exact g _ (by omega) (by omega)

def testRows (k l n : ℕ) := (List.range n).all fun i =>
  passes (l+i) (k+1) (if k < 16 then free [] k else few k false 2)

theorem certified (k l n : ℕ) (hl : k+2 < l) (hn : l+n+(k+1) ≤ 541)
    (ok : testRows k l n = true) : Block (k+1) l n := by
  intro a ha hb
  have h := List.all_eq_true.mp ok (a-l) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le ha] at h
  by_cases hk : k < 16
  · rw [ite_eq_left hk] at h
    exact finish (by simpa using (@free_part a k [] (by simp;omega) (by simp;omega)
      (by simpa using h)))
  · rw [ite_eq_right hk] at h
    exact few_row (by omega) (by omega) (by omega) h

attribute [local irreducible] oneMinus

theorem part_classify {m a : ℕ} {v s : List Bool} (hv : eligible a v)
    (e : v.length+1=m) (hs : s <:+ v) (p : Part m a s) : loses a v ↔ listed a v := by
  by_cases h : v = mono m
  · obtain ⟨hl,hu,ha,hb,_,_⟩ := hv
    exact known (a:=a) (v:=v) ((single_iff a v).mpr ⟨m,by omega,by omega,by omega,by omega,h⟩)
  have hn : v ≠ skip m :=
    fun he => hv.2.2.2.2.2 ((WordClassification.shape v).mpr ⟨m-2,he⟩)
  have ht := p v e h hn hs
  unfold Equal at ht
  exact iff_of_false (by unfold loses; rw [ht];exact lt_irrefl _)
    (by rintro (⟨_,rfl⟩|⟨_,rfl⟩) <;> apply h <;> simp at e <;> subst m <;> rfl)

end PathPeriods.PathBatch
