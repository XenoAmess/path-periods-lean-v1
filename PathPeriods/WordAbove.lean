module

public import PathPeriods.WordFull

@[expose] public section

namespace PathPeriods.WordAbove

open Word

private theorem right_cut (w : W) (i : ℕ)
    (h : i = w.length ∨ (w.map Prod.fst)[i]? = some true) :
    w.length - i ∈ cuts w := by
  induction w generalizing i with
  | nil => simp [cuts]
  | cons e w ih =>
    obtain ⟨b,t⟩ := e
    cases i with
    | zero =>
      cases b
      · simp at h
      · simp [cuts]
    | succ i =>
      have hi := ih i (by simpa using h)
      cases b <;> simp [cuts, hi]

/-- A supported order above the length of the initial chain can occur
only as the entire interval size, with a complementary cut in the suffix. -/
theorem above (w : Word.W) (a d : ℕ) (ha : w.length+1 < a) (hd : a < d)
    (hs : ∃ j, Word.size (WordFull.signs a w) j ∧ d ∣ j) :
    ∃ j ∈ Word.cuts w, d+j = a+w.length+1 := by
  obtain ⟨j, ⟨l,r,hlr,hu,hl,hr,hj⟩, hdiv⟩ := hs
  have he : WordFull.signs a w = List.replicate a true ++ w.map Prod.fst := by
    simp [WordFull.signs, prepend]
  simp only [he, List.length_append, List.length_replicate, List.length_map] at hu hl hr
  have hdj : j = d := Nat.eq_of_dvd_of_lt_two_mul (by omega) hdiv (by omega)
  have hl0 : l = 0 := by
    rcases hl with h | h
    · exact h
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
        ite_eq_left (by omega)] at h
      contradiction
  refine ⟨w.length - (r-a), right_cut w (r-a) ?_, by omega⟩
  rcases hr with h | h
  · left
    omega
  · right
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate] at h
    exact h

end PathPeriods.WordAbove
