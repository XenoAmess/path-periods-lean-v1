module

public import PathPeriods.Word
public import PathPeriods.WordPoly

@[expose] public section
noncomputable section

namespace PathPeriods.WordCut

open Polynomial hiding factor
open Poles Word SingleGaussian

/-- Remove the Gaussian factor, keeping the signed shifted suffix. -/
def B : W → ℕ → ℂ[X]
  | [], _ => 1
  | (true,b)::w, j =>
      if j = w.length+1 then P 0 w
      else -(X^((w.length+1-j)*(!b).toNat) * B w j)
  | (false,b)::w, j => X^((w.length+1-j)*b.toNat) * B w j

def A (w : W) (j : ℕ) := G (w.length-j) j * B w j

def R (n : ℕ) (s : Finset ℕ) := ∏ i ∈ s, factor ℂ (n-i)

def H (w : W) (n : ℕ) := ∑ j ∈ cuts w, A w j * R n ((cuts w).erase j)

def den (a : ℕ) (w : W) := Q ℂ a * Q ℂ w.length * R (a+w.length+1) (cuts w)

theorem le {j : ℕ} {w : W} (h : j ∈ cuts w) : j ≤ w.length := by
  induction w with
  | nil => simpa [cuts] using h
  | cons x w ih =>
    rcases x with ⟨_|_,b⟩
    · exact Nat.le_succ_of_le (ih h)
    · simp only [cuts, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact le_rfl
      · exact Nat.le_succ_of_le (ih h)

end PathPeriods.WordCut
