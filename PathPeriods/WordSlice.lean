module

public import PathPeriods.WordDimension
public import PathPeriods.WordVertices
public import PathPeriods.WordClassification

@[expose] public section
noncomputable section

namespace PathPeriods.WordSlice

open Geometry Reverse WordDimension WordClassification Module

/-- A d-simplex has d+1 vertices. The geometric condition uses one more. -/
def oneExtra (s : List Bool) : Prop :=
  Nat.card {x : V s → ℝ // Vertex (edge s) x} =
    finrank ℝ (vectorSpan ℝ (slice s)) + 2

theorem extra_iff (s : List Bool) : oneExtra s ↔ Inversions.I s = 1 := by
  rw [oneExtra, WordVertices.count, dimension]
  omega

theorem shape (s : List Bool) :
    oneExtra s ↔ ∃ a k, s = List.replicate a true ++ false :: true :: List.replicate k false :=
  (extra_iff s).trans (Inversions.I_one_iff s)

/-- For any sample prefix length, the geometry detects persistence over all lengths. -/
theorem geometric (v : List Bool) (a : ℕ) :
    Persistent (Word.weak (false::v)) ↔ oneExtra (List.replicate a true ++ false::v) := by
  rw [extra_iff, Inversions.I_initial]
  exact (weak_case v).persistent

theorem ratios (v : List Bool) (a : ℕ) :
    Unbounded (Word.weak (false::v)) ↔ oneExtra (List.replicate a true ++ false::v) := by
  rw [extra_iff, Inversions.I_initial]
  exact (weak_case v).unbounded

end PathPeriods.WordSlice
