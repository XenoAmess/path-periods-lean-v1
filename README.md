# Ehrhart Period Collapse for Path Posets

[Preprint 1.0 by Jin Xu](https://doi.org/10.5281/zenodo.25610594) · [Read the paper](https://zenodo.org/records/25610594/preview/main.pdf)

## Fixed suffix classification

A sign describes an edge of a path. A plus requires the label on the left to be at least the one on the right. A minus reverses that inequality. A true mark makes the inequality strict. Prepend a weak plus chain of length `a` to a fixed suffix of length `m` beginning with a minus. The question is when infinitely many values of `a` give a least quasiperiod `T` smaller than the vertex denominator `D`.

The comparison targets for Theorems 1.1 and 1.2 are `WordClassification.verify_weak_case` and `WordClassification.verify_marked` in namespace `PathPeriods`. Read their common conclusion `Result` together with `Solves`, `ExceptionalRange` and `StableRange`. The weak criterion counts minus-before-plus pairs. For marked words the two patterns are `WordSub.InFirst` and `WordSub.InSecond`. Both classification theorems quantify over the entire suffix and all relevant chain lengths.

The remaining targets explain the quantities in these statements.

* `WordLattice` relates the counts to integral points in dilations, including dilation by zero, and gives every positive quasiperiod. For strict inequalities the marks are imposed after dilation.
* `WordGeometry`, `WordDimension`, `WordVertices` and `WordSlice` relate the denominator, dimension, vertex count and one-extra-vertex criterion to the real slice.
* `WordFull` and `WordValuation` relate cancellation at primitive roots to the integer moment test, the least period and its prime exponents.
* `WordFar` includes the quadratic bound for equality and the separate larger bound for retaining every supported order.

## Verification scope

The exact 29 targets appear in `comparator.json`. The statement file `Challenge.lean` imports Mathlib modules only. Its intentional holes specify the claims. The proofs in `Solution.lean` use the corresponding theorems from the 101 imported project modules. Their sources are byte-for-byte copies of the selected files in the preprint's reproduction archive. The statements were assembled from their definitions and theorem signatures, separately elaborated, and checked against the proof entry points. Reading them against the informal definitions remains necessary.

This snapshot covers selected conclusions and makes no claim to check every statement or computational experiment in the preprint. It is intended for mechanical preflight. No registration or external peer review is claimed.

Use Lean 4.37.1 and the committed manifest. Run `lake exe cache get`, then `lake build Challenge Solution`. The workflow pins both the pipeline revision and the reusable workflow. The preprint and this project disclose the use of OpenAI Codex. The code is distributed under the MIT license.

## Cancellation and marked counts

The integer moment test recovers pole orders, and the corresponding divisibility condition detects period collapse. This group also treats strict edges, monomial substitutions and the analytic estimates at primitive roots.

The numbered results include the short and large residue lemmas. The 54 targets are distinct from the proof entry points in the first comparison. Their implementation uses modules from the same archive. See `comparator-B.json`, `ChallengeB.lean` and `SolutionB.lean`. Use `lake build ChallengeB SolutionB` to check these modules.
