# Guide to the proofs for version 1.0

[Preprint](https://doi.org/10.5281/zenodo.25610594) · [PDF](https://zenodo.org/records/25610594/preview/main.pdf)

The 41 entries follow the paper in source order. They group numbered statements and the other mathematical conclusions, including the computer-assisted checks. The line numbers refer to the TeX source at publication. Some entries share a statement or require several comparisons.

Each entry links to the solution and the full Palomar preflight for its exact revision. The declaration names omit the common prefix `PathPeriods.`. The challenge states the comparison targets using independent definitions. The solution supplies the proofs. A successful preflight records a mechanical check. Editorial assessment and registry submission are separate processes.

For the finite search, [VerifiedSearch.lean](VerifiedSearch.lean) applies the partition equivalence to eighteen unconditional theorems. The reports check the ranges and the equivalences separately. The combined Lean proof gives the precise set of losses and the identity for their prefix lengths.

| TeX line | Result |
| ---: | --- |
| 65 | [Two chains in the introduction](#a01) |
| 73 | [The weak-edge dichotomy and the quadratic bound](#a02) |
| 88 | [The shortest suffix and unbounded collapse ratios](#a03) |
| 92 | [The marked dichotomy and the quadratic bound](#a04) |
| 101 | [Reversing one edge and shifting the prefix weights](#a06) |
| 103 | [The obstruction to a subquadratic uniform bound](#a05) |
| 111 | [Normalizing a potential at maximal elements](#a07) |
| 117 | [Reversal and duality](#a08) |
| 121 | [Boundary conditions on intervals](#b01) |
| 125 | [The denominator from ideals and the period from poles](#b02) |
| 138 | [Dimension, vertex count and the one-extra-vertex criterion](#b03) |
| 153 | [Product enumeration and ideal support in the exceptional case](#c01) |
| 153 | [Ideal sizes with multiplicity and a presentation by relations](#c05) |
| 159 | [Missing orders and the exact ratio](#c02) |
| 177 | [The sharp threshold and the preceding length](#c03) |
| 182 | [The shortest suffix and the eight-vertex example](#c04) |
| 201 | [Marked transfer, support and the Gaussian factor](#d01) |
| 230 | [Separating the suffix, specialization at one and degrees](#d02) |
| 251 | [Two marked families with the same simple substitution root](#d03) |
| 275 | [Descent polynomials at negative integers](#d04) |
| 309 | [Inclusion-exclusion, major index and shuffles with a prescribed last entry](#e01) |
| 312 | [First-edge recurrence and positive Gaussian expansion](#e21) |
| 339 | [Large remainders at primitive roots](#e22) |
| 390 | [The short remainder estimate](#e20) |
| 420 | [Least and positive periods beyond the quadratic threshold](#e23) |
| 431 | [Retention of every supported order](#e24) |
| 434 | [Torsion points and binomial components](#e06) |
| 449 | [The integer criterion and maximal prime powers](#f01) |
| 474 | [Compressed prefixes, bit bounds and output size](#f02) |
| 489 | [Multiplicity at most two for a Gaussian binomial minus a monomial](#h08) |
| 532 | [Central case, ratios and sharp thresholds](#h01) |
| 532 | [Off-center multiplicities, missing orders and least period](#h02) |
| 551 | [Weighted series for marked suffixes and a strict prefix](#h06) |
| 564 | [Two missing orders and retention by a higher multiple](#h07) |
| 568 | [Long arms, bounds and equality cases](#h03) |
| 598 | [Multiplicity for a single weak minus](#h04) |
| 605 | [Two sharp weak-edge thresholds](#h05) |
| 623 | [The 1,023 paths, 1,330 triples and 1,953 single-minus checks](#k01) |
| 625 | [The 14,184,328 pairs, two losses and the 27-vertex fallback](#k07) |
| 629 | [The 152 integral substitution roots among 10,922 inputs](#k08) |
| 631 | [The 71,877 cyclotomic division checks](#k10) |

## A01

Two chains in the introduction

[SolutionF.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/SolutionF.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/ChallengeF.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656161203)

`IntroExamples.verifyF_series_eq`, `IntroExamples.verifyF_numerator`, `IntroExamples.verifyF_missing_iff`, `IntroExamples.verifyF_six`, `IntroExamples.verifyF_eight`

## A02

The weak-edge dichotomy and the quadratic bound

[Solution.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/ed3518097b287db1f370c15252c40159687211eb/Solution.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/ed3518097b287db1f370c15252c40159687211eb/Challenge.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51647731235)

`WordGeometry.verify_size_iff_vertex`, `WordGeometry.verify_clears`, `WordFull.verify_pole_iff`, `WordFull.verify_period_iff`, `WordFull.verify_supported`, `WordFull.verify_T_dvd_D`, `WordFar.verify_stable`, `WordFar.verify_weak_case`, `WordFar.verify_retain`, `WordClassification.verify_shape`, `WordClassification.verify_weak_case`, `WordDimension.verify_dimension`, `WordVertices.verify_count`, `WordSlice.verify_extra_iff`, `WordSlice.verify_shape`, `WordSlice.verify_geometric`, `WordSlice.verify_ratios`, `WordLattice.verify_poly_eq`, `WordLattice.verify_mem_dilate`, `WordLattice.verify_counts`, `WordLattice.verify_period`, `WordLattice.verify_weak_count`, `WordLattice.verify_ehrhart_period`

## A03

The shortest suffix and unbounded collapse ratios

[SolutionF.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/SolutionF.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/ChallengeF.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656161203)

`verifyF_path_period_iff`, `verifyF_path_minimal`, `verifyF_fixedSum_unbounded`, `verifyF_geometric_lcm`, `verifyF_prime_paths`

## A04

The marked dichotomy and the quadratic bound

[Solution.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/ed3518097b287db1f370c15252c40159687211eb/Solution.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/ed3518097b287db1f370c15252c40159687211eb/Challenge.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51647731235)

`WordGeometry.verify_size_iff_vertex`, `WordGeometry.verify_clears`, `WordFull.verify_pole_iff`, `WordFull.verify_period_iff`, `WordFull.verify_supported`, `WordFull.verify_T_dvd_D`, `WordFar.verify_stable`, `WordFar.verify_marked`, `WordFar.verify_retain`, `WordClassification.verify_marked`, `WordLattice.verify_poly_eq`, `WordLattice.verify_mem_dilate`, `WordLattice.verify_counts`, `WordLattice.verify_period`

## A06

Reversing one edge and shifting the prefix weights

[SolutionB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/SolutionB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/ChallengeB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652404004)

`Quasi.verifyB_residue_iff`, `WordPoly.verifyB_proper`, `WordSeries.verifyB_series`, `WordFull.verifyB_pole_iff`, `WordFull.verifyB_period_iff`, `WordLattice.verifyB_counts`, `WordLattice.verifyB_period`, `WordPrefix.verifyB_series`, `WordPrefix.verifyB_numerator`, `WordPrefix.verifyB_least`, `WordPrefix.verifyB_lattice`, `WordMarking.verifyB_outside`, `WordMarking.verifyB_fixed_rule`, `WordMarking.verifyB_two`, `WordMarking.verifyB_four`, `WordMarking.verifyB_one_flip`, `WordShift.verifyB_common_iff`, `WordShift.verifyB_all_common`

[SolutionG.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/91a2441e02aec0d593260fb0d8d95af73a74bda3/SolutionG.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/91a2441e02aec0d593260fb0d8d95af73a74bda3/ChallengeG.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51655434721)

`WordPrefix.verifyG_zeros`, `WordPrefix.verifyG_sign_word`, `WordPrefix.verifyG_orders`

## A05

The obstruction to a subquadratic uniform bound

[SolutionE.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/0f014cebeecf88a5c43151877daa1345de69d54b/SolutionE.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/0f014cebeecf88a5c43151877daa1345de69d54b/ChallengeE.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656842950)

`MarkedFull.verifyE_quadratic`, `WordObstruction.verifyE_quadratic`, `WordObstruction.verifyE_no_subquadratic`

## A07

Normalizing a potential at maximal elements

[SolutionB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/SolutionB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/ChallengeB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652404004)

`WordPotential.verifyB_translation`

## A08

Reversal and duality

[SolutionC.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/0dbe45cf0bf7b4697f9214dfa68625aa1a2fcd73/SolutionC.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/0dbe45cf0bf7b4697f9214dfa68625aa1a2fcd73/ChallengeC.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652574823)

`Reverse.verifyC_flip_involutive`, `Reverse.verifyC_flip_prepend`, `Reverse.verifyC_counts_eq`, `Reverse.verifyC_period_iff`, `Reverse.verifyC_clears_iff`

## B01

Boundary conditions on intervals

[SolutionB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/SolutionB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/ChallengeB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652404004)

`WordGeometry.verifyB_segment_ideal`, `WordGeometry.verifyB_connected_segment`, `WordGeometry.verifyB_exists_segment`, `WordGeometry.verifyB_size_iff`

## B02

The denominator from ideals and the period from poles

[SolutionB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/SolutionB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/ChallengeB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652404004)

`WordGeometry.verifyB_size_iff`, `WordGeometry.verifyB_size_iff_vertex`, `WordGeometry.verifyB_D_dvd_iff`, `WordGeometry.verifyB_clears`, `WordPoly.verifyB_proper`, `WordSeries.verifyB_series`, `WordFull.verifyB_T_pos`, `WordFull.verifyB_pole_iff`, `WordFull.verifyB_period_iff`, `WordFull.verifyB_supported`, `WordFull.verifyB_T_dvd_D`, `WordFull.verifyB_collapse_iff`

[SolutionG.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/91a2441e02aec0d593260fb0d8d95af73a74bda3/SolutionG.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/91a2441e02aec0d593260fb0d8d95af73a74bda3/ChallengeG.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51655434721)

`WordPoly.verifyG_nonzero`, `WordTest.verifyG_no_pole`, `WordSeries.verifyG_nonzero`, `WordFull.verifyG_H_ne`

## B03

Dimension, vertex count and the one-extra-vertex criterion

[Solution.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/ed3518097b287db1f370c15252c40159687211eb/Solution.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/ed3518097b287db1f370c15252c40159687211eb/Challenge.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51647731235)

`Inversions.verify_I_one_iff`, `WordDimension.verify_dimension`, `WordVertices.verify_count`, `WordSlice.verify_extra_iff`, `WordSlice.verify_shape`, `WordLattice.verify_poly_eq`

## C01

Product enumeration and ideal support in the exceptional case

[SolutionF.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/SolutionF.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/ChallengeF.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656161203)

`ExceptionalCount.verifyF_formula`, `ExceptionalCount.verifyF_mem_labels`, `ExceptionalCount.verifyF_coeff_labels`, `ExceptionalGeometry.verifyF_supported`, `ExceptionalGeometry.verifyF_clears_iff`

## C05

Ideal sizes with multiplicity and a presentation by relations

[SolutionJ.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/66ac19e1c38ea104db40f82cd246964c9c85bc6d/SolutionJ.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/66ac19e1c38ea104db40f82cd246964c9c85bc6d/ChallengeJ.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656259932)

`ExceptionalIdeals.verifyJ_mem`, `ExceptionalIdeals.verifyJ_injective`, `ExceptionalIdeals.verifyJ_exhaustive`, `ExceptionalIdeals.verifyJ_cardinality`, `ExceptionalIdeals.verifyJ_sizes`, `ExceptionalIdeals.verifyJ_union_inter`, `ExceptionalIdeals.verifyJ_cross_iff`, `ExceptionalMap.verifyJ_kernel`, `ExceptionalMap.verifyJ_feasible`, `ExceptionalMap.verifyJ_weight`, `ExceptionalNormal.verifyJ_normal`, `ExceptionalNormal.verifyJ_image_recover`, `ExceptionalNormal.verifyJ_recover_image`, `ExceptionalNormal.verifyJ_same`, `ExceptionalNormal.verifyJ_fixed`, `ExceptionalNormal.verifyJ_unique`, `ExceptionalNormal.verifyJ_wt_le`, `ExceptionalNormal.verifyJ_mem_fibre`, `ExceptionalNormal.verifyJ_count`, `ExceptionalProduct.verifyJ_wt_add`, `ExceptionalProduct.verifyJ_shift_count`, `ExceptionalProduct.verifyJ_remove`, `ExceptionalProduct.verifyJ_wt_unit`, `ExceptionalProduct.verifyJ_le_unit`, `ExceptionalProduct.verifyJ_step`, `ExceptionalProduct.verifyJ_empty`, `ExceptionalProduct.verifyJ_free`, `ExceptionalProduct.verifyJ_pair_weight`, `ExceptionalProduct.verifyJ_pair_le`, `ExceptionalProduct.verifyJ_subtract_once`, `ExceptionalProduct.verifyJ_factors`, `ExceptionalProduct.verifyJ_product`, `ExceptionalProduct.verifyJ_agree`, `ExceptionalProduct.verifyJ_label_count`

[SolutionF.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/SolutionF.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/ChallengeF.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656161203)

`ExceptionalCount.verifyF_formula`, `ExceptionalCount.verifyF_mem_labels`, `ExceptionalCount.verifyF_coeff_labels`, `ExceptionalGeometry.verifyF_supported`, `ExceptionalGeometry.verifyF_clears_iff`

## C02

Missing orders and the exact ratio

[SolutionF.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/SolutionF.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/ChallengeF.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656161203)

`Exceptional.verifyF_cancellation`, `Exceptional.verifyF_cancellation_cases`, `Exceptional.verifyF_no_larger_multiple`, `Exceptional.verifyF_proper_divisor`, `ExceptionalCount.verifyF_formula`, `ExceptionalCount.verifyF_mem_labels`, `ExceptionalCount.verifyF_coeff_labels`, `ExceptionalPeriod.verifyF_power_unique`, `ExceptionalSeries.verifyF_missing_iff`, `ExceptionalGeometry.verifyF_supported`, `ExceptionalGeometry.verifyF_clears_iff`, `Full.verifyF_period_iff`, `Full.verifyF_least_period`, `Full.verifyF_clears`, `Full.verifyF_exact_ratio`

## C03

The sharp threshold and the preceding length

[SolutionF.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/SolutionF.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/ChallengeF.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656161203)

`Exceptional.verifyF_fixed_m`, `Exceptional.verifyF_sharp`, `ExceptionalPeriod.verifyF_ratio_long_arm`, `ExceptionalPeriod.verifyF_unbounded`, `ExceptionalPeriod.verifyF_sharp_ratio`, `ExceptionalSeries.verifyF_missing_iff`, `Full.verifyF_exact_ratio`

## C04

The shortest suffix and the eight-vertex example

[SolutionF.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/SolutionF.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/fe9cd63527f44169d6e9a95d18bc76707d60ee0f/ChallengeF.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656161203)

`One.verifyF_cancellation`, `One.verifyF_prime_ratio`, `One.verifyF_collapse_iff`, `IntroExamples.verifyF_series_eq`, `IntroExamples.verifyF_numerator`, `IntroExamples.verifyF_missing_iff`, `IntroExamples.verifyF_six`, `IntroExamples.verifyF_eight`, `verifyF_path_period_iff`, `verifyF_path_minimal`, `verifyF_fixedSum_collapse`, `verifyF_geometric_lcm`

## D01

Marked transfer, support and the Gaussian factor

[SolutionG.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/91a2441e02aec0d593260fb0d8d95af73a74bda3/SolutionG.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/91a2441e02aec0d593260fb0d8d95af73a74bda3/ChallengeG.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51655434721)

`WordPoly.verifyG_nonzero`, `WordSeries.verifyG_nonzero`, `WordNonneg.verifyG_A_ne_zero`, `WordConditional.verifyG_mem_rows`, `WordConditional.verifyG_mem_full`, `WordConditional.verifyG_start`, `WordConditional.verifyG_step`, `WordTransfer.verifyG_at_one`, `WordTransfer.verifyG_minus`, `WordTransfer.verifyG_plus`, `WordTransfer.verifyG_drop`, `WordTransfer.verifyG_conditional`, `WordTransfer.verifyG_at_lower_bound`, `WordTransfer.verifyG_constant`, `WordCoefficient.verifyG_lift_int`, `WordCoefficient.verifyG_coeff`, `WordCoefficient.verifyG_gaussian`, `WordCoefficient.verifyG_at_cut`, `WordCoefficient.verifyG_locations`, `WordCoefficient.verifyG_support`, `WordCoefficient.verifyG_top`, `WordDensity.verifyG_positive`, `WordDensity.verifyG_endpoint`

[SolutionC.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/0dbe45cf0bf7b4697f9214dfa68625aa1a2fcd73/SolutionC.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/0dbe45cf0bf7b4697f9214dfa68625aa1a2fcd73/ChallengeC.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652574823)

`WordExpansion.verifyC_entry_eq`, `WordExpansion.verifyC_entry_shift`, `WordExpansion.verifyC_entry_constant`

## D02

Separating the suffix, specialization at one and degrees

[SolutionG.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/91a2441e02aec0d593260fb0d8d95af73a74bda3/SolutionG.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/91a2441e02aec0d593260fb0d8d95af73a74bda3/ChallengeG.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51655434721)

`WordPoly.verifyG_nonzero`, `WordSeries.verifyG_nonzero`, `WordFull.verifyG_H_ne`, `WordCoefficient.verifyG_locations`, `WordAtOne.verifyG_sum`, `WordRankCount.verifyG_value`, `WordRankCount.verifyG_positive`, `WordRankCount.verifyG_entry_sum`, `WordRankCount.verifyG_total`, `WordRankCount.verifyG_specialize`

[SolutionB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/SolutionB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/ChallengeB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652404004)

`WordGeometry.verifyB_segment_ideal`, `WordGeometry.verifyB_connected_segment`, `WordGeometry.verifyB_exists_segment`, `WordGeometry.verifyB_size_iff`, `WordSeries.verifyB_series`, `WordExpansion.verifyB_expand`, `WordArray.verifyB_specialize`

[SolutionC.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/0dbe45cf0bf7b4697f9214dfa68625aa1a2fcd73/SolutionC.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/0dbe45cf0bf7b4697f9214dfa68625aa1a2fcd73/ChallengeC.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652574823)

`WordExpansion.verifyC_expand`, `WordExpansion.verifyC_entry_eq`, `WordExpansion.verifyC_entry_shift`, `WordExpansion.verifyC_entry_constant`, `WordAtOne.verifyC_eval`, `WordSpan.verifyC_coeff_bound`, `WordSpan.verifyC_bound`, `WordInitial.verifyC_number`, `WordInitial.verifyC_initial`, `WordInitial.verifyC_other`, `WordInitial.verifyC_specialize`

## D03

Two marked families with the same simple substitution root

[SolutionB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/SolutionB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/ChallengeB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652404004)

`WordField.verifyB_root_iff`, `WordField.verifyB_slope`, `WordField.verifyB_classify`, `WordField.verifyB_simple`, `WordField.verifyB_weak_iff`

## D04

Descent polynomials at negative integers

[SolutionK.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/e0c3ed4dbf7a9b49d276395a894d7ab465bd7f85/SolutionK.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/e0c3ed4dbf7a9b49d276395a894d7ab465bd7f85/ChallengeK.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656930271)

`WordDescentPoly.verifyK_eval_prefix`, `WordDescentPoly.verifyK_at_size`, `WordDescentPoly.verifyK_large`, `WordDescentPoly.verifyK_counts`, `WordDescentPoly.verifyK_unique`, `WordDescentPoly.verifyK_depends`, `WordDescentPoly.verifyK_recurrence`, `WordDescentPoly.verifyK_pascal`, `WordDescentPoly.verifyK_negative`

[SolutionG.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/91a2441e02aec0d593260fb0d8d95af73a74bda3/SolutionG.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/91a2441e02aec0d593260fb0d8d95af73a74bda3/ChallengeG.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51655434721)

`WordRankCount.verifyG_value`, `WordRankCount.verifyG_specialize`, `WordDescentPoly.verifyG_comparison`

## E01

Inclusion-exclusion, major index and shuffles with a prescribed last entry

[SolutionH.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/f9ea414682d6670e3b0d992064d8d60d17c24240/SolutionH.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/f9ea414682d6670e3b0d992064d8d60d17c24240/ChallengeH.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51654967947)

`WordPascal.verifyH_mixed`, `MajorIndex.verifyH_formula`, `MajorIndex.verifyH_degree`, `MajorIndex.verifyH_proper`, `MajorIndex.verifyH_value`, `WordLabelling.verifyH_compatible`, `WordLabelling.verifyH_exists_labels`, `WordLabelling.verifyH_series`, `WordLabelling.verifyH_numerator`, `TiedWeight.verifyH_indicator`, `TiedWeight.verifyH_count`, `TiedWeight.verifyH_series`, `TiedSlice.verifyH_lattice`, `FixedShuffle.verifyH_pinned`, `FixedShuffle.verifyH_fixed`, `ShuffleSum.verifyH_expansion`, `ShuffleSum.verifyH_series`, `WordJoin.verifyH_series`, `WordShuffle.verifyH_faces`, `WordShuffle.verifyH_clears`, `WordShuffle.verifyH_expansion`, `WordShuffle.verifyH_terms`, `WordShuffle.verifyH_bounds`

[SolutionB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/SolutionB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/ChallengeB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652404004)

`WordGeometry.verifyB_clears`, `WordSeries.verifyB_series`, `WordLattice.verifyB_period`, `WordPrefix.verifyB_numerator`

## E21

First-edge recurrence and positive Gaussian expansion

[SolutionC.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/0dbe45cf0bf7b4697f9214dfa68625aa1a2fcd73/SolutionC.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/0dbe45cf0bf7b4697f9214dfa68625aa1a2fcd73/ChallengeC.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652574823)

`WordAtoms.verifyC_bounds`, `WordAtoms.verifyC_mono`, `WordAtoms.verifyC_pos`, `WordAtoms.verifyC_expansion`, `WordMass.verifyC_grow_le`

[SolutionB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/SolutionB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/ChallengeB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652404004)

`WordSeries.verifyB_series`

## E22

Large remainders at primitive roots

[SolutionB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/SolutionB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/ChallengeB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652404004)

`WordFar.verifyB_nonzero`

## E20

The short remainder estimate

[SolutionB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/SolutionB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/ChallengeB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652404004)

`WordField.verifyB_root_iff`, `WordField.verifyB_classify`, `WordShort.verifyB_iff_field`

[SolutionC.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/0dbe45cf0bf7b4697f9214dfa68625aa1a2fcd73/SolutionC.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/0dbe45cf0bf7b4697f9214dfa68625aa1a2fcd73/ChallengeC.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652574823)

`WordSpan.verifyC_coeff_bound`, `WordSpan.verifyC_bound`

## E23

Least and positive periods beyond the quadratic threshold

[Solution.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/ed3518097b287db1f370c15252c40159687211eb/Solution.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/ed3518097b287db1f370c15252c40159687211eb/Challenge.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51647731235)

`WordGeometry.verify_clears`, `WordFull.verify_period_iff`, `WordFar.verify_stable`, `WordFar.verify_marked`, `WordFar.verify_weak_case`, `WordLattice.verify_counts`, `WordLattice.verify_period`, `WordLattice.verify_ehrhart_period`

## E24

Retention of every supported order

[Solution.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/ed3518097b287db1f370c15252c40159687211eb/Solution.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/ed3518097b287db1f370c15252c40159687211eb/Challenge.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51647731235)

`WordGeometry.verify_size_iff_vertex`, `WordFull.verify_pole_iff`, `WordFar.verify_retain`

## E06

Torsion points and binomial components

[SolutionC.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/0dbe45cf0bf7b4697f9214dfa68625aa1a2fcd73/SolutionC.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/0dbe45cf0bf7b4697f9214dfa68625aa1a2fcd73/ChallengeC.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652574823)

`WordTorsion.verifyC_nonvertical`, `WordTorsion.verifyC_vertical_formula`, `WordTorsion.verifyC_vertical`, `WordTorsion.verifyC_finite`

## F01

The integer criterion and maximal prime powers

[SolutionB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/SolutionB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/ChallengeB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652404004)

`WordGeometry.verifyB_size_iff`, `WordGeometry.verifyB_D_dvd_iff`, `WordGeometry.verifyB_clears`, `WordSeries.verifyB_series`, `WordExpansion.verifyB_expand`, `WordMoments.verifyB_den_ne_zero`, `WordFull.verifyB_T_pos`, `WordFull.verifyB_pole_iff`, `WordFull.verifyB_period_iff`, `WordFull.verifyB_supported`, `WordFull.verifyB_T_dvd_D`, `WordFull.verifyB_collapse_iff`, `WordValuation.verifyB_valuation`, `WordValuation.verifyB_collapse_iff_zero`, `WordArray.verifyB_specialize`, `WordArray.verifyB_exponent_eq`, `WordArray.verifyB_expansion`, `WordArray.verifyB_moments`, `WordArray.verifyB_energies`, `WordArray.verifyB_pole_iff`, `WordArray.verifyB_hit_iff`, `WordArray.verifyB_zero_iff`, `WordArray.verifyB_collapse_iff_zero`

[SolutionG.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/91a2441e02aec0d593260fb0d8d95af73a74bda3/SolutionG.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/91a2441e02aec0d593260fb0d8d95af73a74bda3/ChallengeG.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51655434721)

`WordTest.verifyG_no_pole`, `WordFull.verifyG_H_ne`

## F02

Compressed prefixes, bit bounds and output size

[SolutionR.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/1c756d5dd6cd27e71b73f0e1dc20f395d7e6866b/SolutionR.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/1c756d5dd6cd27e71b73f0e1dc20f395d7e6866b/ChallengeR.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51709074116)

`BitModel.verifyR_reduction`

[SolutionL.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/232d3337ca2dbb1edebdad55b0333d1a7bf63530/SolutionL.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/232d3337ca2dbb1edebdad55b0333d1a7bf63530/ChallengeL.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51659161155)

`BinaryPrefix.bracket`, `BinaryPrefix.root_spec`, `BinaryPrefix.root_of_power`, `BinaryPrefix.eligible`, `BinaryPrefix.maximal`, `BinaryPrefix.recover`, `BinaryPrefix.prime_test`, `BinaryPrefix.candidates`, `BinaryPrefix.missing_iff`, `BinaryPrefix.hit_ratio`, `BinaryPrefix.hit_of_lost`, `BinaryPrefix.correct`, `BinaryPrefix.query_bound`, `BinaryPrefix.two_queries`, `BinaryPrefix.power_bound`

[SolutionQ.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/105c419b89a58f292d70a7099e2e1ff62e14de33/SolutionQ.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/105c419b89a58f292d70a7099e2e1ff62e14de33/ChallengeQ.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51667563673)

`PoleOutput.cancel`, `PoleOutput.expansion`, `PoleOutput.all_orders`, `PoleOutput.exponential`

## H08

Multiplicity at most two for a Gaussian binomial minus a monomial

[SolutionI.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/e1c37a56d25f231c6a069c10590306147295b17d/SolutionI.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/e1c37a56d25f231c6a069c10590306147295b17d/ChallengeI.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51654216661)

`CentreOrder.verifyI_at_root`, `CentreOrder.verifyI_gaussian`

## H01

Central case, ratios and sharp thresholds

[SolutionE.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/0f014cebeecf88a5c43151877daa1345de69d54b/SolutionE.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/0f014cebeecf88a5c43151877daa1345de69d54b/ChallengeE.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656842950)

`MarkedCount.verifyE_h_range`, `MarkedCount.verifyE_mem_labels`, `MarkedCount.verifyE_coeff_labels`, `MarkedCount.verifyE_series`, `MarkedCount.verifyE_B_positions`, `MarkedPeriod.verifyE_clears`, `MarkedFull.verifyE_sequence_eq`, `CentreRatio.verifyE_dichotomy`, `CentreRatio.verifyE_ratio_iff`, `CentreRatio.verifyE_odd_ratio`, `CentreRatio.verifyE_long_ratio_iff`, `CentreRatio.verifyE_long_one_iff`, `CentreRatio.verifyE_sharp`, `CentreRatio.verifyE_sharp_ratio_iff`, `CentreRatio.verifyE_six_two`, `CentreRatio.verifyE_four_one`, `CentreMissing.verifyE_missing_supported`, `CentreFull.verifyE_multiplicity`, `CentreFull.verifyE_numerator_ne_zero`, `CentreFull.verifyE_pole_iff`, `CentreFull.verifyE_period`, `CentreFull.verifyE_period_full_iff`, `CentreFull.verifyE_from_labels`, `CentreFull.verifyE_least`, `CentreFull.verifyE_classification`, `CentreFull.verifyE_unbounded`, `CentreFull.verifyE_examples`

[SolutionI.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/e1c37a56d25f231c6a069c10590306147295b17d/SolutionI.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/e1c37a56d25f231c6a069c10590306147295b17d/ChallengeI.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51654216661)

`CentreOrder.verifyI_at_root`, `CentreOrder.verifyI_gaussian`

## H02

Off-center multiplicities, missing orders and least period

[SolutionE.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/0f014cebeecf88a5c43151877daa1345de69d54b/SolutionE.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/0f014cebeecf88a5c43151877daa1345de69d54b/ChallengeE.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656842950)

`MarkedRoot.verifyE_root_iff`, `MarkedRoot.verifyE_large_iff`, `MarkedRoot.verifyE_supported_iff`, `MarkedRoot.verifyE_multiplicity`, `MarkedRoot.verifyE_poles`, `MarkedCount.verifyE_h_range`, `MarkedCount.verifyE_mem_labels`, `MarkedCount.verifyE_coeff_labels`, `MarkedCount.verifyE_series`, `MarkedCount.verifyE_B_positions`, `MarkedPeriod.verifyE_clears`, `MarkedPeriod.verifyE_missing_iff`, `MarkedPeriod.verifyE_power_loss_cases`, `MarkedPeriod.verifyE_loss_unique`, `MarkedPeriod.verifyE_prime_ratio`, `MarkedPeriod.verifyE_equal_iff`, `MarkedPeriod.verifyE_dichotomy`, `MarkedFull.verifyE_sequence_eq`, `MarkedFull.verifyE_period_iff_count`, `MarkedFull.verifyE_least`, `MarkedFull.verifyE_ratio`

## H06

Weighted series for marked suffixes and a strict prefix

[SolutionE.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/0f014cebeecf88a5c43151877daa1345de69d54b/SolutionE.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/0f014cebeecf88a5c43151877daa1345de69d54b/ChallengeE.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656842950)

`MarkedCount.verifyE_h_range`, `MarkedCount.verifyE_mem_labels`, `MarkedCount.verifyE_coeff_labels`, `MarkedCount.verifyE_series`, `MarkedCount.verifyE_B_positions`, `MarkedFull.verifyE_sequence_eq`

[SolutionB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/SolutionB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/d9d94250b3bb01003daa885f323faa567a24ebb7/ChallengeB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51652404004)

`WordPrefix.verifyB_series`, `WordPrefix.verifyB_numerator`, `WordPrefix.verifyB_least`, `WordPrefix.verifyB_lattice`

## H07

Two missing orders and retention by a higher multiple

[SolutionE.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/0f014cebeecf88a5c43151877daa1345de69d54b/SolutionE.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/0f014cebeecf88a5c43151877daa1345de69d54b/ChallengeE.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656842950)

`CentreRatio.verifyE_six_two`, `CentreRatio.verifyE_four_one`, `CentreFull.verifyE_period`, `CentreFull.verifyE_period_full_iff`, `CentreFull.verifyE_examples`

## H03

Long arms, bounds and equality cases

[SolutionE.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/0f014cebeecf88a5c43151877daa1345de69d54b/SolutionE.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/0f014cebeecf88a5c43151877daa1345de69d54b/ChallengeE.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656842950)

`MarkedCount.verifyE_h_range`, `MarkedCount.verifyE_mem_labels`, `MarkedCount.verifyE_coeff_labels`, `MarkedCount.verifyE_series`, `MarkedCount.verifyE_B_positions`, `MarkedBridge.verifyE_lost_power_iff`, `MarkedBridge.verifyE_sharp`, `MarkedBridge.verifyE_attained`, `MarkedBudget.verifyE_sharp`, `MarkedBudget.verifyE_equality_iff`, `MarkedPeriod.verifyE_clears`, `MarkedPeriod.verifyE_missing_iff`, `MarkedPeriod.verifyE_power_loss_cases`, `MarkedPeriod.verifyE_loss_unique`, `MarkedPeriod.verifyE_prime_ratio`, `MarkedPeriod.verifyE_equal_iff`, `MarkedPeriod.verifyE_dichotomy`, `MarkedFull.verifyE_sequence_eq`, `MarkedFull.verifyE_period_iff_count`, `MarkedFull.verifyE_least`, `MarkedFull.verifyE_criterion`, `MarkedFull.verifyE_cost`, `MarkedFull.verifyE_ratio`, `MarkedFull.verifyE_long_equal_iff`, `MarkedFull.verifyE_realized`, `MarkedFull.verifyE_quadratic`, `WordObstruction.verifyE_quadratic`, `WordObstruction.verifyE_no_subquadratic`

## H04

Multiplicity for a single weak minus

[SolutionD.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/6addaa07113f31861376f20b94cf33e7f1eccd8e/SolutionD.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/6addaa07113f31861376f20b94cf33e7f1eccd8e/ChallengeD.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656723107)

`SingleCount.verifyD_formula`, `SingleCount.verifyD_mem_labels`, `SingleFull.verifyD_series`, `SingleProfile.verifyD_root_iff`, `SingleProfile.verifyD_at_order_one`, `SingleProfile.verifyD_poles`, `SingleProfile.verifyD_series_poles`

[SolutionI.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/e1c37a56d25f231c6a069c10590306147295b17d/SolutionI.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/e1c37a56d25f231c6a069c10590306147295b17d/ChallengeI.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51654216661)

`CentreOrder.verifyI_at_root`, `CentreOrder.verifyI_gaussian`

## H05

Two sharp weak-edge thresholds

[SolutionD.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/6addaa07113f31861376f20b94cf33e7f1eccd8e/SolutionD.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/6addaa07113f31861376f20b94cf33e7f1eccd8e/ChallengeD.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51656723107)

`Single.verifyD_candidate_large`, `Single.verifyD_sharp_iff`, `Single.verifyD_odd_family`, `Single.verifyD_odd_family_not_power`, `Single.verifyD_prime_ratio`, `Single.verifyD_linear_lcm`, `Single.verifyD_sharp_lcm`, `Single.verifyD_odd_lcm`, `Single.verifyD_quadratic`, `SingleCount.verifyD_formula`, `SingleCount.verifyD_mem_labels`, `SingleFull.verifyD_large`, `SingleFull.verifyD_series`, `SingleFull.verifyD_period_iff`, `SingleFull.verifyD_least_period`, `SingleFull.verifyD_clears`, `SingleFull.verifyD_missing_iff`

## K01

The 1,023 paths, 1,330 triples and 1,953 single-minus checks

[SolutionP.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/7563fef37519d8658af2412432936c3b5c636b5a/SolutionP.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/7563fef37519d8658af2412432936c3b5c636b5a/ChallengeP.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51664881665)

`TripleValue.as_sum`, `TripleValue.coeff_bound`, `TripleValue.eval_nonneg`, `TripleValue.leading`, `TripleValue.tail`, `TripleValue.start`, `TripleValue.step`, `TripleValue.fac_pos`, `TripleValue.fac_eq`, `TripleValue.gaussian`, `TripleValue.value`, `TripleScreen.length`, `TripleScreen.same`, `TripleScreen.multiple`, `TripleScreen.test_dvd`, `TripleScreen.phi_eval`, `TripleScreen.bound`, `TripleDigits.unique`, `TripleDigits.eval_encode`, `TripleDigits.eval_block`, `TripleDigits.bounds`, `TripleDigits.bounded`, `TripleDigits.certify`, `TripleLoss.root`, `TripleLoss.vanish`, `TripleLoss.collapse`, `TripleCensus.checked`, `TripleCensus.correct`, `TripleCensus.as_sum`, `TripleCensus.size`, `TripleCensus.coordinates`, `TripleCensus.count`, `TripleCensus.suffix`, `TripleCensus.reverse`

[SolutionN.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/fb842e8075acfd5df9079ebbf82eb2de9198b417/SolutionN.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/fb842e8075acfd5df9079ebbf82eb2de9198b417/ChallengeN.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51660225859)

`ScanCounts.drop_iff`, `ScanCounts.check`, `ScanCounts.division`, `ScanCounts.sum_range`, `ScanCounts.coordinates`, `ScanCounts.paths`, `ScanCounts.small`, `ScanCounts.reductions`

[SolutionO.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/54c9d4639b78f5941a917243c1e610e09cd5c3e1/SolutionO.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/54c9d4639b78f5941a917243c1e610e09cd5c3e1/ChallengeO.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51664803024)

`PathDivision.image`, `PathDivision.stops`, `PathDivision.unique`, `PathDivision.multiplicity`, `PathDivision.paths`

## K07

The 14,184,328 pairs, two losses and the 27-vertex fallback

[SolutionAL.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/5a209c16b85fe4caa644a38fd3dcbe907085cbf2/SolutionAL.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/5a209c16b85fe4caa644a38fd3dcbe907085cbf2/ChallengeAL.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51734884381)

`SearchBatch.verifyAL_partition`, `SearchBatch.verifyAL_losses`, `SearchBatch.verifyAL_line`

[SolutionM.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/7bf2ef86e41d693564ccfcb432130619fb23df45/SolutionM.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/7bf2ef86e41d693564ccfcb432130619fb23df45/ChallengeM.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51660153352)

`ScanProof.prefix_size`, `ScanProof.long_size`, `ScanProof.large_power`, `ScanProof.transfer`, `ScanProof.certify`, `ScanProof.small_order`, `ScanProof.cut_order`, `ScanProof.screen`

[SolutionN.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/fb842e8075acfd5df9079ebbf82eb2de9198b417/SolutionN.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/fb842e8075acfd5df9079ebbf82eb2de9198b417/ChallengeN.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51660225859)

`ScanCounts.drop_iff`, `ScanCounts.check`, `ScanCounts.sum_range`, `ScanCounts.scan_total`, `ScanCounts.fallback`, `ScanCounts.two_examples`

[SolutionQ.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/105c419b89a58f292d70a7099e2e1ff62e14de33/SolutionQ.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/105c419b89a58f292d70a7099e2e1ff62e14de33/ChallengeQ.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51667563673)

`LongReversal.exact_multiple`, `LongReversal.cutoff`, `LongReversal.all_lengths`, `LongReversal.ratio`, `LongReversal.scan`, `SieveFallback.phi_two`, `SieveFallback.actual`, `SieveFallback.probe_dvd`, `SieveFallback.primes`, `SieveFallback.bound`, `SieveFallback.cover_prefix`, `SieveFallback.cuts_dvd`, `SieveFallback.sound`, `SieveFallback.kernel`, `SieveFallback.fallback`

[SolutionS.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/6746bc6bc61ce13f5af2f47f71af63c0ce41c277/SolutionS.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/6746bc6bc61ce13f5af2f47f71af63c0ce41c277/ChallengeS.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51712419264)

`SearchRegion.verifyS_partition`, `SearchRegion.verifyS_overlap`, `SearchRegion.verifyS_known`

[SolutionT.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/659648634b42548952c5943414dd943cd72cbfc3/SolutionT.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/659648634b42548952c5943414dd943cd72cbfc3/ChallengeT.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51717775906)

`BatchSmall.verifyT_short`, `BatchSmall.verifyT_block`

[SolutionU.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/e07d2e5beb64eb8cd28cbf8c3b2041510ac27e5d/SolutionU.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/e07d2e5beb64eb8cd28cbf8c3b2041510ac27e5d/ChallengeU.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51718916444)

`BatchMid.verifyU_band`, `BatchMid.verifyU_edge`

[SolutionW.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/930ec4d50f7c4998a0a07b148005b35179eb6fb1/SolutionW.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/930ec4d50f7c4998a0a07b148005b35179eb6fb1/ChallengeW.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51721855758)

`SearchBatch.verifyW_band`

[SolutionV.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/13e290bad981ae4abeb4254fe8f2440433ba1439/SolutionV.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/13e290bad981ae4abeb4254fe8f2440433ba1439/ChallengeV.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51723038574)

`SearchBatch.verifyV_band`

[SolutionX.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/2f6777f467881e3dfe377147dd1160084cf56ae5/SolutionX.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/2f6777f467881e3dfe377147dd1160084cf56ae5/ChallengeX.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51723415364)

`SearchBatch.verifyX_band`

[SolutionY.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/f6635b6e0df1d304a15b870eada83be3d4bd9813/SolutionY.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/f6635b6e0df1d304a15b870eada83be3d4bd9813/ChallengeY.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51724491634)

`SearchBatch.verifyY_band`

[SolutionZ.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/478316b02a92d630777c16e9cd80a7ae7af012b2/SolutionZ.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/478316b02a92d630777c16e9cd80a7ae7af012b2/ChallengeZ.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51725244014)

`SearchBatch.verifyZ_band`

[SolutionAA.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/a1275cff7d0b3c90a87e1261a82e18aaec99945c/SolutionAA.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/a1275cff7d0b3c90a87e1261a82e18aaec99945c/ChallengeAA.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51725699531)

`SearchBatch.verifyAA_band`

[SolutionAB.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/a38ba6cf77b25fe7854ef9816cde05bcced9d614/SolutionAB.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/a38ba6cf77b25fe7854ef9816cde05bcced9d614/ChallengeAB.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51726094336)

`SearchBatch.verifyAB_band`

[SolutionAC.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/fb4601f4fc6a3818e9c9ca8618910d48d0181957/SolutionAC.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/fb4601f4fc6a3818e9c9ca8618910d48d0181957/ChallengeAC.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51726631966)

`SearchBatch.verifyAC_band`

[SolutionAD.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/1bac4d0beba831e020993738f0652f779b946576/SolutionAD.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/1bac4d0beba831e020993738f0652f779b946576/ChallengeAD.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51727329733)

`SearchBatch.verifyAD_band`

[SolutionAE.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/cc37a63460055f02d0045281e19a4c7e1a706c87/SolutionAE.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/cc37a63460055f02d0045281e19a4c7e1a706c87/ChallengeAE.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51728131311)

`SearchBatch.verifyAE_band`

[SolutionAF.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/a76f97c4c6dc72787c4d58c7526e0e18c36110c1/SolutionAF.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/a76f97c4c6dc72787c4d58c7526e0e18c36110c1/ChallengeAF.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51728749772)

`SearchBatch.verifyAF_band`

[SolutionAG.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/cf8393a5826f1c2f04a891fc86e837f513469526/SolutionAG.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/cf8393a5826f1c2f04a891fc86e837f513469526/ChallengeAG.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51729541837)

`SearchBatch.verifyAG_band`

[SolutionAH.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/415b1d9401b34302c51a7b7de916e39d1546018a/SolutionAH.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/415b1d9401b34302c51a7b7de916e39d1546018a/ChallengeAH.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51730713001)

`SearchBatch.verifyAH_band`

[SolutionAI.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/65f0caaf6f35042d897bb696c39986c3be6e84c0/SolutionAI.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/65f0caaf6f35042d897bb696c39986c3be6e84c0/ChallengeAI.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51731499199)

`SearchBatch.verifyAI_band`

[SolutionAJ.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/54c124aa41c4a776ee067425ee4b84feeb162eac/SolutionAJ.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/54c124aa41c4a776ee067425ee4b84feeb162eac/ChallengeAJ.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51733110646)

`SearchBatch.verifyAJ_band`

[SolutionAK.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/37c639b441dca3b1bbd165f9d4e72185c672415d/SolutionAK.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/37c639b441dca3b1bbd165f9d4e72185c672415d/ChallengeAK.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51734390258)

`SearchBatch.verifyAK_band`

[Combined proof](VerifiedSearch.lean)

`SearchBatch.all_pairs`, `SearchBatch.exactly_two`, `SearchBatch.on_line`

## K08

The 152 integral substitution roots among 10,922 inputs

[SolutionI.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/e1c37a56d25f231c6a069c10590306147295b17d/SolutionI.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/e1c37a56d25f231c6a069c10590306147295b17d/ChallengeI.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51654216661)

`Census.verifyI_marked`

## K10

The 71,877 cyclotomic division checks

[SolutionI.lean](https://github.com/XenoAmess/path-periods-lean-v1/blob/e1c37a56d25f231c6a069c10590306147295b17d/SolutionI.lean) · [Challenge](https://github.com/XenoAmess/path-periods-lean-v1/blob/e1c37a56d25f231c6a069c10590306147295b17d/ChallengeI.lean) · [Full preflight](https://github.com/XenoAmess/path-periods-lean-v1/actions/runs/51654216661)

`CentreOrder.verifyI_gaussian`, `CyclotomicDivision.verifyI_iff_mult`, `GaussianCensus.verifyI_zero_test`, `GaussianCensus.verifyI_exact_order`, `GaussianCensus.verifyI_division`, `Census.verifyI_roots`, `Census.verifyI_division_counts`, `Census.verifyI_termination`
