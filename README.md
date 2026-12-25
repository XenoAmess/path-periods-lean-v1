# Ehrhart Period Collapse for Path Posets

[Preprint 1.0 by Jin Xu](https://doi.org/10.5281/zenodo.25610594) · [Read the paper](https://zenodo.org/records/25610594/preview/main.pdf)

## Proofs for version 1.0

[Find all 41 results, declarations and full preflight runs in paper order](PROOFS.md)

The [Zenodo record](https://doi.org/10.5281/zenodo.25610594) preserves the paper and the files available at publication. This repository also contains later proofs for the same statements. Each comparison has a separate theorem list and a matching challenge and solution. Earlier descriptions of partial ranges refer to the corresponding comparisons.

For the search in Section 8, [VerifiedSearch.lean](VerifiedSearch.lean) combines eighteen unconditional results on disjoint ranges. The two losses have suffix lengths 8 and 26 and prefix lengths 44 and 134, respectively. The proof covers the finite domain specified in the paper. A uniform linear bound for unrestricted suffix lengths remains open.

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

## Reversal, suffix expansion and torsion points

Reversing the path and switching signs preserves the counts and denominator. The positive Gaussian expansion controls the path numerator. The bivariate suffix polynomial has only finitely many torsion zeros outside its vertical components and integral monomial graphs.

The 25 targets include a direct proof for the path polynomial in the qualitative discussion of cyclotomic points. The six modules with Torsion in their names extend the preprint archive. They prove this special case after publication using averages of roots of unity and restrictions to one-parameter curves. No general bound for arbitrary curves is claimed. These extra modules keep the toolchain and libraries of version 1.0. See `comparator-C.json`, `ChallengeC.lean` and `SolutionC.lean`. Use `lake build ChallengeC SolutionC` to check these modules.

## Weak paths with one reversed edge

For weak edges and one reversed edge we compute the multiplicity at each order, the least period and the missing orders, and prove sharp bounds for the two thresholds.

The residue formula uses the size of the left chain. The period and threshold results require at least three vertices in the right chain. See `comparator-D.json`, `ChallengeD.lean` and `SolutionD.lean`. Use `lake build ChallengeD SolutionD` to check these modules.

## Marked paths with one reversed edge

The two arms carry arbitrary strictness patterns. We determine the central and noncentral cancellations, classify the lost prime powers and give the sharp bounds in terms of the marks.

The targets include both central examples and the obstruction to a uniform subquadratic threshold. See `comparator-E.json`, `ChallengeE.lean` and `SolutionE.lean`. Use `lake build ChallengeE SolutionE` to check these modules.

## Gaussian multiplicities and two finite counts

A Gaussian binomial minus a monomial has root multiplicity at most two at roots of unity. The targets include the cyclotomic division criterion and the two finite counts for marked suffixes and Gaussian multiplicities.

These are statements about the mathematical counts in the preprint. They do not certify any particular Python implementation. See `comparator-I.json`, `ChallengeI.lean` and `SolutionI.lean`. Use `lake build ChallengeI SolutionI` to check these modules.

## Exceptional paths of every length

The product and the arithmetic cancellation criterion yield the exact period ratio at every pair of arm lengths, its sharp threshold, the prime family and the introductory examples.

The last group of proofs in the umbrella module PathPeriods.lean is reproduced in the solution from the line opening Count, Poles and Quasi. This avoids importing unrelated modules. See `comparator-F.json`, `ChallengeF.lean` and `SolutionF.lean`. Use `lake build ChallengeF SolutionF` to check these modules.

## Linear extensions and strict marks

The major index enumerates the marked labels. Inclusion and exclusion at tied edges and a shuffle with fixed final entry give further descriptions of the series.

The statements distinguish the strict conditions on the labels from the closed slice used for denominators. See `comparator-H.json`, `ChallengeH.lean` and `SolutionH.lean`. Use `lake build ChallengeH SolutionH` to check these modules.

## Transfer, support and specialization

We verify conditional weights, marked transfers, the Gaussian factors and coefficient support, and the interpretation of evaluation at one by linear extensions.

Additional targets compare orders before and after a strict prefix and relate the expansion to the descent polynomial. See `comparator-G.json`, `ChallengeG.lean` and `SolutionG.lean`. Use `lake build ChallengeG SolutionG` to check these modules.

## Descent polynomials

The polynomial for the prescribed descent set satisfies a recurrence and gives identities at negative integral arguments.

The comparison with the specialized cut expansion is in ChallengeG. See `comparator-K.json`, `ChallengeK.lean` and `SolutionK.lean`. Use `lake build ChallengeK SolutionK` to check these modules.

## The ideal relation for the exceptional shape

We determine all connected ideals and their sizes. The relation between the crossing ideals gives a unique normal form and the product formula for the series.

Both arm lengths may be zero. The product is checked against the label counts. See `comparator-J.json`, `ChallengeJ.lean` and `SolutionJ.lean`. Use `lake build ChallengeJ SolutionJ` to check these modules.

## Two primality queries for the exceptional shape

For all lengths of the two arms, integer bisection and the maximal exact power yield the period ratio using at most two primality queries. The supporting statements bound the bases, exponents and powers compared in each bisection.

This proof was added after the preprint release. It treats the exceptional branch. It does not establish the complete bit complexity of the general algorithm. See `comparator-L.json`, `ChallengeL.lean` and `SolutionL.lean`. Use `lake build ChallengeL SolutionL` to check these modules.

## Long-prefix witnesses

If every specified prime power has a certified pole at the indicated order, the least period equals the vertex denominator. The certificate may use a different field at each order.

This post-release proof gives a sufficient criterion and explains the transfer from a primitive root in a field to the complex pole test. It does not include an exhaustive replay of the long-prefix scan. See `comparator-M.json`, `ChallengeM.lean` and `SolutionM.lean`. Use `lake build ChallengeM SolutionM` to check these modules.

## Checks for the single reversal and finite index ranges

We connect the one-reversal residue test to rational cyclotomic division and count the reductions on 1953 paths. The other targets check index totals, the two observed examples and the fallback at 27 vertices.

These post-release results do not certify the Python implementation, the total of 35 three-run collapses or exhaustion of the long-prefix search. See `comparator-N.json`, `ChallengeN.lean` and `SolutionN.lean`. Use `lake build ChallengeN SolutionN` to check these modules.

## Cyclotomic division for all orientations

For any marked path and each positive order, repeated cyclotomic division of the signed cut numerator has a unique stopping point. The resulting pole multiplicity agrees with the first surviving integer moment.

The argument includes singleton paths and applies to every orientation counted in Section 8. The solution is the unmodified PathDivision module. Theorems quantify over the mathematical procedures and make no assertion about the implementation of a Python interpreter. See `comparator-O.json`, `ChallengeO.lean` and `SolutionO.lean`. Use `lake build ChallengeO SolutionO` to check these modules.

## Exactly 35 collapses among 1,330 positive triples

For all three-run paths with positive run lengths and at most 22 vertices, exactly 35 have least quasiperiod smaller than the vertex denominator. The Lean kernel checks each case by integer nondivisibility or an explicit polynomial quotient.

The five proof modules are concatenated in dependency order. Each quotient is checked using the factorial coefficient bound on the marked path numerator. The counted value is a sum of indicators of actual period loss. No external table is accepted as a premise. See `comparator-P.json`, `ChallengeP.lean` and `SolutionP.lean`. Use `lake build ChallengeP SolutionP` to check these modules.

## Long single reversals, fallback cases and pole output

For a single weak minus and a prefix of length at least twice the suffix length plus two, the exact loss condition is a = 5m+4 and m = 3^k-1 for k at least two. Independent integer certificates verify each of the 24 remaining fallback examples with no period loss. A separate family gives an exponential lower bound for listing pole orders.

The mathematical results refer to Sections 6 through 8. The sample list is explicit and does not assert exhaustive coverage of the long search. The bit complexity of the full reduction remains outside the targets. The proof modules are LongReversal, PoleOutput and SieveFallback. See `comparator-Q.json`, `ChallengeQ.lean` and `SolutionQ.lean`. Use `lake build ChallengeQ SolutionQ` to check these modules.

## One primality query for the binary prefix

The preprint bounds the number of primality tests by two. This proof of the corollary uses only one. For a short prefix it tabulates the full weak path numerator and uses integer moments. For a long prefix it applies the classification first. The exceptional case leaves just one possible missing order. The proof includes bounds on the query and the alternative output. A test for primality is supplied as a Boolean function with its specification.

The input consists of the binary prefix length and a list of suffix signs with its first minus understood. ChallengeR defines the allowed operations and the cost certificate. Its cost parameter bounds work in a serial model with binary integer arithmetic, indexed arrays, bounded reductions and tables that read only the preceding layer. Constants, input registers, signs, iteration counts and lookup widths are explicit. The model charges a sixth-power allowance for elementary arithmetic, including schoolbook multiplication, division, Euclidean gcd in lcm, and trial division for the Möbius function on arguments bounded in value. Powers require a bound on the exponent itself. It does not include a primality algorithm or a simulation of a particular processor.

The comparison target is `PathPeriods.BitModel.verifyR_reduction`. Its statement quantifies over every correct primality test. The two functions and a polynomial budget are chosen before the test and the input. See `comparator-R.json`, `ChallengeR.lean` and `SolutionR.lean`. Run `lake build ChallengeR SolutionR` to check these modules.

## Exact domain of the long search

The input is a pair of the prefix length and a list of signs following the first minus. A set of change positions encodes the list without duplicates. The number of runs includes the initial minus. The proof counts precisely the nonexceptional inputs with suffix length from 3 to 16, or from 17 to 36 with at most three runs. Both endpoints of the prefix interval are included.

There are 14,184,328 pairs. All 7,922 single-minus cases have been classified. Eleven of the 24 equal-period fallback examples already belong to this family, leaving 13 additional pairs. Both reported losses occur in the verified subset. The partition theorem identifies the exact remaining proposition, equality of the periods and denominators on 14,176,393 pairs. This proposition is still open in Lean. The number of cases in the verified subset is 7,935.

See `comparator-S.json`, `ChallengeS.lean` and `SolutionS.lean`. Run `lake build ChallengeS SolutionS` to check these modules.

## Long search for short suffixes and a block at length 16

The length counts the initial minus. This installment proves the full classification for suffix lengths 3 to 5 and one block of 2,048 inputs at suffix length 16, prefix length 221. The fixed last four signs are minus, plus, minus, plus. The Boolean lists in the two statements omit the initial minus. In these ranges the loss list is empty.

The proof tests the polynomial numerator at integers. Several evaluations are stored in disjoint fields of one natural number. A bound on carries and a proof that the tests cover the maximal prime powers justify the calculation. Lean checks each test by kernel reduction. The claims here do not cover the entire long search.

See `comparator-T.json`, `ChallengeT.lean` and `SolutionT.lean`. Run `lake build ChallengeT SolutionT` to check these modules.

## Long-search classification at lengths 6 through 12 and the upper corner

Two comparisons use the period and denominator from the preprint. The first treats all prefix lengths in the search at suffix lengths 6 through 12. The second treats every eligible suffix at the largest allowed prefix length, 504, and suffix length 36. The latter input set contains the all-minus suffix. To bound memory, the calculation partitions the remaining suffixes according to the position of their first plus. The two targets give partial coverage of the finite search.

See `comparator-U.json`, `ChallengeU.lean` and `SolutionU.lean`. Run `lake build ChallengeU SolutionU` to check these modules.

## Classification at suffix lengths 13 and 14

This comparison covers all eligible suffixes at lengths 13 and 14 and all allowed prefixes. The calculation for length 14 uses a smaller set of imports. LightProof proves equality with the original computations on arbitrary input trees. The comparison target uses the original period and denominator. It classifies these two lengths only.

See `comparator-V.json`, `ChallengeV.lean` and `SolutionV.lean`. Run `lake build ChallengeV SolutionV` to check these modules.

## Classification at suffix lengths 17 through 20

The number of runs counts the initial minus. The proof uses the same order tests and disjoint initial positions as for the upper boundary of the search. Every allowed prefix in the four consecutive lengths is covered.

See `comparator-W.json`, `ChallengeW.lean` and `SolutionW.lean`. Run `lake build ChallengeW SolutionW` to check these modules.

## Long search at suffix length 15

This comparison classifies all eligible inputs at suffix length 15 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-X.json`, `ChallengeX.lean` and `SolutionX.lean`. Run `lake build ChallengeX SolutionX` to check these modules.

## Long search at suffix lengths 21 through 24

This comparison classifies all eligible inputs at suffix lengths 21 through 24 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-Y.json`, `ChallengeY.lean` and `SolutionY.lean`. Run `lake build ChallengeY SolutionY` to check these modules.

## Long search at suffix length 16, prefixes 34 through 114

This comparison classifies all eligible inputs at suffix length 16, prefixes 34 through 114 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-Z.json`, `ChallengeZ.lean` and `SolutionZ.lean`. Run `lake build ChallengeZ SolutionZ` to check these modules.

## Long search at suffix length 16, prefixes 115 through 177

This comparison classifies all eligible inputs at suffix length 16, prefixes 115 through 177 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-AA.json`, `ChallengeAA.lean` and `SolutionAA.lean`. Run `lake build ChallengeAA SolutionAA` to check these modules.

## Long search at suffix length 16, prefixes 178 through 224

This comparison classifies all eligible inputs at suffix length 16, prefixes 178 through 224 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-AB.json`, `ChallengeAB.lean` and `SolutionAB.lean`. Run `lake build ChallengeAB SolutionAB` to check these modules.

## Long search at suffix lengths 25 through 27

This comparison classifies all eligible inputs at suffix lengths 25 through 27 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-AC.json`, `ChallengeAC.lean` and `SolutionAC.lean`. Run `lake build ChallengeAC SolutionAC` to check these modules.

## Long search at suffix lengths 28 through 29

This comparison classifies all eligible inputs at suffix lengths 28 through 29 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-AD.json`, `ChallengeAD.lean` and `SolutionAD.lean`. Run `lake build ChallengeAD SolutionAD` to check these modules.

## Long search at suffix length 30

This comparison classifies all eligible inputs at suffix length 30 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-AE.json`, `ChallengeAE.lean` and `SolutionAE.lean`. Run `lake build ChallengeAE SolutionAE` to check these modules.

## Long search at suffix length 31

This comparison classifies all eligible inputs at suffix length 31 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-AF.json`, `ChallengeAF.lean` and `SolutionAF.lean`. Run `lake build ChallengeAF SolutionAF` to check these modules.

## Long search at suffix length 32

This comparison classifies all eligible inputs at suffix length 32 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-AG.json`, `ChallengeAG.lean` and `SolutionAG.lean`. Run `lake build ChallengeAG SolutionAG` to check these modules.

## Long search at suffix length 33

This comparison classifies all eligible inputs at suffix length 33 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-AH.json`, `ChallengeAH.lean` and `SolutionAH.lean`. Run `lake build ChallengeAH SolutionAH` to check these modules.

## Long search at suffix length 34

This comparison classifies all eligible inputs at suffix length 34 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-AI.json`, `ChallengeAI.lean` and `SolutionAI.lean`. Run `lake build ChallengeAI SolutionAI` to check these modules.

## Long search at suffix length 35

This comparison classifies all eligible inputs at suffix length 35 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-AJ.json`, `ChallengeAJ.lean` and `SolutionAJ.lean`. Run `lake build ChallengeAJ SolutionAJ` to check these modules.

## Long search at suffix length 36

This comparison classifies all eligible inputs at suffix length 36 in the preprint search. The first minus is part of the suffix. The proof checks the minimum period against the denominator using exact integer certificates. Input endpoints are inclusive. Each comparison covers the stated range only.

See `comparator-AK.json`, `ChallengeAK.lean` and `SolutionAK.lean`. Run `lake build ChallengeAK SolutionAK` to check these modules.

## Exhaustion of the long-prefix search

The classification on the whole eligible domain is equivalent to the conjunction of the eighteen range statements. It is also equivalent to an equality of sets giving precisely the two losses. Both satisfy the linear identity in the preprint. Each range is an unconditional theorem with its own independent comparison. The two equivalences and the arithmetic identity are the three targets of AL. The file `VerifiedSearch.lean` applies the equivalences to all eighteen solutions to obtain the closed results `all_pairs`, `exactly_two` and `on_line` in the namespace `PathPeriods.SearchBatch`. Build them with `lake build VerifiedSearch` under Lean 4.37.1. The build replays the integer reductions and can take several hours. See comparison S for the equivalence of membership and eligibility and the domain cardinality of 14,184,328.

See `comparator-AL.json`, `ChallengeAL.lean` and `SolutionAL.lean`. Run `lake build ChallengeAL SolutionAL` to check these modules.
