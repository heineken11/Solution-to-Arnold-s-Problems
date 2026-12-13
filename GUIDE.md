# Guide to the formal statements

[Project overview](README.md) · [Verification report](notes/Arnold-verification.pdf) · [Lean statement listing](Statements.txt) · [Proof module index](INDEX.md)

The scope is the mathematical content of these two notes. Some proofs in Lean follow a different route, explained below. The original book includes other problems, historical attributions and literature questions outside this project. In particular, the polynomial versions in 2001–3(b) and 2002–4 and the convex-body question 1990–27 are separate. A reader must still judge the translation from the informal questions into definitions. Verification does not determine priority or whether a result was open.

## What the checks do

1. [verify.py](verify.py) compares [modules.txt](modules.txt) with the source tree and checks the aggregate import list. It builds each module from source in dependency order, places the new object files first on the import path and treats Lean warnings as errors.
2. [ArnoldAll.lean](src/ArnoldAll.lean) imports the 183 proof modules together. It rejects project axioms and checks the transitive axiom dependencies of every theorem declaration, including generated helpers. The permitted set consists of `propext`, `Classical.choice` and `Quot.sound`. In particular, `sorryAx` would fail this check. Selected statements also have individual axiom reports.
3. [Statements.lean](Statements.lean) queries the theorem types and key definitions in this combined environment. The driver requires the output to agree with the bundled text listing.
4. [ReplayProofs.lean](ReplayProofs.lean) reads the new module data, imports just the external dependencies into a fresh environment and runs Lean’s kernel replay. It checks that every theorem is present and repeats the axiom audit. This uses the same Lean kernel a second time. It relies on the imported dependencies. Shared declaration names are deduplicated after type comparison. One generated simplification lemma is already in the external imports. Lean’s compiler-generated `_unsafe_rec` executors are excluded from replay. The audit checks all theorem names.

The full record for the bundled sources is [verification.log](verification.log). The final success line reads `PASS   compilation, aggregate import, kernel replay and axiom checks`. The declaration count includes internal proof helpers. Each distinct theorem name counts once.

## Algebraic volumes of tube cuts · 1987–14

The reference is [Arnold-1987-14.pdf](notes/Arnold-1987-14.pdf). Names in this section are in the `Arnold1987` namespace.

| Note | Result | Lean entry points |
|---|---|---|
| p. 1 | One five-dimensional witness with radius 1/2 | [TubeAnswer](src/TubeAnswer.lean) · `arnold_1987_14` |
| p. 1 | Compact body, regular quartic boundary, connectedness, sphere product and exclusion of quadrics | [TubeGeometry](src/TubeGeometry.lean) · `tube_geometry` |
| p. 1 | Analytic defining polynomial and explicit failure of convexity | [TubeAnswer](src/TubeAnswer.lean) · `tubeQuartic_analytic`, `tube_nonconvex`, `all_nonconvex` |
| p. 1 | Actual Lebesgue volume, reduction to two caps and a polynomial for both sides | [TubeBase](src/TubeBase.lean), [TubeVolume](src/TubeVolume.lean), [Arnold1987](src/Arnold1987.lean), [TubeSides](src/TubeSides.lean) |
| p. 1 | Exceptional direction, total volume and central halves | [TubeVolumeChecks](src/TubeVolumeChecks.lean) · `Orthogonal.orthogonal_closed`, `total_volume`, `central_halves` |
| p. 2 | General dimensions and irreducibility over the complex numbers | [GeneralTubeGeometry](src/GeneralTubeGeometry.lean), [TubeBoundaryBridge](src/TubeBoundaryBridge.lean) · `Boundary.irreducible_boundary` |
| p. 2 | Real cut formulas and a single joint polynomial for both sides | [TubeBranch](src/TubeBranch.lean), [TubeFamily](src/TubeFamily.lean) · `AllDims.algebraic_family` |
| p. 2 | Nonempty small-cap chamber, local holomorphic extensions and degree at most four after continuation | [TubeSmallFinal](src/TubeSmallFinal.lean) · `AllDims.small_cap_continuations` |
| pp. 3–4 | Sharp degree lower and upper bounds | [TubeMinimum](src/TubeMinimum.lean) · `AllDims.sharp_family` |
| p. 5 | Odd-dimensional balls, polynomial weights and closure under one more lift | [IterBall](src/IterBall.lean), [IterLift](src/IterLift.lean) · `Iter.good_ball`, `Iter.good_lift` |
| p. 5 | Twice-lifted body with algebraic cut volumes and three sphere factors on the boundary | [IterLift](src/IterLift.lean) · `Iter.double_algebraic`, [IterDoubleShape](src/IterDoubleShape.lean) · `Iter.double_geometry` |

**Parameters.** The first block dimension is `2*h+3` and the second is `2*d`, with positive `d` and radius strictly between 0 and 1. The Cartesian products use explicit Euclidean lengths in the defining inequalities. The cuts in [GeneralTubeAll](src/GeneralTubeAll.lean) use the real value of Lebesgue volume. The nonzero polynomial is joint in the original normal coordinates, offset and volume. A specialization at an exceptional hyperplane may be the zero polynomial.

**Degree.** In `AllDims.degrees h d e allCuts both`, the first Boolean switches between planes meeting the topological interior and all planes with nonzero normal. The second requires either the lower volume alone or both volumes. The minimum degree in the volume variable is respectively 12 and 14 for either choice of the second Boolean. The separate small-cap bound is an upper bound of four. [CapContinuation](src/TubeSmallContinuation.lean) starts on a real open patch and uses a finite chain of open connected complex charts with agreement of germs at each transition.

**Proof choices.** [TubeIrreducible](src/TubeIrreducible.lean) rules out algebraic factorizations directly. For sharpness, [TubeContinuation](src/TubeContinuation.lean) propagates the branch identities and [TubeSeparate](src/TubeSeparate.lean) distinguishes their scaled numerators at three parameter pairs. This avoids the derivative limits in the note. For iterated tubes, [IterAlgebraic](src/IterAlgebraic.lean) proves algebraicity by induction over arithmetic operations, comparisons and square roots. This supplies the implication for which the note cites Tarski–Seidenberg.

**Boundary regularity.** The formal geometry results give regular defining equations, with smoothness on the required domains, and explicit homeomorphisms to products of spheres for the boundaries. They do not assert that the homeomorphisms are diffeomorphisms.

## Reversibility · 1996–21

See [Arnold-problems.pdf](notes/Arnold-problems.pdf), pp. 1–2. Names are in `Arnold1996`.

| Note | Result | Lean entry points |
|---|---|---|
| p. 1, Theorem 1 | A complete analytic field on Euclidean three-space, time-one reversibility, arbitrarily small positive reversible times and no reversing homeomorphism of the flow | [FlowEuclidean](src/FlowEuclidean.lean) · `Euclidean.arnold_1996_21_euclidean` |
| p. 1 | Periodic-orbit argument and an independent differential obstruction for C¹ involutions | [FlowPeriods](src/FlowPeriods.lean), [FlowLeastPeriod](src/FlowLeastPeriod.lean), [Flow](src/Flow.lean), [FlowDifferential](src/FlowDifferential.lean) |
| p. 2, Theorem 2 | For every real time, topological reversibility is equivalent to analytic involutive reversibility and to rationality with odd reduced denominator | [Times](src/Times.lean) · `reversible_classification`, [FlowEuclidean](src/FlowEuclidean.lean) · `Euclidean.sampled_reversible` |
| pp. 1–2 | A dense proper subgroup of reversible times and the obstruction to one common reverser | [FlowDensity](src/FlowDensity.lean) · `oddGroup_dense`, `oddGroup_proper`, `no_fixed_small_reverser` |

The main calculation uses ℝ × ℂ as real coordinates. A continuous linear equivalence transfers the field, its solution and the reversibility results to `EuclideanSpace ℝ (Fin 3)`. The reverser of a sampled map is allowed to depend on the sampling time.

## Smooth hyperbolic homogeneous functions · 2001–3(a) and 2002–3

See [Arnold-problems.pdf](notes/Arnold-problems.pdf), pp. 3–5. Names are in `ArnoldHyper`.

| Note | Result | Lean entry points |
|---|---|---|
| p. 3, Theorem 3 | For each real degree, all component labels, existence, zero counts, the cross index, sign exceptions and homotopy types | [HyperbolicAll](src/HyperbolicAll.lean) · `full_classification` |
| p. 3 | Smooth angular space and actual Cartesian second derivative | [HyperbolicSpace](src/HyperbolicSpace.lean), [Hessian](src/Hessian.lean), [LowIndex](src/LowIndex.lean) · `plane_conditions` |
| p. 3 | Both continuous null-line lifts and their rotation in full turns | [HyperbolicLines](src/HyperbolicLines.lean) · `both_null_lines` |
| pp. 3–4 | Index criterion for degree above one and a jointly smooth connecting family | [HyperbolicPlane](src/HyperbolicPlane.lean) · `arnold_2002_3`, `smooth_join_cartesian` |
| p. 4 | Exponential profiles and strong deformation retractions onto circles | [HyperbolicExponential](src/HyperbolicExponential.lean) · `exponential_realization`, [HyperMeanRetract](src/HyperMeanRetract.lean) · `retracts_exponential` |
| p. 5 | Criterion with the sign distinction, constant-sign contractions, and the negative-degree retraction with zeros | [LowIndex](src/LowIndex.lean) · `arnold_2001_3a`, [LowDegreeContract](src/LowDegreeContract.lean), [LowRetract](src/LowRetract.lean) |

The smooth topology uses uniform convergence on compact sets of each angular derivative. The formal signed label `k` corresponds to `2 * |k|` zeros in a half-open period and cross index `1 − k/2`. For fixed degree and index 1, the positive and negative functions occupy different components whenever that label is allowed. The formalization also supplies a second realization via [HyperbolicExistence](src/HyperbolicExistence.lean).

## Multiplicity growth · 1992–5

See [Arnold-problems.pdf](notes/Arnold-problems.pdf), pp. 6–8. Names are in `ArnoldGerms` except for the bracket theorem.

| Note | Result | Lean entry points |
|---|---|---|
| pp. 6–8, Theorem 4 | Formal and holomorphic versions, finite order for every nonempty word and a divergent growth ratio along increasing lengths | [Germs](src/Germs.lean) · `formal_1992_5`, [GermsAnalytic](src/GermsAnalytic.lean) · `analytic_1992_5` |
| p. 6 | Composition, cyclic shifts, coefficient changes and cancellation | [GermsWords](src/GermsWords.lean), [GermsWeights](src/GermsWeights.lean), [GermsOrdinary](src/GermsOrdinary.lean) |
| p. 7 | Disk-algebra inverse on affine subspaces with fixed jets, plus cancellation for small perturbations | [DiskInverse](src/DiskInverse.lean) · `Disk.inverse_near`, [DiskCancel](src/DiskCancel.lean) · `Disk.solve_cancelled` |
| pp. 7–8 | Analytic stages, fixed jets, geometric bounds, word identities and convergence | [GermsApprox](src/GermsApprox.lean) · `Approx.Stages.disk_construction`, [GermsFinal](src/GermsFinal.lean) · `Approx.Stages.disk_limit_growth` |
| p. 8 | Exact coefficients 1, 3/4 and 945/1024 in the length 2, 6 and 54 examples | [GermsJets](src/GermsJets.lean) · `Jets.example_mod_X9` |
| p. 8 | Transverse equations, formal and analytic local quotient dimensions and all positive complex dimensions | [GermsHigher](src/GermsHigher.lean) · `Higher.higher_1992_5`, [GermsLocal](src/GermsLocal.lean) · `Higher.analytic_multiplicity`, `Higher.analytic_higher_1992_5` |
| p. 8 | Selected nonzero bracket words in three analytic vector fields | [Brackets](src/Brackets.lean) · `ArnoldBracket.analytic_brackets` |

**Conventions.** A word is a finite list of two letters, with no inverse letters. Lean lists the outermost map first. The note writes the letters in order of application, so the lists read in reverse. The advantage over a prescribed nonnegative sequence occurs along a strictly increasing subsequence, which gives the infinite limsup. In higher dimensions the Lean parameter `n` counts transverse coordinates, giving complex dimension `n+1`. Bracket length counts input fields.

**Proof choices.** The main construction uses bounds on sums of absolute Taylor coefficients in [GermsNorm](src/GermsNorm.lean), [GermsInverse](src/GermsInverse.lean) and [GermsControl](src/GermsControl.lean). It proves convergence and identifies the formal order with the analytic order. The disk-algebra inversion lemma is verified separately using estimates for the error from the identity. The disk approximants use one fixed coordinate dilation by 1/32. The convergence estimate holds in the closed-disk norm and the word identities hold as equalities of holomorphic germs near zero.
