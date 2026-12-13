# Proof module index

The [guide](GUIDE.md) links the mathematical claims to their main theorems. This index covers all 183 proof modules. Each group is in dependency order. Click a file name to read the source. The last column gives up to three declarations with separate axiom queries in that file. A dash means there is no individual query. The [aggregate audit](src/ArnoldAll.lean) checks every theorem across the whole project.

## 1987–14 · Cuts, geometry and degree

| Module | Imports within this project | Selected individual checks |
|---|---|---|
| [Arnold1987](src/Arnold1987.lean) | — | `clipped_length`, `cap_exact`, `normalized_relation` |
| [Radial](src/Radial.lean) | — | `disk_area`, `disk_affine`, `radial` |
| [Rotate](src/Rotate.lean) | — | `measurePreserving_reflect12`, `reflect12`, `rotate2` |
| [TubeIrreducible](src/TubeIrreducible.lean) | — | `quartic_irreducible` |
| [TubeRealIdentity](src/TubeRealIdentity.lean) | — | `complex_zero_of_real_patch` |
| [TubeBase](src/TubeBase.lean) | [Arnold1987](src/Arnold1987.lean) | — |
| [TubeDegree](src/TubeDegree.lean) | [Arnold1987](src/Arnold1987.lean) | `degree12`, `degree14`, `lower12` |
| [TubeCap](src/TubeCap.lean) | [TubeBase](src/TubeBase.lean), [Rotate](src/Rotate.lean), [Radial](src/Radial.lean) | `weight_cap` |
| [TubeGeometry](src/TubeGeometry.lean) | [TubeBase](src/TubeBase.lean) | `tube_geometry`, `tube_not_quadric`, `tubeBoundaryHomeo` |
| [TubeSlice](src/TubeSlice.lean) | [TubeBase](src/TubeBase.lean), [Radial](src/Radial.lean) | `fiber_to_weight` |
| [GeneralTubeBase](src/GeneralTubeBase.lean) | [TubeSlice](src/TubeSlice.lean), [Rotate](src/Rotate.lean) | — |
| [TubeVolume](src/TubeVolume.lean) | [TubeSlice](src/TubeSlice.lean), [TubeCap](src/TubeCap.lean) | `volume_reduction`, `tube_algebraic` |
| [GeneralTubePoly](src/GeneralTubePoly.lean) | [GeneralTubeBase](src/GeneralTubeBase.lean) | `cert_zero` |
| [GeneralTubeRadial](src/GeneralTubeRadial.lean) | [GeneralTubeBase](src/GeneralTubeBase.lean) | `radialAll` |
| [GeneralTubeReflect](src/GeneralTubeReflect.lean) | [GeneralTubeBase](src/GeneralTubeBase.lean) | `integral_reflectD` |
| [GeneralTubeSlice](src/GeneralTubeSlice.lean) | [GeneralTubeBase](src/GeneralTubeBase.lean) | — |
| [TransverseMoments](src/TransverseMoments.lean) | [GeneralTubeBase](src/GeneralTubeBase.lean) | `tmoment_even`, `tmoment_odd` |
| [TubeDiskSquare](src/TubeDiskSquare.lean) | [TubeVolume](src/TubeVolume.lean) | `disk_square`, `disk_weight` |
| [TubeSides](src/TubeSides.lean) | [TubeVolume](src/TubeVolume.lean) | `both_sides` |
| [GeneralTubeAll](src/GeneralTubeAll.lean) | [GeneralTubeSlice](src/GeneralTubeSlice.lean) | — |
| [GeneralTubeCap](src/GeneralTubeCap.lean) | [GeneralTubeReflect](src/GeneralTubeReflect.lean) | `weight_capD` |
| [GeneralTubeMoments](src/GeneralTubeMoments.lean) | [GeneralTubeSlice](src/GeneralTubeSlice.lean), [GeneralTubePoly](src/GeneralTubePoly.lean), [TransverseMoments](src/TransverseMoments.lean) | `polySlice_poly` |
| [GeneralTubeRaw](src/GeneralTubeRaw.lean) | [GeneralTubePoly](src/GeneralTubePoly.lean) | `joint` |
| [TubeOrthogonal](src/TubeOrthogonal.lean) | [TubeDiskSquare](src/TubeDiskSquare.lean) | `volume_orthogonal` |
| [GeneralTubeLatitude](src/GeneralTubeLatitude.lean) | [GeneralTubeAll](src/GeneralTubeAll.lean), [GeneralTubeRadial](src/GeneralTubeRadial.lean) | — |
| [GeneralTubeVolume](src/GeneralTubeVolume.lean) | [GeneralTubeCap](src/GeneralTubeCap.lean) | `volume_reductionD`, `upper_reductionD` |
| [TubeUniversal](src/TubeUniversal.lean) | [GeneralTubeAll](src/GeneralTubeAll.lean), [GeneralTubePoly](src/GeneralTubePoly.lean) | `universal` |
| [TubeVolumeChecks](src/TubeVolumeChecks.lean) | [TubeOrthogonal](src/TubeOrthogonal.lean), [TubeSides](src/TubeSides.lean), [TubeDegree](src/TubeDegree.lean) | `orthogonal_closed`, `total_volume`, `central_halves` |
| [GeneralTubeNonzero](src/GeneralTubeNonzero.lean) | [GeneralTubeLatitude](src/GeneralTubeLatitude.lean) | `cap_zero_ne`, `cap_e_ne` |
| [GeneralTubeResult](src/GeneralTubeResult.lean) | [GeneralTubeRaw](src/GeneralTubeRaw.lean), [GeneralTubeVolume](src/GeneralTubeVolume.lean) | `tube_all_odd` |
| [GeneralTubeWeights](src/GeneralTubeWeights.lean) | [GeneralTubeLatitude](src/GeneralTubeLatitude.lean), [GeneralTubeReflect](src/GeneralTubeReflect.lean) | `latitudeAll`, `wtAll_tilt` |
| [TubeContinuation](src/TubeContinuation.lean) | [TubeUniversal](src/TubeUniversal.lean) | `lower` |
| [TubeSeparate](src/TubeSeparate.lean) | [TubeUniversal](src/TubeUniversal.lean) | `rows_separate` |
| [TubeSmallDefs](src/TubeSmallDefs.lean) | [TubeUniversal](src/TubeUniversal.lean) | — |
| [TubeUniversalDegree](src/TubeUniversalDegree.lean) | [TubeUniversal](src/TubeUniversal.lean) | `quartic`, `quad` |
| [GeneralTubeLayer](src/GeneralTubeLayer.lean) | [GeneralTubeWeights](src/GeneralTubeWeights.lean) | `fiber_to_weightAll` |
| [GeneralTubeAllVolume](src/GeneralTubeAllVolume.lean) | [GeneralTubeLayer](src/GeneralTubeLayer.lean) | `volume_reductionAll`, `upper_reductionAll` |
| [GeneralTubeGeometry](src/GeneralTubeGeometry.lean) | [GeneralTubeAllVolume](src/GeneralTubeAllVolume.lean) | `tube_geometry`, `tube_not_quadric`, `tubeBoundaryHomeo` |
| [GeneralTubeStrict](src/GeneralTubeStrict.lean) | [GeneralTubeAllVolume](src/GeneralTubeAllVolume.lean) | `cut_triple`, `cut_complement` |
| [TubeFamily](src/TubeFamily.lean) | [TubeUniversal](src/TubeUniversal.lean), [GeneralTubeAllVolume](src/GeneralTubeAllVolume.lean), [GeneralTubeMoments](src/GeneralTubeMoments.lean) | `algebraic_family` |
| [TubeAnswer](src/TubeAnswer.lean) | [GeneralTubeGeometry](src/GeneralTubeGeometry.lean), [TubeGeometry](src/TubeGeometry.lean), [TubeSides](src/TubeSides.lean), [TubeDegree](src/TubeDegree.lean) | `arnold_1987_14`, `actual_degree14`, `actual_degree12` |
| [TubeBoundaryBridge](src/TubeBoundaryBridge.lean) | [TubeIrreducible](src/TubeIrreducible.lean), [TubeGeometry](src/TubeGeometry.lean), [GeneralTubeGeometry](src/GeneralTubeGeometry.lean) | `irreducible_boundary5`, `irreducible_boundary` |
| [TubeBranch](src/TubeBranch.lean) | [TubeFamily](src/TubeFamily.lean) | — |
| [TubeSupport](src/TubeSupport.lean) | [GeneralTubeGeometry](src/GeneralTubeGeometry.lean) | `support_iff` |
| [TubeIdentities](src/TubeIdentities.lean) | [TubeBranch](src/TubeBranch.lean) | — |
| [TubePatchDomains](src/TubePatchDomains.lean) | [TubeBranch](src/TubeBranch.lean), [TubeSeparate](src/TubeSeparate.lean) | `signed_chambers` |
| [TubeSharp](src/TubeSharp.lean) | [TubeAnswer](src/TubeAnswer.lean) | `crossing_iff`, `actual_lower12`, `actual_lower14` |
| [TubePatches](src/TubePatches.lean) | [TubePatchDomains](src/TubePatchDomains.lean), [TubeContinuation](src/TubeContinuation.lean) | `patches` |
| [TubeRelations](src/TubeRelations.lean) | [TubeIdentities](src/TubeIdentities.lean), [TubeSeparate](src/TubeSeparate.lean), [GeneralTubeNonzero](src/GeneralTubeNonzero.lean), [GeneralTubeStrict](src/GeneralTubeStrict.lean) | `Caps.distinct` |
| [TubeSmall](src/TubeSmall.lean) | [TubeSmallDefs](src/TubeSmallDefs.lean), [TubeIdentities](src/TubeIdentities.lean), [TubeUniversalDegree](src/TubeUniversalDegree.lean) | `small_real` |
| [TubeUpper](src/TubeUpper.lean) | [TubeIdentities](src/TubeIdentities.lean), [TubeUniversalDegree](src/TubeUniversalDegree.lean) | `upper_inside`, `upper_all` |
| [TubeSmallContinuation](src/TubeSmallContinuation.lean) | [TubeSmall](src/TubeSmall.lean), [TubeRealIdentity](src/TubeRealIdentity.lean) | `small_cap_quartic` |
| [TubeSmallGerm](src/TubeSmallGerm.lean) | [TubeSmall](src/TubeSmall.lean), [TubeRealIdentity](src/TubeRealIdentity.lean) | `complex_extension` |
| [TubeUpperBridge](src/TubeUpperBridge.lean) | [TubeUpper](src/TubeUpper.lean), [TubeSupport](src/TubeSupport.lean) | `upper_inside_real`, `upper_all_real` |
| [TubeMinimum](src/TubeMinimum.lean) | [TubeRelations](src/TubeRelations.lean), [TubePatches](src/TubePatches.lean), [TubeUpperBridge](src/TubeUpperBridge.lean) | `sharp_family` |
| [TubeSmallFinal](src/TubeSmallFinal.lean) | [TubeSmallGerm](src/TubeSmallGerm.lean), [TubeSmallContinuation](src/TubeSmallContinuation.lean) | `small_cap_continuations` |

## 1987–14 · Iterated lifts and weighted moments

| Module | Imports within this project | Selected individual checks |
|---|---|---|
| [IterBase](src/IterBase.lean) | [GeneralTubeAllVolume](src/GeneralTubeAllVolume.lean) | — |
| [IterAlgebraic](src/IterAlgebraic.lean) | [IterBase](src/IterBase.lean) | `Built.algebraic` |
| [IterDefs](src/IterDefs.lean) | [IterBase](src/IterBase.lean) | — |
| [IterRadial](src/IterRadial.lean) | [IterBase](src/IterBase.lean) | `radial_weighted` |
| [IterAlign](src/IterAlign.lean) | [IterDefs](src/IterDefs.lean) | `align_axes` |
| [IterBallSlice](src/IterBallSlice.lean) | [IterDefs](src/IterDefs.lean) | `built_moment` |
| [IterCompact](src/IterCompact.lean) | [IterDefs](src/IterDefs.lean) | `lift_compact`, `moment_integrable` |
| [IterDouble](src/IterDouble.lean) | [IterDefs](src/IterDefs.lean) | — |
| [IterStep](src/IterStep.lean) | [IterDefs](src/IterDefs.lean) | — |
| [IterVolume](src/IterVolume.lean) | [IterDefs](src/IterDefs.lean), [IterAlgebraic](src/IterAlgebraic.lean) | `Good.algebraic` |
| [IterWeights](src/IterWeights.lean) | [IterDefs](src/IterDefs.lean) | `Weight.axis_cases` |
| [IterBallAxis](src/IterBallAxis.lean) | [IterBallSlice](src/IterBallSlice.lean), [IterWeights](src/IterWeights.lean) | `good_ball_axis` |
| [IterCross](src/IterCross.lean) | [IterStep](src/IterStep.lean) | `built_cross` |
| [IterDoubleShape](src/IterDoubleShape.lean) | [IterDouble](src/IterDouble.lean), [GeneralTubeGeometry](src/GeneralTubeGeometry.lean) | `double_boundary`, `doubleBoundaryHomeo`, `double_compact` |
| [IterPieces](src/IterPieces.lean) | [IterWeights](src/IterWeights.lean), [IterCompact](src/IterCompact.lean), [IterStep](src/IterStep.lean) | `pieces_suffice` |
| [IterReorder](src/IterReorder.lean) | [IterStep](src/IterStep.lean), [IterRadial](src/IterRadial.lean) | — |
| [IterRotate](src/IterRotate.lean) | [IterAlign](src/IterAlign.lean) | `rotate_ball`, `rotate_lift` |
| [IterBall](src/IterBall.lean) | [IterBallAxis](src/IterBallAxis.lean), [IterRotate](src/IterRotate.lean) | `ball_compact`, `good_ball` |
| [IterPiece](src/IterPiece.lean) | [IterReorder](src/IterReorder.lean), [IterCompact](src/IterCompact.lean) | `piece_even`, `piece_odd` |
| [IterLift](src/IterLift.lean) | [IterPieces](src/IterPieces.lean), [IterPiece](src/IterPiece.lean), [IterCross](src/IterCross.lean), [IterRotate](src/IterRotate.lean), [IterBall](src/IterBall.lean), [IterVolume](src/IterVolume.lean), [IterDouble](src/IterDouble.lean) | `good_lift`, `double_algebraic` |

## 1996–21 · Flow and sampling times

| Module | Imports within this project | Selected individual checks |
|---|---|---|
| [FlowBase](src/FlowBase.lean) | — | — |
| [TimesLift](src/TimesLift.lean) | — | — |
| [TimesOdd](src/TimesOdd.lean) | — | — |
| [FlowPeriods](src/FlowPeriods.lean) | [FlowBase](src/FlowBase.lean) | — |
| [FlowSmooth](src/FlowSmooth.lean) | [FlowBase](src/FlowBase.lean) | `analytic_complete`, `reversible_one`, `reversible_small` |
| [TimesAxis](src/TimesAxis.lean) | [FlowBase](src/FlowBase.lean) | — |
| [Flow](src/Flow.lean) | [FlowSmooth](src/FlowSmooth.lean), [FlowPeriods](src/FlowPeriods.lean) | `arnold_1996_21` |
| [FlowLeastPeriod](src/FlowLeastPeriod.lean) | [FlowPeriods](src/FlowPeriods.lean), [TimesAxis](src/TimesAxis.lean) | `least_return`, `periodic_exactly_half_integer` |
| [TimesAngle](src/TimesAngle.lean) | [TimesLift](src/TimesLift.lean), [TimesAxis](src/TimesAxis.lean), [FlowSmooth](src/FlowSmooth.lean) | — |
| [FlowDensity](src/FlowDensity.lean) | [Flow](src/Flow.lean), [TimesOdd](src/TimesOdd.lean) | `oddGroup_dense`, `oddGroup_proper`, `no_fixed_small_reverser` |
| [FlowDifferential](src/FlowDifferential.lean) | [Flow](src/Flow.lean) | `no_field_reversing_involution`, `reverses_field_of_flow` |
| [Times](src/Times.lean) | [TimesAngle](src/TimesAngle.lean), [TimesOdd](src/TimesOdd.lean) | `reversible_classification` |
| [FlowEuclidean](src/FlowEuclidean.lean) | [FlowDifferential](src/FlowDifferential.lean), [Times](src/Times.lean) | `sampled_reversible`, `arnold_1996_21_euclidean` |

## 2001–3(a) and 2002–3 · Hyperbolic functions

| Module | Imports within this project | Selected individual checks |
|---|---|---|
| [Hyperbolic](src/Hyperbolic.lean) | — | `turn_ge_two`, `join_of_turn` |
| [Hessian](src/Hessian.lean) | [Hyperbolic](src/Hyperbolic.lean) | `cartesian_smooth`, `cartesian_family`, `hessian_frame` |
| [HyperbolicExistence](src/HyperbolicExistence.lean) | [Hyperbolic](src/Hyperbolic.lean) | `existence_periodic`, `existence_data` |
| [HyperbolicSpace](src/HyperbolicSpace.lean) | [Hyperbolic](src/Hyperbolic.lean) | `mem_iff_turn` |
| [HyperFamily](src/HyperFamily.lean) | [HyperbolicSpace](src/HyperbolicSpace.lean), [HyperbolicExistence](src/HyperbolicExistence.lean) | — |
| [HyperbolicIndex](src/HyperbolicIndex.lean) | [HyperbolicSpace](src/HyperbolicSpace.lean) | `index_iff`, `components_iff_index` |
| [HyperbolicMean](src/HyperbolicMean.lean) | [HyperbolicExistence](src/HyperbolicExistence.lean) | `mean_continuous`, `mean_strictAnti`, `mean_range` |
| [LowDegreeSigns](src/LowDegreeSigns.lean) | [HyperbolicSpace](src/HyperbolicSpace.lean) | `Hyper.low_sign`, `Hyper.turn_negative` |
| [HyperDeform](src/HyperDeform.lean) | [HyperFamily](src/HyperFamily.lean) | — |
| [HyperbolicClass](src/HyperbolicClass.lean) | [HyperbolicIndex](src/HyperbolicIndex.lean), [HyperbolicExistence](src/HyperbolicExistence.lean) | `Phase.unique`, `all_windings` |
| [LowDegree](src/LowDegree.lean) | [LowDegreeSigns](src/LowDegreeSigns.lean) | `components_between_zero_one`, `zero_free_component`, `low_zero_iff` |
| [HyperbolicCircle](src/HyperbolicCircle.lean) | [HyperbolicClass](src/HyperbolicClass.lean) | `circle_of_periodic` |
| [HyperbolicRoots](src/HyperbolicRoots.lean) | [HyperbolicClass](src/HyperbolicClass.lean), [LowDegreeSigns](src/LowDegreeSigns.lean) | `count_roots_positive`, `count_roots_negative` |
| [LowDegreeExamples](src/LowDegreeExamples.lean) | [LowDegree](src/LowDegree.lean) | `negative_degrees_realize` |
| [LowDegreeJets](src/LowDegreeJets.lean) | [LowDegree](src/LowDegree.lean) | — |
| [LowDivision](src/LowDivision.lean) | [LowDegree](src/LowDegree.lean) | `smooth_ratio` |
| [HyperbolicExponential](src/HyperbolicExponential.lean) | [HyperbolicMean](src/HyperbolicMean.lean), [HyperbolicRoots](src/HyperbolicRoots.lean) | `exponential_realization`, `ExpModel.phase_eq`, `existence_exponential` |
| [HyperbolicPlane](src/HyperbolicPlane.lean) | [HyperbolicRoots](src/HyperbolicRoots.lean), [Hessian](src/Hessian.lean) | `arnold_2002_3`, `smooth_join_cartesian`, `classified` |
| [HyperbolicTarget](src/HyperbolicTarget.lean) | [HyperbolicCircle](src/HyperbolicCircle.lean) | `target_circle` |
| [LowDegreeContract](src/LowDegreeContract.lean) | [LowDegreeJets](src/LowDegreeJets.lean) | `sign_component`, `sign_contractible` |
| [LowInterpolate](src/LowInterpolate.lean) | [LowDivision](src/LowDivision.lean) | `join_fixed_roots` |
| [LowProduct](src/LowProduct.lean) | [HyperbolicRoots](src/HyperbolicRoots.lean) | `sorted_product` |
| [HyperRetract](src/HyperRetract.lean) | [HyperDeform](src/HyperDeform.lean), [HyperbolicTarget](src/HyperbolicTarget.lean) | `retracts_onto_circle` |
| [LowProductJoin](src/LowProductJoin.lean) | [LowProduct](src/LowProduct.lean) | `profile_join` |
| [LowSort](src/LowSort.lean) | [LowInterpolate](src/LowInterpolate.lean), [LowDegreeExamples](src/LowDegreeExamples.lean), [HyperbolicRoots](src/HyperbolicRoots.lean) | `sorted_transfer` |
| [LowStraight](src/LowStraight.lean) | [LowProduct](src/LowProduct.lean) | `straight_shift`, `straight_grid`, `straight_cont` |
| [HyperMeanAlign](src/HyperMeanAlign.lean) | [HyperbolicExponential](src/HyperbolicExponential.lean), [HyperRetract](src/HyperRetract.lean) | `offset_eq`, `coord_formula` |
| [HyperbolicFinal](src/HyperbolicFinal.lean) | [HyperbolicPlane](src/HyperbolicPlane.lean), [HyperRetract](src/HyperRetract.lean) | `cartesian_retract` |
| [LowClass](src/LowClass.lean) | [LowSort](src/LowSort.lean), [LowProductJoin](src/LowProductJoin.lean), [LowDegreeContract](src/LowDegreeContract.lean) | `low_classification` |
| [LowLabel](src/LowLabel.lean) | [LowSort](src/LowSort.lean) | — |
| [LowTwo](src/LowTwo.lean) | [HyperRetract](src/HyperRetract.lean) | `circle_by_two_paths` |
| [HyperMeanFamily](src/HyperMeanFamily.lean) | [HyperMeanAlign](src/HyperMeanAlign.lean) | — |
| [LowFirst](src/LowFirst.lean) | [LowClass](src/LowClass.lean) | `fixedBlend_hyper`, `fixedBlend_jets` |
| [LowIndex](src/LowIndex.lean) | [HyperbolicFinal](src/HyperbolicFinal.lean), [LowClass](src/LowClass.lean) | `arnold_2001_3a`, `classified_low`, `realize_low_label` |
| [LowLocal](src/LowLocal.lean) | [LowLabel](src/LowLabel.lean) | `local_labels` |
| [LowSigned](src/LowSigned.lean) | [LowClass](src/LowClass.lean), [LowLabel](src/LowLabel.lean) | — |
| [HyperMeanRetract](src/HyperMeanRetract.lean) | [HyperMeanFamily](src/HyperMeanFamily.lean) | `MeanAlign.deform_formula`, `MeanAlign.family_deform`, `retracts_exponential` |
| [LowJetProduct](src/LowJetProduct.lean) | [LowSigned](src/LowSigned.lean), [HyperFamily](src/HyperFamily.lean) | `signed_jets` |
| [LowProfile](src/LowProfile.lean) | [LowSigned](src/LowSigned.lean) | `signed_hyper`, `signed_root` |
| [LowProfileShift](src/LowProfileShift.lean) | [LowSigned](src/LowSigned.lean) | `signed_up`, `signed_shift` |
| [LowShift](src/LowShift.lean) | [LowSigned](src/LowSigned.lean) | `RootLabel.shift` |
| [HyperMeanLifts](src/HyperMeanLifts.lean) | [HyperMeanRetract](src/HyperMeanRetract.lean) | `offset_shift`, `aligned_lift`, `target_eq_iff` |
| [LowFamilies](src/LowFamilies.lean) | [LowJetProduct](src/LowJetProduct.lean), [HyperFamily](src/HyperFamily.lean) | — |
| [LowGrid](src/LowGrid.lean) | [LowSigned](src/LowSigned.lean), [LowShift](src/LowShift.lean), [LowProfileShift](src/LowProfileShift.lean), [HyperbolicCircle](src/HyperbolicCircle.lean), [LowProfile](src/LowProfile.lean) | `regular_circle` |
| [LowRatio](src/LowRatio.lean) | [LowFamilies](src/LowFamilies.lean), [LowProfile](src/LowProfile.lean), [LowProfileShift](src/LowProfileShift.lean) | `ratio_signed_jets` |
| [LowDeform](src/LowDeform.lean) | [LowRatio](src/LowRatio.lean), [LowStraight](src/LowStraight.lean), [LowLocal](src/LowLocal.lean), [LowShift](src/LowShift.lean), [LowFirst](src/LowFirst.lean) | `continuous_deformations` |
| [LowRetract](src/LowRetract.lean) | [LowDeform](src/LowDeform.lean), [LowGrid](src/LowGrid.lean), [LowTwo](src/LowTwo.lean), [LowIndex](src/LowIndex.lean) | `negative_retract`, `component_shapes` |
| [HyperbolicAll](src/HyperbolicAll.lean) | [LowRetract](src/LowRetract.lean) | `full_classification` |
| [HyperbolicLines](src/HyperbolicLines.lean) | [HyperbolicAll](src/HyperbolicAll.lean) | `both_null_lines` |

## 1992–5 · Holomorphic germs and disk algebra

| Module | Imports within this project | Selected individual checks |
|---|---|---|
| [DiskBase](src/DiskBase.lean) | — | `alg_closed`, `norm_Z`, `analytic` |
| [DiskIteration](src/DiskIteration.lean) | — | `iteration_deriv` |
| [DiskSeries](src/DiskSeries.lean) | — | `apply_analytic` |
| [DiskSlice](src/DiskSlice.lean) | — | `uniform_slice` |
| [GermsAverage](src/GermsAverage.lean) | — | `average` |
| [GermsCore](src/GermsCore.lean) | — | `comp_change` |
| [DiskBounds](src/DiskBounds.lean) | [DiskIteration](src/DiskIteration.lean) | `iteration_estimate` |
| [DiskCoeff](src/DiskCoeff.lean) | [DiskBase](src/DiskBase.lean) | `coeff_norm`, `coeff_hasSum` |
| [DiskDifference](src/DiskDifference.lean) | [DiskIteration](src/DiskIteration.lean) | `conjugate_difference` |
| [DiskV](src/DiskV.lean) | [DiskBase](src/DiskBase.lean) | `norm_eval_le`, `V_closed`, `mem_V_iff` |
| [GermsWeights](src/GermsWeights.lean) | [GermsCore](src/GermsCore.lean) | `weight_ne`, `grow_live` |
| [DiskComp](src/DiskComp.lean) | [DiskCoeff](src/DiskCoeff.lean), [DiskSeries](src/DiskSeries.lean) | `comp_apply`, `comp_analytic`, `comp_deriv` |
| [DiskTaylor](src/DiskTaylor.lean) | [DiskDifference](src/DiskDifference.lean), [DiskV](src/DiskV.lean) | `V_iteration_small` |
| [GermsWords](src/GermsWords.lean) | [GermsWeights](src/GermsWeights.lean) | `kill`, `run_change` |
| [DiskPsi](src/DiskPsi.lean) | [DiskIteration](src/DiskIteration.lean), [DiskComp](src/DiskComp.lean) | `psi_analytic`, `psi_eval` |
| [GermsJets](src/GermsJets.lean) | [GermsWords](src/GermsWords.lean) | `calc1`, `calc2`, `example_mod_X9` |
| [GermsStep](src/GermsStep.lean) | [GermsWords](src/GermsWords.lean) | `extend` |
| [DiskEstimate](src/DiskEstimate.lean) | [DiskPsi](src/DiskPsi.lean), [DiskV](src/DiskV.lean), [DiskBounds](src/DiskBounds.lean) | `psi_deriv`, `psi_half` |
| [DiskPreserve](src/DiskPreserve.lean) | [DiskTaylor](src/DiskTaylor.lean), [DiskPsi](src/DiskPsi.lean) | `psi_preserve` |
| [Germs](src/Germs.lean) | [GermsStep](src/GermsStep.lean) | `attained`, `formal_1992_5` |
| [DiskInverse](src/DiskInverse.lean) | [DiskSlice](src/DiskSlice.lean), [DiskEstimate](src/DiskEstimate.lean), [DiskPreserve](src/DiskPreserve.lean) | `SliceInverse.comp`, `inverse_near` |
| [GermsNorm](src/GermsNorm.lean) | [Germs](src/Germs.lean) | `J_comp_lag` |
| [GermsBound](src/GermsBound.lean) | [GermsNorm](src/GermsNorm.lean) | `rotation_bound` |
| [GermsInverse](src/GermsInverse.lean) | [GermsBound](src/GermsBound.lean) | `inverse_bound` |
| [GermsControl](src/GermsControl.lean) | [GermsInverse](src/GermsInverse.lean) | `limit_bound` |
| [GermsSolve](src/GermsSolve.lean) | [GermsControl](src/GermsControl.lean) | `formal_unique`, `formal_preimage`, `exact_bound` |
| [GermsTaylor](src/GermsTaylor.lean) | [GermsControl](src/GermsControl.lean) | `tay_mul`, `tay_order` |
| [GermsComposition](src/GermsComposition.lean) | [GermsTaylor](src/GermsTaylor.lean) | `displacement` |
| [GermsAnalytic](src/GermsAnalytic.lean) | [GermsComposition](src/GermsComposition.lean) | `attained_analytic`, `analytic_1992_5` |
| [GermsFlow](src/GermsFlow.lean) | [GermsAnalytic](src/GermsAnalytic.lean) | `analytic`, `compose`, `cancellation` |
| [GermsHigher](src/GermsHigher.lean) | [GermsAnalytic](src/GermsAnalytic.lean) | `fixed_equations`, `multiplicity`, `higher_1992_5` |
| [DiskPerturb](src/DiskPerturb.lean) | [DiskCoeff](src/DiskCoeff.lean), [DiskV](src/DiskV.lean), [DiskSlice](src/DiskSlice.lean), [GermsFlow](src/GermsFlow.lean) | `perturbation_mem`, `perturbation_tendsto`, `solve_perturbation` |
| [GermsHadamardCore](src/GermsHadamardCore.lean) | [GermsHigher](src/GermsHigher.lean) | `hadamard_sum` |
| [GermsOrdinary](src/GermsOrdinary.lean) | [GermsFlow](src/GermsFlow.lean), [GermsSolve](src/GermsSolve.lean) | `next_psi`, `flow_jet` |
| [DiskCancel](src/DiskCancel.lean) | [DiskPerturb](src/DiskPerturb.lean), [DiskPsi](src/DiskPsi.lean) | `perturbation_cancels`, `solve_cancelled` |
| [GermsExact](src/GermsExact.lean) | [GermsOrdinary](src/GermsOrdinary.lean) | `exact_identity`, `exact_time` |
| [GermsHadamard](src/GermsHadamard.lean) | [GermsAverage](src/GermsAverage.lean), [GermsHadamardCore](src/GermsHadamardCore.lean) | `hadamard` |
| [DiskLeading](src/DiskLeading.lean) | [DiskCancel](src/DiskCancel.lean) | `V_same`, `perturbation_coeff` |
| [GermsDisk](src/GermsDisk.lean) | [GermsExact](src/GermsExact.lean), [DiskV](src/DiskV.lean) | `lift_apply`, `lift_V`, `lift_norm` |
| [GermsLocal](src/GermsLocal.lean) | [GermsHadamard](src/GermsHadamard.lean), [GermsHigher](src/GermsHigher.lean) | `analyticQuotEquiv`, `analytic_multiplicity`, `analytic_higher_1992_5` |
| [GermsApprox](src/GermsApprox.lean) | [GermsDisk](src/GermsDisk.lean) | `disk_construction` |
| [GermsFinal](src/GermsFinal.lean) | [GermsApprox](src/GermsApprox.lean) | `selected`, `disk_limit_growth` |

## 1992–5 · Bracket words

| Module | Imports within this project | Selected individual checks |
|---|---|---|
| [BracketBase](src/BracketBase.lean) | — | — |
| [BracketSeries](src/BracketSeries.lean) | [BracketBase](src/BracketBase.lean) | `sparse_tails` |
| [Brackets](src/Brackets.lean) | [BracketSeries](src/BracketSeries.lean) | `analytic_brackets` |
