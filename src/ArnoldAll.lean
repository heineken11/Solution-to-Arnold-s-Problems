import Arnold1987
import BracketBase
import BracketSeries
import Brackets
import DiskBase
import DiskBounds
import DiskCancel
import DiskCoeff
import DiskComp
import DiskDifference
import DiskEstimate
import DiskInverse
import DiskIteration
import DiskLeading
import DiskPerturb
import DiskPreserve
import DiskPsi
import DiskSeries
import DiskSlice
import DiskTaylor
import DiskV
import Flow
import FlowBase
import FlowDensity
import FlowDifferential
import FlowEuclidean
import FlowLeastPeriod
import FlowPeriods
import FlowSmooth
import GeneralTubeAll
import GeneralTubeAllVolume
import GeneralTubeBase
import GeneralTubeCap
import GeneralTubeGeometry
import GeneralTubeLatitude
import GeneralTubeLayer
import GeneralTubeMoments
import GeneralTubeNonzero
import GeneralTubePoly
import GeneralTubeRadial
import GeneralTubeRaw
import GeneralTubeReflect
import GeneralTubeResult
import GeneralTubeSlice
import GeneralTubeStrict
import GeneralTubeVolume
import GeneralTubeWeights
import Germs
import GermsAnalytic
import GermsApprox
import GermsAverage
import GermsBound
import GermsComposition
import GermsControl
import GermsCore
import GermsDisk
import GermsExact
import GermsFinal
import GermsFlow
import GermsHadamard
import GermsHadamardCore
import GermsHigher
import GermsInverse
import GermsJets
import GermsLocal
import GermsNorm
import GermsOrdinary
import GermsSolve
import GermsStep
import GermsTaylor
import GermsWeights
import GermsWords
import Hessian
import HyperDeform
import HyperFamily
import HyperMeanAlign
import HyperMeanFamily
import HyperMeanLifts
import HyperMeanRetract
import HyperRetract
import Hyperbolic
import HyperbolicAll
import HyperbolicCircle
import HyperbolicClass
import HyperbolicExistence
import HyperbolicExponential
import HyperbolicFinal
import HyperbolicIndex
import HyperbolicLines
import HyperbolicMean
import HyperbolicPlane
import HyperbolicRoots
import HyperbolicSpace
import HyperbolicTarget
import IterAlgebraic
import IterAlign
import IterBall
import IterBallAxis
import IterBallSlice
import IterBase
import IterCompact
import IterCross
import IterDefs
import IterDouble
import IterDoubleShape
import IterLift
import IterPiece
import IterPieces
import IterRadial
import IterReorder
import IterRotate
import IterStep
import IterVolume
import IterWeights
import LowClass
import LowDeform
import LowDegree
import LowDegreeContract
import LowDegreeExamples
import LowDegreeJets
import LowDegreeSigns
import LowDivision
import LowFamilies
import LowFirst
import LowGrid
import LowIndex
import LowInterpolate
import LowJetProduct
import LowLabel
import LowLocal
import LowProduct
import LowProductJoin
import LowProfile
import LowProfileShift
import LowRatio
import LowRetract
import LowShift
import LowSigned
import LowSort
import LowStraight
import LowTwo
import Radial
import Rotate
import Times
import TimesAngle
import TimesAxis
import TimesLift
import TimesOdd
import TransverseMoments
import TubeAnswer
import TubeBase
import TubeBoundaryBridge
import TubeBranch
import TubeCap
import TubeContinuation
import TubeDegree
import TubeDiskSquare
import TubeFamily
import TubeGeometry
import TubeIdentities
import TubeIrreducible
import TubeMinimum
import TubeOrthogonal
import TubePatchDomains
import TubePatches
import TubeRealIdentity
import TubeRelations
import TubeSeparate
import TubeSharp
import TubeSides
import TubeSlice
import TubeSmall
import TubeSmallContinuation
import TubeSmallDefs
import TubeSmallFinal
import TubeSmallGerm
import TubeSupport
import TubeUniversal
import TubeUniversalDegree
import TubeUpper
import TubeUpperBridge
import TubeVolume
import TubeVolumeChecks
import Lean.Util.CollectAxioms

/-! Audit the transitive kernel dependencies of all theorem declarations
(including generated proof helpers) in each of the listed project modules. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let project : Array Name := #[`Arnold1987, `BracketBase, `BracketSeries, `Brackets, `DiskBase, `DiskBounds, `DiskCancel, `DiskCoeff, `DiskComp, `DiskDifference, `DiskEstimate, `DiskInverse, `DiskIteration, `DiskLeading, `DiskPerturb, `DiskPreserve, `DiskPsi, `DiskSeries, `DiskSlice, `DiskTaylor, `DiskV, `Flow, `FlowBase, `FlowDensity, `FlowDifferential, `FlowEuclidean, `FlowLeastPeriod, `FlowPeriods, `FlowSmooth, `GeneralTubeAll, `GeneralTubeAllVolume, `GeneralTubeBase, `GeneralTubeCap, `GeneralTubeGeometry, `GeneralTubeLatitude, `GeneralTubeLayer, `GeneralTubeMoments, `GeneralTubeNonzero, `GeneralTubePoly, `GeneralTubeRadial, `GeneralTubeRaw, `GeneralTubeReflect, `GeneralTubeResult, `GeneralTubeSlice, `GeneralTubeStrict, `GeneralTubeVolume, `GeneralTubeWeights, `Germs, `GermsAnalytic, `GermsApprox, `GermsAverage, `GermsBound, `GermsComposition, `GermsControl, `GermsCore, `GermsDisk, `GermsExact, `GermsFinal, `GermsFlow, `GermsHadamard, `GermsHadamardCore, `GermsHigher, `GermsInverse, `GermsJets, `GermsLocal, `GermsNorm, `GermsOrdinary, `GermsSolve, `GermsStep, `GermsTaylor, `GermsWeights, `GermsWords, `Hessian, `HyperDeform, `HyperFamily, `HyperMeanAlign, `HyperMeanFamily, `HyperMeanLifts, `HyperMeanRetract, `HyperRetract, `Hyperbolic, `HyperbolicAll, `HyperbolicCircle, `HyperbolicClass, `HyperbolicExistence, `HyperbolicExponential, `HyperbolicFinal, `HyperbolicIndex, `HyperbolicLines, `HyperbolicMean, `HyperbolicPlane, `HyperbolicRoots, `HyperbolicSpace, `HyperbolicTarget, `IterAlgebraic, `IterAlign, `IterBall, `IterBallAxis, `IterBallSlice, `IterBase, `IterCompact, `IterCross, `IterDefs, `IterDouble, `IterDoubleShape, `IterLift, `IterPiece, `IterPieces, `IterRadial, `IterReorder, `IterRotate, `IterStep, `IterVolume, `IterWeights, `LowClass, `LowDeform, `LowDegree, `LowDegreeContract, `LowDegreeExamples, `LowDegreeJets, `LowDegreeSigns, `LowDivision, `LowFamilies, `LowFirst, `LowGrid, `LowIndex, `LowInterpolate, `LowJetProduct, `LowLabel, `LowLocal, `LowProduct, `LowProductJoin, `LowProfile, `LowProfileShift, `LowRatio, `LowRetract, `LowShift, `LowSigned, `LowSort, `LowStraight, `LowTwo, `Radial, `Rotate, `Times, `TimesAngle, `TimesAxis, `TimesLift, `TimesOdd, `TransverseMoments, `TubeAnswer, `TubeBase, `TubeBoundaryBridge, `TubeBranch, `TubeCap, `TubeContinuation, `TubeDegree, `TubeDiskSquare, `TubeFamily, `TubeGeometry, `TubeIdentities, `TubeIrreducible, `TubeMinimum, `TubeOrthogonal, `TubePatchDomains, `TubePatches, `TubeRealIdentity, `TubeRelations, `TubeSeparate, `TubeSharp, `TubeSides, `TubeSlice, `TubeSmall, `TubeSmallContinuation, `TubeSmallDefs, `TubeSmallFinal, `TubeSmallGerm, `TubeSupport, `TubeUniversal, `TubeUniversalDegree, `TubeUpper, `TubeUpperBridge, `TubeVolume, `TubeVolumeChecks]
  let mut st : CollectAxioms.State := {}
  let mut thms : NameSet := {}
  let mut found := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if project.contains m then
      found := found + 1
      let md := env.header.moduleData[i]!
      for ci in md.constants do
        if let .axiomInfo _ := ci then
          throwError "axiom declared in project module {m}, {ci.name}"
        if let .thmInfo _ := ci then
          let (_, newState) := ((CollectAxioms.collect ci.name).run env).run st
          st := newState
          thms := thms.insert ci.name
  unless found == project.size do
    throwError "Only {found} of {project.size} modules audited"
  for a in st.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "unexpected axiom or compiler primitive {a}"
  logInfo m!"Checked {thms.toList.length} distinct theorem declarations (including generated helpers) in {found} project modules."
  logInfo m!"Transitive axiom dependencies {st.axioms}"

#print axioms Arnold1996.Euclidean.arnold_1996_21_euclidean
#print axioms Arnold1996.reversible_classification
#print axioms ArnoldHyper.arnold_2002_3
#print axioms ArnoldHyper.arnold_2001_3a
#print axioms ArnoldHyper.full_classification
#print axioms ArnoldGerms.formal_1992_5
#print axioms ArnoldGerms.analytic_1992_5
#print axioms ArnoldGerms.Higher.analytic_higher_1992_5
#print axioms ArnoldGerms.Disk.inverse_near
#print axioms ArnoldBracket.analytic_brackets
#print axioms Arnold1987.arnold_1987_14
#print axioms Arnold1987.AllDims.algebraic_family
#print axioms Arnold1987.AllDims.sharp_family
#print axioms Arnold1987.Iter.good_lift
#print axioms Arnold1987.Iter.double_algebraic
#print axioms Arnold1987.AllDims.small_cap_continuations
#print axioms Arnold1987.Iter.double_geometry
#print axioms ArnoldGerms.Approx.Stages.disk_limit_growth
#print axioms ArnoldHyper.retracts_exponential
#print axioms ArnoldHyper.both_null_lines
