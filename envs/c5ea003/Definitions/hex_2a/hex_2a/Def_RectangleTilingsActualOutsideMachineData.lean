-- Prove2me | Definitions.hex_2a.hex_2a.Def_RectangleTilingsActualOutsideMachineData
-- name    : RectangleTilingsActualOutsideMachineData
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:23:09.444741+00:00
-- url     : https://prove2.me/theorems/2a2a922b-bf80-5e43-bd32-de0ac11b43b3
-- title:
--   RectangleTilingsActualOutsideMachineData

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_78.hex_3b.Def_RectangleTilingsMachineCollarArrivalReadback
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_94.hex_ad.Def_RectangleTilingsUnaryPhaseForeignRegistry
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_62.hex_23.Def_RectangleTilingsActualSpineRestoreGroupedPhysical
import Definitions.hex_79.hex_99.Def_RectangleTilingsReindexFiniteCharge
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_21.hex_c8.Def_RectangleTilingsExactGuardedArrayMachine
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_8d.hex_39.Def_RectangleTilingsCollectorMachineSourceInterleave
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_d9.hex_22.Def_RectangleTilingsSharedMovieEndpointAdditionalObstacles
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_df.hex_b8.Def_RectangleTilingsOrdinaryStationaryEnclosures
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_52.hex_2d.Def_RectangleTilingsGuardedMachineParkedFaces
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_81.hex_60.Def_RectangleTilingsActualBankedCenterCatalogue
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual completed outside stages hand their original sources,
retimed parked lanes, and native ownership directly to the machine. -/

set_option autoImplicit false
set_option maxHeartbeats 38000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StraightMovieBridge
open ScheduledMovieRealization (bankObstacleKeys)
open scoped Classical BigOperators

structure ActualRunClipReadback
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S) where
  key : Type
  clips : Finset key
  original : key → PeriodicMovieClip M movie
  cover : (clips.biUnion fun p => (original p).movieCells) = W.runChannels
  nested : ∀ p ∈ clips, (original p).footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells
  separated : (clips : Set key).PairwiseDisjoint fun p => (original p).movieCells

structure ActualOutsideMachineData
    {ι α β τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {events side width depth margin outer guard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) I
      (fun p => projectedLatticeBox (W.physicalBox p) movie) side width depth margin outer guard)
    {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
    {collar center : ℕ} (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (scale arrayGap arrayCount sourceCount cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ)
    (JL : Finset α) (JR : Finset β) where
  left : ArrayBoundary P movie scale
  right : ArrayBoundary P movie scale
  leftPlace : EndpointArrayPlacement G.room false arrayGap left
  rightPlace : EndpointArrayPlacement G.room true arrayGap right
  leftCount : left.carriers.card ≤ arrayCount
  rightCount : right.carriers.card ≤ arrayCount
  sourceCount_le : JL.card + JR.card ≤ sourceCount
  originalL : α → StraightMovieBridge M movie
  parkedL : α → StraightMovieBridge M movie
  originalR : β → StraightMovieBridge M movie
  parkedR : β → StraightMovieBridge M movie
  sourceL : α → Finset (Site 4)
  sourceR : β → Finset (Site 4)
  address : α ⊕ β ↪ τ
  key_mem : ∀ p ∈ JL.disjSum JR, address p ∈ keys
  parked_in_bank : ∀ p ∈ JL.disjSum JR, let c := continuingLaneClip parkedL parkedR p
    c.footprint.IsNestedIn (bank.box (address p, c.normal))
  parked_geometry : ∀ p ∈ JL.disjSum JR, CollectorOriginalGeometry (projectedLatticeBox A movie)
    (continuingLaneClip parkedL parkedR p) cutoff minimum pad rawBound rawBound sourceGuard
  parked_rod : ∀ p ∈ JL.disjSum JR, StationaryUnaryRod (projectedLatticeBox A movie)
    (continuingLaneClip parkedL parkedR p) rodMinimum rawBound rodClearance
  normal_width : ∀ p ∈ JL.disjSum JR, let c := continuingLaneClip parkedL parkedR p
    (exteriorMinimum : ℤ) ≤ c.footprint.upper c.normal - c.footprint.lower c.normal
  normal_contact : ∀ p ∈ JL.disjSum JR, let c := continuingLaneClip parkedL parkedR p
    let base := projectedLatticeBox A movie
    c.footprint.lower c.normal = base.lower c.normal ∨ c.footprint.upper c.normal = base.upper c.normal →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ c.footprint.upper c.normal - c.footprint.lower c.normal
  original_baseL : ∀ p ∈ JL, (originalL p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells
  original_baseR : ∀ p ∈ JR, (originalR p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells
  early : ∀ p ∈ JL, (originalL p).arrival + ((originalL p).arrivalWidth : ℤ) ≤ S.time.lo ∧ (parkedL p).cut ≤ S.time.lo
  late : ∀ p ∈ JR, S.outsideStart ≤ (originalR p).outgoing.start ∧ S.outsideStart ≤ (parkedR p).arrival
  terminalL : ∀ p ∈ JL, (parkedL p).arrival = (C.cell (actualCollectorReceive parkedL p)).lower ∧
    (parkedL p).arrivalWidth ≤ (C.cell (actualCollectorReceive parkedL p)).width
  terminalR : ∀ p ∈ JR, (parkedR p).cut = (C.cell (actualCollectorEmit parkedR p)).upper ∧
    (parkedR p).outgoing.width ≤ (C.cell (actualCollectorEmit parkedR p)).width
  terminalWidthL : ∀ p ∈ JL, minimum ≤ (parkedL p).arrivalWidth ∧ (parkedL p).arrivalWidth ≤ rawBound
  terminalWidthR : ∀ p ∈ JR, minimum ≤ (parkedR p).outgoing.width ∧ (parkedR p).outgoing.width ≤ rawBound
  positiveL : ∀ p ∈ JL, ((originalL p).cells ∪ (parkedL p).cells) ⊆ A.finsetCells ∧
    FiniteRegionTiling P ((originalL p).cells ∪ (parkedL p).cells)
  positiveR : ∀ p ∈ JR, ((originalR p).cells ∪ (parkedR p).cells) ⊆ A.finsetCells ∧
    FiniteRegionTiling P ((originalR p).cells ∪ (parkedR p).cells)
  internalL : ∀ p ∈ JL, Disjoint (originalL p).cells (parkedL p).cells
  internalR : ∀ p ∈ JR, Disjoint (originalR p).cells (parkedR p).cells
  pairL : (JL : Set α).PairwiseDisjoint (fun p => (originalL p).cells ∪ (parkedL p).cells)
  pairR : (JR : Set β).PairwiseDisjoint (fun p => (originalR p).cells ∪ (parkedR p).cells)
  owned : ((JL.biUnion fun p => (originalL p).cells ∪ (parkedL p).cells) ∪
    (JR.biUnion fun p => (originalR p).cells ∪ (parkedR p).cells)) ∩ W.wrappedPhysical = W.runChannels
  stageL : let base := (projectedLatticeBox A movie).finsetCells
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) left
      ((W.wrappedPhysical ∪ JL.biUnion (fun p => (originalL p).cells ∪ (parkedL p).cells)) ∩
        extrudedRegion movie (A.lower movie) S.leftHeight base) (A.lower movie) S.leftHeight
  stageR : let base := (projectedLatticeBox A movie).finsetCells
    PositiveArrayStage base right (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ JR.biUnion (fun p => (originalR p).cells ∪ (parkedR p).cells)) ∩
        extrudedRegion movie S.outsideStart S.rightHeight base) S.outsideStart S.rightHeight
  sourceChargeL : ∀ p ∈ JL,
    finiteRegionCharge P (sourceL p) + finiteRegionCharge P (parkedL p).incoming.movieCells = 0
  sourceChargeR : ∀ p ∈ JR,
    finiteRegionCharge P (sourceR p) + finiteRegionCharge P (parkedR p).outgoing.movieCells = 0
  totalChargeL :
    finiteRegionCharge P ((JL.biUnion fun p => (originalL p).cells ∪ (parkedL p).cells) ∩
      extrudedRegion movie (A.lower movie) S.leftHeight (projectedLatticeBox A movie).finsetCells) =
      ∑ p ∈ JL, finiteRegionCharge P (sourceL p)
  totalChargeR :
    finiteRegionCharge P ((JR.biUnion fun p => (originalR p).cells ∪ (parkedR p).cells) ∩
      extrudedRegion movie S.outsideStart S.rightHeight (projectedLatticeBox A movie).finsetCells) =
      ∑ p ∈ JR, finiteRegionCharge P (sourceR p)

end ContinuousRectangleTilings


