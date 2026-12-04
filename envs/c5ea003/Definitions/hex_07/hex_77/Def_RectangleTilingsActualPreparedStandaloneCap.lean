-- Prove2me | Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
-- name    : RectangleTilingsActualPreparedStandaloneCap
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:27:55.212613+00:00
-- url     : https://prove2.me/theorems/0777d491-3ba2-56ff-95ad-16d76bd66df3
-- title:
--   RectangleTilingsActualPreparedStandaloneCap

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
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
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_d9.hex_22.Def_RectangleTilingsSharedMovieEndpointAdditionalObstacles
import Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
import Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
import Definitions.hex_ff.hex_77.Def_RectangleTilingsActualStandaloneCapHandoff
import Definitions.hex_2d.hex_6e.Def_RectangleTilingsActualCapOutsideGeometry
import Definitions.hex_99.hex_f1.Def_RectangleTilingsActualCapArrayState
import Definitions.hex_22.hex_62.Def_RectangleTilingsStandaloneCapParkedPrefix
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_a9.hex_d7.Def_RectangleTilingsActualFinalOutsidePhysical
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
import Definitions.hex_ba.hex_f3.Def_RectangleTilingsActualGuardedCapBank
import Definitions.hex_20.hex_31.Def_RectangleTilingsUnaryParkingNestedRegistry
import Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_ea.hex_51.Def_RectangleTilingsProtectedFinalArrayCapStage
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_60.hex_07.Def_RectangleTilingsCohortHoldingRooms
import Definitions.hex_5c.hex_9a.Def_RectangleTilingsCountedCapRoom
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_30.hex_89.Def_RectangleTilingsUnaryParkingWaitingSeed
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_ed.hex_72.Def_RectangleTilingsBackwardEventUnaryParkingJoin
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
import Definitions.hex_cb.hex_3e.Def_RectangleTilingsScheduledCapWrapReadback
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_91.hex_d3.Def_RectangleTilingsGenuineUpperCapBootstrap
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_94.hex_ad.Def_RectangleTilingsUnaryPhaseForeignRegistry
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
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
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_62.hex_23.Def_RectangleTilingsActualSpineRestoreGroupedPhysical
import Definitions.hex_79.hex_99.Def_RectangleTilingsReindexFiniteCharge
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_ad.hex_2a.Def_RectangleTilingsUpperCapParkingReadback
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance

/-! The actual cap and its standalone parking start from the same protected
schedule, endpoint grid and bank used by the ordinary and central stages. -/

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 22000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests}
  {K B0 : ℕ} {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

 abbrev events (_ : L.Prepared W phase clearance size) := ActualOutsideMovieScalars.eventSlots K
 abbrev upperTag (V' : L.Prepared W phase clearance size) := upperCapEndpointTag M (events V') top
 abbrev capHoles (_ : L.Prepared W phase clearance size) := I.disjSum I
 abbrev capObstacle (_ : L.Prepared W phase clearance size) :=
  Sum.elim (fun p => projectedLatticeBox (W.physicalBox p) movie) (fun p => projectedLatticeBox (B p) movie)
 abbrev capGridCount (V' : L.Prepared W phase clearance size) := Fintype.card (MovieEndpointTag M (events V'))
private abbrev capGridTags (V' : L.Prepared W phase clearance size) := (Fintype.equivFin (MovieEndpointTag M (events V'))).symm
 abbrev capRow (V' : L.Prepared W phase clearance size) := movieEndpointRow ∘ capGridTags V'
 abbrev capColumn (V' : L.Prepared W phase clearance size) := movieEndpointColumn ∘ capGridTags V'

 def capGrid := V.grid.appendObstacles I (fun p => projectedLatticeBox (B p) movie) (fun p hp => by
  apply HalfOpenLatticeBox.SeparatedBy.symm
  apply (V.grid.originalAvoid p hp).symm.mono_endpoints
  intro j
  have hn := W.original_nested_physicalBox p (fun i => ((V.geom p hp).nested i).2.1) (movie.succAbove j)
  exact ⟨hn.1, hn.2.2⟩)

private abbrev ActualLookahead (T : UpperCapRecodingWindow S) :=
  UpperCapLookahead V.nativeCap T (fun p => projectedLatticeBox (B p) movie) L.lookWidth
    (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse))

private abbrev ActualCapOutput {T : UpperCapRecodingWindow S} (Y : V.ActualLookahead T) :=
  UpperCapMachineOutput Y U.scale U.cap.aperture L.D.capArrays L.D.capPorts (U.cap.capGuard : ℤ)
    (capObstacle V) (capHoles V) ((M : ℕ) + 1) ((M : ℕ) + 1) L.machine.width L.machine.depth L.machine.side
    (L.rooms.roomMarginNeed L.machine.arrayGap) L.cap.arrayGap L.machine.spatial.reserveGap
    (capGridCount V) (capRow V) (capColumn V)

structure CapEmission (T : UpperCapRecodingWindow S) (attached : Option (Fin (events V))) where
  look : V.ActualLookahead T
  output : V.ActualCapOutput look
  machine : output.machine = V.grid.machine
  positive : 0 < output.ports.count
  held : ∀ p ∈ output.array.carriers,
    (arrayFootprint movie (output.array.atom p) U.scale).IsNestedIn (V.grid.room (upperTag V))
  heldPair : (output.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
    (arrayFootprint movie (output.array.atom p) U.scale).SeparatedBy
      (arrayFootprint movie (output.array.atom q) U.scale) (L.cap.arrayGap : ℤ)
  sourceHeld : ∀ p q, q ∈ output.array.carriers →
    (output.ports.footprint p).SeparatedBy (arrayFootprint movie (output.array.atom q) U.scale) (L.cap.space : ℤ)
  sourceBank : ∀ p j, (output.ports.footprint p).SeparatedBy (V.macroBank.box ((), j)) 0
  sourceEvent : ∀ p event, attached = some event → ∀ r,
    (output.ports.footprint p).SeparatedBy (V.grid.eventRoomEnvelope event true L.cap.eventPadding r) 0
  sourceFar : ∀ p, let c := output.ports.orientedParkingClip p
    (L.far : ℤ) ≤ c.footprint.lower c.normal - (projectedLatticeBox A movie).lower c.normal ∨
    (L.far : ℤ) ≤ (projectedLatticeBox A movie).upper c.normal - c.footprint.upper c.normal



namespace CapEmission

variable {V} {T : UpperCapRecodingWindow S} {attached : Option (Fin (events V))}
  (E : V.CapEmission T attached)

abbrev Key := Fin E.output.ports.count

abbrev initialArray := E.output.array.waitingDual M

abbrev source := E.output.ports.orientedParkingClip

def bankKey : E.Key ↪ L.BankKey where
  toFun p := .inr (.inr ⟨p.val, p.isLt.trans_le (by
    simpa only [ActualOutsideMovieScalars.capPorts, ActualDirectionalCountedSources.sizing, zero_add]
      using E.output.ports.count_le)⟩)
  inj' := by
    intro p q h
    apply Fin.ext
    injection h with h'
    injection h' with h''
    exact congrArg (fun z : Fin ((L.D.sizing R K).capPorts) => z.val) h''

def initialState (guardGap slotsPerBirth arraysPerSlot : ℕ) (hGap : guardGap ≤ L.cap.arrayGap) :
    CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh guardGap slotsPerBirth arraysPerSlot
      E.initialArray 0 E.initialArray :=
  E.output.actualInwardCapState V.capGrid L.ordinary.mesh guardGap slotsPerBirth arraysPerSlot E.held
    (fun _ hp _ hq hn => (E.heldPair hp hq hn).lower_gap (Int.ofNat_le.mpr hGap))

theorem sourceNested (p : E.Key) : (E.source p).footprint.IsNestedIn (projectedLatticeBox A movie) := by
  have hPad : U.cap.aperture ≤ U.cap.capPad :=
    (le_max_left _ _).trans U.cap_recoding_pad
  exact (E.output.oriented_parking_geometry U.cap.rodMinimum U.cap.minimumPort U.cap.rawBound U.cap.clearance
    U.cap.phasePad U.cap.separation U.cap_rod_aperture ((le_max_left _ _).trans U.cap_short) U.cap_raw_aperture
    (U.cap_rod_aperture.trans hPad) ((le_max_right _ _).trans ((le_max_right _ _).trans U.cap_recoding_pad))
    ((le_max_left _ _).trans ((le_max_right _ _).trans U.cap_recoding_pad))
    (Int.ofNat_le.mpr ((le_max_left _ _).trans U.cap_guard))
    (Int.ofNat_le.mpr ((le_max_right _ _).trans U.cap_guard)) (U.cap_aperture_pos.trans_le hPad)).1 p

theorem sourceStock
    (hGuard : max U.bankMinimum U.machine.clearance ≤ U.cap.capGuard)
    (hPad : U.machine.clearance ≤ U.cap.capPad) (p : E.Key) :
    L.sourceStock U.bankMinimum (projectedLatticeBox A movie) (E.source p) := by
  have ha : U.cap.aperture ≤ U.cap.capPad :=
    (le_max_left _ _).trans U.cap_recoding_pad
  have hc : U.cap.clearance ≤ U.cap.capPad :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans U.cap_recoding_pad
  have hContact : U.cap.phasePad + (M : ℕ) ≤ U.cap.capPad :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans U.cap_recoding_pad
  have hRod : stockRodMinimum U U.bankMinimum ≤ U.cap.aperture :=
    max_le (U.bank_terminal.trans U.terminal_cap_aperture) (max_le U.cap_rod_aperture U.machine_rod_cap)
  have hClear : stockRodClearance U U.bankMinimum ≤ U.cap.capPad :=
    max_le (U.bank_terminal.trans (U.terminal_cap_aperture.trans ha)) (max_le hc hPad)
  have hShort : max U.cutoff U.machine.terminalWidth ≤ U.cap.aperture :=
    max_le (U.terminal_cutoff.trans U.terminal_cap_aperture) U.terminal_cap_aperture
  have hClearGuard : stockRodClearance U U.bankMinimum ≤ U.cap.capGuard :=
    max_le ((le_max_left _ _).trans hGuard)
      (max_le ((le_max_left _ _).trans U.cap_guard) ((le_max_right _ _).trans hGuard))
  have hFar (q : E.Key) := (E.sourceFar q).imp
    ((Int.ofNat_le.mpr L.guard_far).trans ·) ((Int.ofNat_le.mpr L.guard_far).trans ·)
  exact E.output.actualCapOutletGeometry (U.cap_aperture_pos.trans_le ha) hRod hShort U.raw_cap
    (max_le (max_le (hRod.trans ha) hClear) (max_le U.cutoff_capPad hContact)) (Int.ofNat_le.mpr hClearGuard)
    (U.exterior_terminal.trans (U.terminal_cap_aperture.trans ha)) hFar p

end CapEmission

abbrev CapSourceKeys {T : UpperCapRecodingWindow S} (E : V.CapEmission T none) :=
  (Finset.univ : Finset E.Key)

structure StandaloneCap {T : UpperCapRecodingWindow S} (E : V.CapEmission T none) where
  face : T.window.upper = A.upper movie - (top : ℤ)
  left : S.finalOutsideCut ≤ T.window.lower
  parking : FixedRunParking M movie (projectedLatticeBox A movie) (V.CapSourceKeys E) E.source
    (bankObstacleKeys I) (W.bankObstacle V.grid.machine) L.rooms.laneGap L.machine.spatial.bankMargin
  clock : LiteralMovieChronology (-T.window.upper) (-T.window.lower) M
  count : clock.count = (V.CapSourceKeys E).card
  bridges : parking.UnaryParkingConnectors (P := P) clock count (-T.window.lower) U.cap.minWidth
  height_pos : 0 < clock.height
  parkedNested : ∀ p, (parking.parked p).footprint.IsNestedIn
    (V.bank.box (E.bankKey p, (parking.parked p).normal))
  inset : ∀ p, (parking.parked p).BankInset (V.bank.box (E.bankKey p, (parking.parked p).normal))
    L.machine.spatial.slack
  stage : PositiveArrayStage (projectedLatticeBox A movie).finsetCells E.initialArray E.initialArray
    (extrudedRegion movie (-T.window.upper) clock.height S.finalPhysicalBase ∪
      bridges.literalBridgeCells.filter (fun u => -T.window.upper ≤ u movie ∧ u movie < -T.window.lower))
    (-T.window.upper) clock.height



namespace StandaloneCap

variable {T : UpperCapRecodingWindow S} {E : V.CapEmission T none} (Z : V.StandaloneCap E)

abbrev capLanes := (V.CapSourceKeys E).biUnion fun p => (Z.parking.parked p).footprint.finsetCells

def priorStock
    (hGuard : max U.bankMinimum U.machine.clearance ≤ U.cap.capGuard)
    (hPad : U.machine.clearance ≤ U.cap.capPad) :
    PriorBankStock V.localBank L.machine.spatial.slack (L.sourceStock U.bankMinimum (projectedLatticeBox A movie)) Z.capLanes where
  Key := E.Key
  finiteKey := inferInstance
  address := E.bankKey
  original := E.source
  parked := Z.parking.parked
  source := E.sourceStock hGuard hPad
  key_mem := fun _ => Finset.mem_univ _
  nested := Z.parkedNested
  inset := Z.inset
  literalShape := fun p => ⟨Z.parking.shift p, Z.parking.normal_fixed p (Finset.mem_univ _), rfl, rfl⟩
  cover := rfl

end StandaloneCap

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared


