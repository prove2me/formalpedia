-- Prove2me | Definitions.hex_2e.hex_8d.Def_RectangleTilingsPreparedPositiveOutwardCap
-- name    : RectangleTilingsPreparedPositiveOutwardCap
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:29:25.894741+00:00
-- url     : https://prove2.me/theorems/2e8d457b-5001-5d36-a432-76a3149b5823
-- title:
--   RectangleTilingsPreparedPositiveOutwardCap

import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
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
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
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
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry

/-! Package the actual outward cap and its late raw clearance for the
ordinary birth adjacent to the top cap. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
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

 abbrev upperCapRoom := V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)

structure PositiveOutwardCap (T : UpperCapRecodingWindow S) (attached : Option (Fin (ActualOutsideMovieScalars.eventSlots K))) where
  look : UpperCapLookahead V.nativeCap T (fun p => projectedLatticeBox (B p) movie) L.lookWidth
    (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse))
  array : ArrayBoundary P movie U.scale
  channels : Finset (Site 4)
  ports : LiteralMoviePorts M movie (A.upper movie - (top : ℤ) + (top : ℤ))
    (U.cap.aperture + (M : ℕ)) L.D.capPorts true channels
  positive : 0 < ports.count
  array_count : array.carriers.card ≤ L.D.capArrays
  array_height : ∀ p ∈ array.carriers, array.height p = top
  array_nested : ∀ p ∈ array.carriers, (arrayFootprint movie (array.atom p) U.scale).IsNestedIn (upperCapRoom V)
  array_inset : ∀ p ∈ array.carriers, ∀ j,
    (upperCapRoom V).lower j + (L.cap.arrayGap : ℤ) ≤ (arrayFootprint movie (array.atom p) U.scale).lower j ∧
    (arrayFootprint movie (array.atom p) U.scale).upper j + (L.cap.arrayGap : ℤ) ≤ (upperCapRoom V).upper j
  array_pair : (array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
    (arrayFootprint movie (array.atom p) U.scale).SeparatedBy
      (arrayFootprint movie (array.atom q) U.scale) (L.cap.arrayGap : ℤ)
  array_inside : array.footprintSupport ⊆ (projectedLatticeBox A movie).finsetCells
  physical_inside : (look.owners.biUnion fun q => (look.footprint q).finsetCells) ⊆ (projectedLatticeBox A movie).finsetCells
  array_physical : Disjoint array.footprintSupport (look.owners.biUnion fun q => (look.footprint q).finsetCells)
  port_width : ∀ p j, j ≠ ports.normal p → (U.cap.aperture : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j
  port_pair : Pairwise fun p q => (ports.footprint p).SeparatedBy (ports.footprint q)
    (max (U.cap.capGuard : ℤ) (1 + 8 * (L.ordinary.mesh : ℤ)))
  active_clear : ∀ p q, q ∈ W.upperCapOwners →
    (ports.footprint p).SeparatedBy (projectedLatticeBox (W.physicalBox (Sum.elim id id q)) movie) (L.cap.space : ℤ)
  no_outlet_clear : ∀ p (q : ↥look.owners), (look.chart.collars q).count = 0 →
    (ports.footprint p).SeparatedBy (look.chart.outer q.val) 0
  transverse : ∀ p j, movie.succAbove j ≠ ports.normal p →
    (projectedLatticeBox A movie).lower j + (U.cap.capGuard : ℤ) ≤ (ports.footprint p).lower j ∧
    (ports.footprint p).upper j + (U.cap.capGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j
  normal : ∀ p j, movie.succAbove j = ports.normal p →
    (ports.footprint p).NormalWallMargins (projectedLatticeBox A movie) j U.cap.capPad ∧
    (U.cap.capPad : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
    ((L.far : ℤ) ≤ (ports.footprint p).lower j - (projectedLatticeBox A movie).lower j ∨
      (L.far : ℤ) ≤ (projectedLatticeBox A movie).upper j - (ports.footprint p).upper j)
  helper : Fin ports.count → Fin 3
  helper_clear : ∀ p, let j := helper p
    4 * (L.ordinary.mesh : ℤ) ≤ (ports.footprint p).lower j - (projectedLatticeBox A movie).lower j ∧
    4 * (L.ordinary.mesh : ℤ) ≤ (projectedLatticeBox A movie).upper j - (ports.footprint p).upper j
  source_held : ∀ p q, q ∈ array.carriers →
    (ports.footprint p).SeparatedBy (arrayFootprint movie (array.atom q) U.scale) (L.cap.space : ℤ)
  source_bank : ∀ p j, (ports.footprint p).SeparatedBy (V.macroBank.box ((), j))
    (1 + 4 * (L.ordinary.mesh : ℤ))
  source_event : ∀ p event, attached = some event → ∀ r,
    (ports.footprint p).SeparatedBy (V.grid.eventRoomEnvelope event true L.cap.eventPadding r) 0
  source_inside : channels ⊆ extrudedRegion movie (A.upper movie - (top : ℤ)) top
    ((projectedLatticeBox A movie).finsetCells \ ((look.owners.biUnion fun q => (look.footprint q).finsetCells) ∪
      array.footprintSupport))
  tile : FiniteRegionTiling P (extrudedRegion movie (A.upper movie - (top : ℤ)) top
    ((projectedLatticeBox A movie).finsetCells \ ((look.owners.biUnion fun q => (look.footprint q).finsetCells) ∪
      array.footprintSupport)) \ channels)

structure CapRawClearance {T : UpperCapRecodingWindow S}
    {attached : Option (Fin (ActualOutsideMovieScalars.eventSlots K))}
    (E : V.CapEmission T attached) where
  helper : E.Key → Fin 3
  helper_clear : ∀ p, let j := helper p
    4 * (L.ordinary.mesh : ℤ) ≤ (E.source p).footprint.lower j - (projectedLatticeBox A movie).lower j ∧
    4 * (L.ordinary.mesh : ℤ) ≤ (projectedLatticeBox A movie).upper j - (E.source p).footprint.upper j
  pair : Pairwise fun p q => (E.source p).footprint.SeparatedBy (E.source q).footprint
    (1 + 8 * (L.ordinary.mesh : ℤ))
  bank : ∀ p j, (E.source p).footprint.SeparatedBy (V.macroBank.box ((), j))
    (1 + 4 * (L.ordinary.mesh : ℤ))





end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared


