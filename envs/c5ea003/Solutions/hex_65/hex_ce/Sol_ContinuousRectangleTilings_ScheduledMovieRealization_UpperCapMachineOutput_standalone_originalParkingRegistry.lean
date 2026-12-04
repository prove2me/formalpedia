-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput.standalone_originalParkingRegistry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:20:57.451541+00:00
-- url     : https://prove2.me/submissions/185217f3-66d0-4b3d-acf1-fefc9560d50c

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
import Definitions.hex_ba.hex_f3.Def_RectangleTilingsActualGuardedCapBank
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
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
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_30.hex_89.Def_RectangleTilingsUnaryParkingWaitingSeed
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_ed.hex_72.Def_RectangleTilingsBackwardEventUnaryParkingJoin
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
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
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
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
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_a9.hex_d7.Def_RectangleTilingsActualFinalOutsidePhysical
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Theorems.hex_5d.hex_62.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_nativeColumns_with_unchangedPhysical

/-! Uniformly fill literal event-free slabs of an actual directional problem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule



theorem DirectionalHoleAdmissible.projected_width_bound {ambient B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g₀ B₀ G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g₀ B₀ G kind)
    (hKind : kind.isBaseRun = false) (j : Fin 3) :
    (projectedLatticeBox B movie).upper j - (projectedLatticeBox B movie).lower j ≤ (B₀ : ℤ) := by
  cases kind with
  | bounded => exact h.side_condition (movie.succAbove j)
  | movieLong => exact h.side_condition (movie.succAbove j) (Fin.succAbove_ne _ _)
  | baseRun => cases hKind

theorem DirectionalHoleKind.base_gap_of_not_run {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (hKind : kind.isBaseRun = false) (g₀ G : ℕ) (j : Fin 3) :
    kind.requiredGap g₀ G (movie.succAbove j) = G := by
  rw [DirectionalHoleKind.requiredGap.eq_def, if_neg (Fin.succAbove_ne _ _)]
  cases kind <;> first | rfl | cases hKind



end ContinuousRectangleTilings

end

/-! Add literal periodic lookahead reserves to the actual upper cap.
The neighboring regular guard is kept complete, and a run uses its
actual orientation-independent reserve. The physical omitted set stays
exactly the realized cap omission; the added collars have zero ports.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}



namespace UpperCapLookahead

variable {X : UpperCapCollars W pad coarse capWidth radius space} {R : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {width reach : ℕ}
  (Y : UpperCapLookahead X R regularGuard width reach)







theorem neutral : finiteRegionCharge (deleteAxisPalette P movie)
    ((projectedLatticeBox A movie).finsetCells \ Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) = 0 := by
  dsimp only [owners, footprint]
  rw [Y.physical_exact]
  exact X.neutral

theorem exact_clip :
    extrudedRegion movie (A.upper movie - (top : ℤ)) top
      (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) =
    W.wrappedPhysical ∩ extrudedRegion movie (A.upper movie - (top : ℤ)) top
      (projectedLatticeBox A movie).finsetCells := by
  rw [show (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) = _ from Y.physical_exact]
  exact X.exact_clip





end UpperCapLookahead
end ScheduledMovieRealization







end ContinuousRectangleTilings

end

/-! Read the general standalone cap parking registry at the actual outside slice. -/

set_option autoImplicit false
set_option maxHeartbeats 8900000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)





theorem standalone_originalParkingRegistry_p2mProof_fa4679143960
    {ζ : Type} {events gridSide gridWidth gridDepth gridMargin gridOuter gridGap : ℕ}
    (J : Finset ζ) (O' : ζ → HalfOpenLatticeBox 3)
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J O'
      gridSide gridWidth gridDepth gridMargin gridOuter gridGap)
    (hGap : S.finalOutsideCut < A.upper movie - (top : ℤ)) (hTop : 0 < top)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (g0 B0 Gclose minimum bound count nativeGuard sourceGap : ℕ)
    (hG0 : 0 < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 Gclose (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ))
    (hMin : minimum ≤ g0) (hScale : minimum ≤ scale)
    (hBound : max B0 (scale * (M : ℕ)) ≤ bound)
    (hNativeG : nativeGuard ≤ Gclose) (hNativeOuter : nativeGuard ≤ gridOuter)
    (hNativeCount : I.card + Z.array.carriers.card ≤ count)
    (hPhys : ∀ p ∈ I, ∃ q ∈ J, O' q = projectedLatticeBox (B p) movie)
    (hHeld : ∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn G.machine)
    (hHeldPair : (Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (nativeGuard : ℤ))
    (hSourceHeld : ∀ p q, q ∈ Z.array.carriers →
      (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) space)
    (hSourceGap : (sourceGap : ℤ) ≤ space) (hMachineGuard : nativeGuard ≤ gridGap) :
    let U := Z.array.waitingDual M
    let base := projectedLatticeBox A movie
    let Pk := S.finalPhysicalKeys
    let keys := Pk.disjSum U.carriers
    let box := Sum.elim (fun p => projectedLatticeBox (B p) movie) (fun p => arrayFootprint movie (U.atom p) scale)
    keys.card ≤ count ∧
    (∀ p ∈ keys, (box p).IsNestedIn base) ∧
    (∀ p ∈ keys, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (bound : ℤ)) ∧
    (∀ p ∈ keys, ∀ j, ((box p).lower j = base.lower j ∨ (nativeGuard : ℤ) ≤ (box p).lower j - base.lower j) ∧
      ((box p).upper j = base.upper j ∨ (nativeGuard : ℤ) ≤ base.upper j - (box p).upper j)) ∧
    ((keys : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (nativeGuard : ℤ)) ∧
    (∀ p q, q ∈ keys → (Z.ports.orientedParkingClip p).footprint.SeparatedBy (box q) (sourceGap : ℤ)) ∧
    (keys.biUnion fun p => (box p).finsetCells) = S.finalPhysicalBase ∪ U.footprintSupport ∧
    Disjoint S.finalPhysicalBase U.footprintSupport ∧
    finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ (S.finalPhysicalBase ∪ U.footprintSupport)) = 0 := by
  intro U base Pk keys box
  have hKey (p : ι) (hp : p ∈ Pk) :
      p ∈ I ∧ (kind p).isBaseRun = false ∧ (B p).upper movie = A.upper movie := Finset.mem_filter.mp hp
  have hOldSize (p : ι) (hp : p ∈ Pk) (j : Fin 3) :
      (minimum : ℤ) ≤ (projectedLatticeBox (B p) movie).upper j - (projectedLatticeBox (B p) movie).lower j ∧
      (projectedLatticeBox (B p) movie).upper j - (projectedLatticeBox (B p) movie).lower j ≤ (bound : ℤ) := by
    have h := hGeom p (hKey p hp).1
    exact ⟨(Int.ofNat_le.mpr hMin).trans (h.minimum_width (movie.succAbove j)),
      (h.projected_width_bound (hKey p hp).2.1 j).trans (Int.ofNat_le.mpr ((le_max_left _ _).trans hBound))⟩
  have hOldNest (p : ι) (hp : p ∈ Pk) : (projectedLatticeBox (B p) movie).IsNestedIn base :=
    fun j => (hGeom p (hKey p hp).1).nested (movie.succAbove j)
  have hOldWall (p : ι) (hp : p ∈ Pk) (j : Fin 3) :
      ((projectedLatticeBox (B p) movie).lower j = base.lower j ∨
        (nativeGuard : ℤ) ≤ (projectedLatticeBox (B p) movie).lower j - base.lower j) ∧
      ((projectedLatticeBox (B p) movie).upper j = base.upper j ∨
        (nativeGuard : ℤ) ≤ base.upper j - (projectedLatticeBox (B p) movie).upper j) := by
    have h := (hGeom p (hKey p hp).1).boundary_gaps (movie.succAbove j)
    rw [(kind p).base_gap_of_not_run (hKey p hp).2.1 g0 Gclose j] at h
    exact ⟨h.1.imp_right ((Int.ofNat_le.mpr hNativeG).trans ·), h.2.imp_right ((Int.ofNat_le.mpr hNativeG).trans ·)⟩
  have hOldPair : (Pk : Set ι).Pairwise fun p q => (projectedLatticeBox (B p) movie).SeparatedBy
      (projectedLatticeBox (B q) movie) (nativeGuard : ℤ) := by
    intro p hp q hq hn
    obtain ⟨j, hj⟩ := (hSep (hKey p hp).1 (hKey q hq).1 hn).lower_gap (Int.ofNat_le.mpr hNativeG)
    have hP := (hGeom p (hKey p hp).1).minimum_width movie
    have hQ := (hGeom q (hKey q hq).1).minimum_width movie
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · have hpu := (hKey p hp).2.2
      have hqu := (hKey q hq).2.2
      have gPos : (0 : ℤ) < g0 := Int.ofNat_lt.mpr hG0
      have hGNonneg := Int.natCast_nonneg nativeGuard
      rcases hj with hj | hj <;> omega
    · exact ⟨j, hj⟩
  have hRoomWall (j : Fin 3) : base.lower j + (nativeGuard : ℤ) ≤ G.machine.lower j ∧
      G.machine.upper j + (nativeGuard : ℤ) ≤ base.upper j := by
    have hg := (Int.ofNat_le.mpr hNativeOuter : (nativeGuard : ℤ) ≤ gridOuter)
    have h := G.wall j
    change base.lower j + (gridOuter : ℤ) ≤ G.machine.lower j ∧
      G.machine.upper j + (gridOuter : ℤ) ≤ base.upper j at h
    exact ⟨by have := h.1; omega, by have := h.2; omega⟩
  have hOldRoom (p : ι) (hp : p ∈ Pk) :
      G.machine.SeparatedBy (projectedLatticeBox (B p) movie) (nativeGuard : ℤ) := by
    obtain ⟨q, hq, he⟩ := hPhys p (hKey p hp).1
    exact he ▸ (G.originalAvoid q hq).lower_gap (Int.ofNat_le.mpr hMachineGuard)
  have hKeyCount : Pk.card + U.carriers.card ≤ count := by
    exact (Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset _ _)) _).trans hNativeCount
  obtain ⟨hK, hRead, hNest, hWidth, hWalls, hPair, finishCharge⟩ :=
    U.nativeColumns_with_unchangedPhysical M hM base G.machine Pk (fun p => projectedLatticeBox (B p) movie)
      minimum bound count nativeGuard hScale ((le_max_right _ _).trans hBound) (Int.natCast_nonneg _)
      hKeyCount G.nested hRoomWall hHeld hHeldPair hOldNest hOldSize hOldWall hOldPair hOldRoom
  let face := A.upper movie - (top : ℤ)
  let allTop := Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)
  have hExact : extrudedRegion movie face top allTop = W.wrappedPhysical ∩ extrudedRegion movie face top base.finsetCells :=
    Y.exact_clip
  have hWhole := W.finalPhysical_reserve_exact (fun p hp => (hGeom p hp).nested) hGap
  have hFinal : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    rw [Nat.cast_add, S.finalOutsideWidth_cast]
    ring
  have hActual : allTop = S.finalPhysicalBase := by
    ext u
    let v : Site 4 := movie.insertNth face u
    have hv : v movie = face := Fin.insertNth_apply_same _ _ _
    have hProj : movie.removeNth v = u := Fin.removeNth_insertNth _ _ _
    have hTop' : face < A.upper movie := by
      have h := Int.natCast_pos.mpr hTop
      dsimp only [face]
      omega
    have hBase (h : v ∈ W.wrappedPhysical ∩ extrudedRegion movie face top base.finsetCells) :
        v ∈ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) S.finalPhysicalBase := by
      rw [hWhole]
      refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1, (mem_extrudedRegion _ _ _ _ _).mpr ?_⟩
      rw [hv, hFinal]
      exact ⟨hGap.le, hTop', ((mem_extrudedRegion _ _ _ _ _).mp (Finset.mem_inter.mp h).2).2.2⟩
    constructor
    · intro hu
      have hv' : v ∈ extrudedRegion movie face top allTop := (mem_extrudedRegion _ _ _ _ _).mpr
        ⟨by simpa only [hv] using (le_rfl : face ≤ face), by rw [hv]; exact lt_add_of_pos_right _ (Int.natCast_pos.mpr hTop),
          by rw [hProj]; exact hu⟩
      have hh := hBase (hExact ▸ hv')
      have hv'' := ((mem_extrudedRegion _ _ _ _ _).mp hh).2.2
      simpa only [hProj] using hv''
    · intro hu
      have hv' : v ∈ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) S.finalPhysicalBase :=
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨by rw [hv]; exact hGap.le,
          by rw [hv, hFinal]; exact hTop', by rw [hProj]; exact hu⟩
      rw [hWhole] at hv'
      have hv'' : v ∈ W.wrappedPhysical ∩ extrudedRegion movie face top base.finsetCells := by
        refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv').1, (mem_extrudedRegion _ _ _ _ _).mpr ?_⟩
        exact ⟨by simpa only [hv] using (le_rfl : face ≤ face), by rw [hv]; exact lt_add_of_pos_right _ (Int.natCast_pos.mpr hTop),
          ((mem_extrudedRegion _ _ _ _ _).mp (Finset.mem_inter.mp hv').2).2.2⟩
      have hh := ((mem_extrudedRegion movie face top allTop v).mp (hExact.symm ▸ hv'')).2.2
      simpa only [hProj] using hh
  have hPhysicalCharge : finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ S.finalPhysicalBase) = 0 := by
    rw [← hActual]
    exact Y.neutral
  have hCharge := finishCharge hPhysicalCharge
  have hSource (p : Fin Z.ports.count) (q : ι ⊕ ArrayCarrier P) (hq : q ∈ keys) :
      (Z.ports.orientedParkingClip p).footprint.SeparatedBy (box q) (sourceGap : ℤ) := by
    rcases q with q | q
    · have hq' := hKey q (Finset.inl_mem_disjSum.mp hq)
      have hCap : q ∈ physicalCapInventory I A B movie true :=
        (mem_physicalCapInventory I A B movie true q).mpr ⟨hq'.1, hq'.2.2⟩
      have hOwner : (Sum.inl q : ι ⊕ ι) ∈ W.upperCapOwners :=
        Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hCap, hq'.2.1⟩)
      have h := (Z.active_clear p (Sum.inl q) hOwner).lower_gap hSourceGap
      simpa only [Sum.elim_inl, id_eq, W.physicalBox_eq_native q hq'.2.1] using h
    · have hq' : q ∈ Z.array.carriers := Finset.inr_mem_disjSum.mp hq
      exact (hSourceHeld p q hq').lower_gap hSourceGap
  have hDis : Disjoint S.finalPhysicalBase U.footprintSupport := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hv
    have hg : (box (Sum.inl p)).SeparatedBy (box (Sum.inr q)) (nativeGuard : ℤ) :=
      hPair (Finset.inl_mem_disjSum.mpr hp) (Finset.inr_mem_disjSum.mpr hq) (by simp)
    exact Finset.disjoint_left.mp (hg.disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
  exact ⟨hK, hNest, hWidth, hWalls, hPair, hSource, hRead, hDis, hCharge⟩

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput.standalone_originalParkingRegistry_p2mProof_fa4679143960 := @ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput.standalone_originalParkingRegistry_p2mProof_fa4679143960
