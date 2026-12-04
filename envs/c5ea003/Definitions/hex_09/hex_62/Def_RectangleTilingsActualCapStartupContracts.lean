-- Prove2me | Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
-- name    : RectangleTilingsActualCapStartupContracts
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:18:22.198233+00:00
-- url     : https://prove2.me/theorems/0962368a-1911-584b-93ca-e43d0e11cdd4
-- title:
--   RectangleTilingsActualCapStartupContracts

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
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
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
import Definitions.hex_d4.hex_f0.Def_RectangleTilingsEventRecodingProjectedCharge
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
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
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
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
import Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking

/-! Contracts of the independently compiled stages used by the single
cap startup budget. Each contract names the actual local data it consumes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

def ActualCapTimedBankCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (minWidth slot transverse : ℕ) : Prop :=
    ∀ {ι κ ν : Type} [Fintype ν] {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
      {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
      (key : ν ↪ ι) (source : ν → PeriodicMovieClip M movie) (hKey : ∀ p, key p ∈ I)
      (W : EventInterval) (arrival : ℤ) (slack upper : ℕ),
    0 < Fintype.card ν → Fintype.card ν * slot ≤ W.width → (M : ℕ) ∣ W.width →
    W.upper ≤ arrival → W.upper ≡ arrival [ZMOD (M : ℤ)] →
    upper + (M : ℕ) + 2 * slack ≤ side → gap ≤ slack →
    (∀ p, (source p).start + ((source p).width : ℤ) ≤ W.lower ∧
      (source p).start + ((source p).width : ℤ) ≡ W.lower [ZMOD (M : ℤ)]) →
    (∀ p, (source p).footprint.IsNestedIn A) →
    (∀ p j, (source p).footprint.lower j < (source p).footprint.upper j) →
    (∀ p j, j ≠ (source p).normal →
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (upper : ℤ)) →
    (∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells (source p).footprint.finsetCells) →
    ∃ R : FixedRunParking M movie A (Finset.univ : Finset ν) source J O gap margin,
    ∃ C : LiteralMovieChronology W.lower W.upper M, ∃ hCount : C.count = (Finset.univ : Finset ν).card,
    Nonempty (FixedRunParking.UnaryParkingConnectors (P := P) R C hCount arrival minWidth) ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, slot ≤ (C.cell k).width)

def ActualCapPositiveParkingCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (minimumPort minimumPhysical C₀ rawBound minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room : ℕ) : Prop :=
    ∀ {ι κ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish : ℤ}
      (F : FixedRunParking M movie A I source J obstacle gap margin)
      (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
      (E : F.UnaryParkingConnectors (P := P) C hCount finish minWidth)
      (_residue : Site 3) (active : Finset κ) (physical : Finset (Site 3))
      {scale : ℕ} (held : ArrayBoundary P movie scale),
    clearance ≤ margin → sourceGap ≤ gap → I.Nonempty → I.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, StationaryUnaryRod A (source q) C₀ rawBound clearance) →
    (∀ q ∈ I, let j := (source q).normal
      ((source q).footprint.lower j = A.lower j ∨ (source q).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ k < C.count, slotNeed ≤ (C.cell k).width) → (M : ℕ) ≤ C.height →
    (∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) →
    (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) (nativeGuard : ℤ)) →
    (active.biUnion fun q => (obstacle q).finsetCells) = physical ∪ held.footprintSupport →
    Disjoint physical held.footprintSupport →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ (physical ∪ held.footprintSupport)) = 0 →
    PositiveArrayStage A.finsetCells held held
      (extrudedRegion movie start C.height physical ∪ E.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish))
      start C.height

def ActualCapEmitterCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (aperture pad : ℕ) (guard : ℤ) (capHeight : ℕ) (radius : ℤ) (scale capCount coarse arrayBound portBound arrayGap : ℕ) (space : ℤ) (roomFloor : ℕ) : Prop :=
    ∀ {ι κ ζ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (T : UpperCapRecodingWindow S)
      {capWidth : ℕ} (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
      (Y : ScheduledMovieRealization.UpperCapLookahead X T regularGuard lookWidth lookReach)
      (bank : Finset ζ) (blank : ζ → HalfOpenLatticeBox 3)
      (C : MixedCapCollars P M movie (projectedLatticeBox A movie)
        (Y.owners.disjSum bank) (Sum.elim Y.footprint blank)
        (A.upper movie - (top : ℤ)) top pad coarse radius space)
      (events side width depth margin outerMargin reserveGap : ℕ)
      (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap),
    let base := projectedLatticeBox A movie
    let tag := upperCapEndpointTag M events top
    let n := Fintype.card (MovieEndpointTag M events)
    let e := (Fintype.equivFin (MovieEndpointTag M events)).symm
    let row := movieEndpointRow ∘ e
    let col := movieEndpointColumn ∘ e
    2 * I.card + bank.card ≤ capCount → 0 < side → roomFloor ≤ side → capHeight ≤ top →
    ((Y.owners.disjSum bank).biUnion (fun p => ((Sum.elim Y.footprint blank) p).finsetCells) =
      Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) →
    (∀ p, C.outer (.inl p) = Y.chart.outer p) →
    (∀ (q : ↥Y.owners), (Y.chart.collars q).count = 0 →
      (C.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = 0) →
    (∀ (q : ↥bank), (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) →
    4 * coarse ≤ outerMargin →
    (∀ j, (coarse : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 4 * (pad : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j) →
    (∀ p ∈ Y.owners.disjSum bank, (G.room tag).SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1)) →
    ∃ Z : ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin arrayGap reserveGap n row col,
      Z.machine = G.machine ∧
      0 < Z.ports.count ∧
      (∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room tag)) ∧
      ((Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (arrayGap : ℤ)) ∧
      (∀ p q, q ∈ Z.array.carriers →
        (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) space) ∧
      (∀ p q, q ∈ bank → (Z.ports.footprint p).SeparatedBy (C.outer (.inr q)) 0)

def ActualCapNativeColumnCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (pad : ℕ) (radius : ℤ) (topFloor : ℕ) : Prop :=
    ∀ g0 B0 reserveWidth coarse : ℕ, ∀ space : ℤ, 0 ≤ space →
    ∃ width G L : ℕ, (M : ℕ) ∣ width ∧ g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S),
      topFloor ≤ top → top < g0 → W.expansion = reserveWidth →
      (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
      (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
      finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
      Nonempty (ScheduledMovieRealization.UpperCapCollars W pad coarse width radius space)

def ActualCapLookaheadCompiler (P : Finset (Box 4)) (M : ℕ+) (cutoff : ℕ) : Prop :=
    ∀ g0 B0 pad coarse capWidth regularReach reserveWidth maxWidth recodingHeight bottom top : ℕ,
    ∀ radius space : ℤ, 0 ≤ space →
    ∃ width G L : ℕ, (M : ℕ) ∣ width ∧ g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {kind : ι → DirectionalHoleKind movie}
      {length gap countBound expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S)
      (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      (R : UpperCapRecodingWindow S) (regularGuard : ι → HalfOpenLatticeBox 3),
    W.expansion = reserveWidth → S.recodingHeight = recodingHeight →
    0 < bottom → 0 < top → 0 < g0 → cutoff ≤ top →
    (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    (∀ p ∈ capLookaheadInventory I A B movie R.crossing true, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
      (projectedLatticeBox (B p) movie).IsNestedIn (regularGuard p) ∧
      ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (regularReach : ℤ) ∧
        (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (regularReach : ℤ)) →
    Nonempty (ScheduledMovieRealization.UpperCapLookahead X R regularGuard width
      (max (B0 + 2 * (regularReach + width) + (M : ℕ)) (W.expansion + width + 4 * coarse)))

def ActualCapAttachedChartCompiler (P : Finset (Box 4)) (M : ℕ+) (cutoff : ℕ) : Prop :=
    ∀ {ι κ θ : Type} {movie : Fin 4} {base : HalfOpenLatticeBox 3}
      {I : Finset ι} {F : ι → HalfOpenLatticeBox 3} {start : ℤ} {height pad coarse : ℕ}
      {radius space : ℤ} (X : MixedCapCollars P M movie base I F start height pad coarse radius space)
      {mesh : ℕ+} {phase : Site 3} {bankOwners : Finset κ} {bankObstacle : κ → HalfOpenLatticeBox 3}
      {bankSide bankGap bankMargin : ℕ}
      (L : PreselectedTransverseLanes mesh phase base (Finset.univ : Finset Unit)
        bankOwners bankObstacle bankSide bankGap bankMargin)
      {events side width depth margin outerMargin guard : ℕ} {J : Finset θ} {O : θ → HalfOpenLatticeBox 3}
      (G : SharedMovieEndpointGrid M events base J O side width depth margin outerMargin guard)
      (event : Fin events) (reverse : Bool) (padding : ℕ) (tag : MovieEndpointTag M events),
    let bank := (Finset.univ : Finset (Unit × Fin 3))
    let added := bank.disjSum (Finset.univ : Finset (Fin (M : ℕ)))
    let E := Sum.elim L.box (G.eventRoomEnvelope event reverse padding)
    let large := max cutoff (max pad coarse)
    cutoff ≤ height → 0 ≤ space → 0 < coarse →
    6 * coarse + 1 + 2 * padding ≤ margin → 4 * coarse ≤ outerMargin →
    large ≤ side + 2 * padding → 2 * space ≤ ((side + 2 * padding : ℕ) : ℤ) →
    (M : ℕ) ∣ side → (M : ℕ) ∣ padding →
    large ≤ bankSide → 2 * space ≤ (bankSide : ℤ) → (M : ℕ) ∣ bankSide →
    (∀ j, (large : ℤ) ≤ base.upper j - base.lower j ∧ 2 * space ≤ base.upper j - base.lower j) →
    0 < bankMargin → 4 * coarse ≤ bankMargin → 6 * coarse + 1 ≤ bankGap →
    (∀ p ∈ I, G.machine.SeparatedBy (X.outer p) (6 * (coarse : ℤ) + 1)) →
    (∀ q : Unit × Fin 3, G.machine.SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    (∀ p ∈ I, ∀ q : Unit × Fin 3, (X.outer p).SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    tag.1 ≠ some event →
    ∃ blank : (Unit × Fin 3) ⊕ Fin (M : ℕ) → HalfOpenLatticeBox 3,
    ∃ C : MixedCapCollars P M movie base (I.disjSum added) (Sum.elim F blank) start height pad coarse radius space,
      added.card = 3 + (M : ℕ) ∧
      (I.disjSum added).biUnion (fun p => ((Sum.elim F blank) p).finsetCells) = I.biUnion (fun p => (F p).finsetCells) ∧
      (∀ p, C.outer (.inl p) = X.outer p) ∧
      (∀ q, C.outer (.inr q) = E q) ∧
      (∀ (q : ↥added), (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) ∧
      (∀ p : ↥I, (C.collars ⟨.inl p.val, Finset.inl_mem_disjSum.mpr p.property⟩).count = (X.collars p).count) ∧
      (∀ p ∈ I.disjSum added, (G.room tag).SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1))

def ActualCapStandaloneChartCompiler (P : Finset (Box 4)) (M : ℕ+) (cutoff : ℕ) : Prop :=
    ∀ {ι τ κ : Type} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
      {I : Finset ι} {F : ι → HalfOpenLatticeBox 3} {start : ℤ} {height pad coarse : ℕ}
      {radius space : ℤ} (X : MixedCapCollars P M movie A I F start height pad coarse radius space)
      {mesh : ℕ+} {phase : Site 3} {keys : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
      {side gap margin : ℕ} (L : PreselectedTransverseLanes mesh phase A keys J O side gap margin),
    let bank := keys.product (Finset.univ : Finset (Fin 3))
    let large := max cutoff (max pad coarse)
    cutoff ≤ height → 0 ≤ space →
    large ≤ side → 2 * space ≤ (side : ℤ) →
    (∀ j, (large : ℤ) ≤ A.upper j - A.lower j ∧ 2 * space ≤ A.upper j - A.lower j) →
    (M : ℕ) ∣ side → 0 < margin → 4 * coarse ≤ margin → 6 * coarse + 1 ≤ gap →
    (∀ p ∈ I, ∀ q ∈ bank, (X.outer p).SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    ∃ emptyHole : τ × Fin 3 → HalfOpenLatticeBox 3,
    ∃ Y : MixedCapCollars P M movie A (I.disjSum bank) (Sum.elim F emptyHole) start height pad coarse radius space,
      (I.disjSum bank).biUnion (fun p => ((Sum.elim F emptyHole) p).finsetCells) =
        I.biUnion (fun p => (F p).finsetCells) ∧
      (∀ p, Y.outer (.inl p) = X.outer p) ∧
      (∀ q, Y.outer (.inr q) = L.box q) ∧
      (∀ q (hq : q ∈ bank), (Y.collars ⟨.inr q, Finset.inr_mem_disjSum.mpr hq⟩).count = 0) ∧
      (∀ q : ↥I, (Y.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (X.collars q).count) ∧
      (∀ q ∈ bank, (emptyHole q).finsetCells = ∅)

def ActualCapPositiveParkingCompilerWithFixed (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (minimumPort minimumPhysical C₀ rawBound minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room : ℕ) : Prop :=
    ∀ {ι κ σ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish : ℤ}
      (F : FixedRunParking M movie A I source J obstacle gap margin)
      (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
      (E : F.UnaryParkingConnectors (P := P) C hCount finish minWidth)
      (_residue : Site 3) (active : Finset κ) (physical : Finset (Site 3))
      {scale : ℕ} (held : ArrayBoundary P movie scale)
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let fixedRaw := fixed.biUnion (fun q => (fixedClip q).footprint.finsetCells)
    clearance ≤ margin → sourceGap ≤ gap → I.card + fixed.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, StationaryUnaryRod A (source q) C₀ rawBound clearance) →
    (∀ q ∈ I, let j := (source q).normal
      ((source q).footprint.lower j = A.lower j ∨ (source q).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ u ∈ fixed, StationaryUnaryRod A (fixedClip u) C₀ rawBound clearance) →
    (∀ u ∈ fixed, let j := (fixedClip u).normal
      ((fixedClip u).footprint.lower j = A.lower j ∨ (fixedClip u).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper j - (fixedClip u).footprint.lower j) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint (sourceGap : ℤ)) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ k < C.count, slotNeed ≤ (C.cell k).width) → (M : ℕ) ≤ C.height →
    (∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) →
    (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) (nativeGuard : ℤ)) →
    (active.biUnion fun q => (obstacle q).finsetCells) = physical ∪ held.footprintSupport →
    Disjoint physical held.footprintSupport →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (A.finsetCells \ ((physical ∪ fixedRaw) ∪ held.footprintSupport)) = 0 →
    PositiveArrayStage A.finsetCells held held
      (extrudedRegion movie start C.height (physical ∪ fixedRaw) ∪ E.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish))
      start C.height



def ActualCapEmitterFarCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (aperture pad : ℕ) (guard : ℤ) (capHeight : ℕ) (radius : ℤ) (scale capCount coarse arrayBound portBound arrayGap : ℕ) (space : ℤ) (far roomFloor : ℕ) : Prop :=
    ∀ {ι κ ζ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (T : UpperCapRecodingWindow S)
      {capWidth : ℕ} (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
      (Y : ScheduledMovieRealization.UpperCapLookahead X T regularGuard lookWidth lookReach)
      (bank : Finset ζ) (blank : ζ → HalfOpenLatticeBox 3)
      (C : MixedCapCollars P M movie (projectedLatticeBox A movie)
        (Y.owners.disjSum bank) (Sum.elim Y.footprint blank)
        (A.upper movie - (top : ℤ)) top pad coarse radius space)
      (events side width depth margin outerMargin reserveGap : ℕ)
      (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap),
    let base := projectedLatticeBox A movie
    let tag := upperCapEndpointTag M events top
    let n := Fintype.card (MovieEndpointTag M events)
    let e := (Fintype.equivFin (MovieEndpointTag M events)).symm
    let row := movieEndpointRow ∘ e
    let col := movieEndpointColumn ∘ e
    2 * I.card + bank.card ≤ capCount → 0 < side → roomFloor ≤ side → capHeight ≤ top →
    ((Y.owners.disjSum bank).biUnion (fun p => ((Sum.elim Y.footprint blank) p).finsetCells) =
      Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) →
    (∀ p, C.outer (.inl p) = Y.chart.outer p) →
    (∀ (q : ↥Y.owners), (Y.chart.collars q).count = 0 →
      (C.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = 0) →
    (∀ (q : ↥bank), (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) →
    4 * coarse ≤ outerMargin →
    (∀ j, (coarse : ℤ) ≤ base.upper j - base.lower j) →
    (far ≤ pad ∨ far ≤ outerMargin) →
    (∀ j, 2 * (far : ℤ) + 2 * ((max pad far : ℕ) : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j) →
    (∀ (q : ↥(Y.owners.disjSum bank)) (p : Fin (C.collars q).count), let j := (C.collars q).normal p
      (far : ℤ) ≤ ((C.collars q).box p).lower j - base.lower j ∨
      (far : ℤ) ≤ base.upper j - ((C.collars q).box p).upper j) →
    (∀ p ∈ Y.owners.disjSum bank, (G.room tag).SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1)) →
    ∃ Z : ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin arrayGap reserveGap n row col,
      Z.machine = G.machine ∧
      0 < Z.ports.count ∧
      (∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room tag)) ∧
      ((Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (arrayGap : ℤ)) ∧
      (∀ p q, q ∈ Z.array.carriers →
        (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) space) ∧
      (∀ p q, q ∈ bank → (Z.ports.footprint p).SeparatedBy (C.outer (.inr q)) 0) ∧
      (∀ p, let c := Z.ports.orientedParkingClip p
        (far : ℤ) ≤ c.footprint.lower c.normal - base.lower c.normal ∨
        (far : ℤ) ≤ base.upper c.normal - c.footprint.upper c.normal)


end ContinuousRectangleTilings


