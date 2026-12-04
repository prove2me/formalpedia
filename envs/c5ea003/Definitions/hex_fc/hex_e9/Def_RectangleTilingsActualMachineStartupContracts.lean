-- Prove2me | Definitions.hex_fc.hex_e9.Def_RectangleTilingsActualMachineStartupContracts
-- name    : RectangleTilingsActualMachineStartupContracts
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:18:04.017087+00:00
-- url     : https://prove2.me/theorems/fce98801-a40c-54c7-9b10-85a7a07a30b1
-- title:
--   RectangleTilingsActualMachineStartupContracts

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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_d9.hex_22.Def_RectangleTilingsSharedMovieEndpointAdditionalObstacles
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_df.hex_b8.Def_RectangleTilingsOrdinaryStationaryEnclosures
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_81.hex_60.Def_RectangleTilingsActualBankedCenterCatalogue
import Definitions.hex_78.hex_3b.Def_RectangleTilingsMachineCollarArrivalReadback
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_55.hex_e9.Def_RectangleTilingsRealizedRunSourceBatches
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_21.hex_c8.Def_RectangleTilingsExactGuardedArrayMachine
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_52.hex_2d.Def_RectangleTilingsGuardedMachineParkedFaces
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_bb.hex_55.Def_RectangleTilingsBilateralMachineUnaryParking
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips

/-! The actual machine compilers after their respective scalar choices. -/

set_option autoImplicit false
set_option maxHeartbeats 19000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StraightMovieBridge
open ScheduledMovieRealization (bankObstacleKeys)
open scoped Classical

def OwnedMachineCompilerAt (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (C H scale N maxCount exportBound space arrayGap roomFloor : ℕ) (guard : ℤ) : Prop :=
    ∀ {ι κ α β : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top mid gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (L R : ArrayBoundary P movie scale)
      (events : ℕ) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3) (side width depth margin outerMargin reserveGap : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obs side width depth margin outerMargin reserveGap)
      (leftPlace : EndpointArrayPlacement G.room false arrayGap L)
      (rightPlace : EndpointArrayPlacement G.room true arrayGap R)
      (E : Finset α) (bridge : α → StraightMovieBridge M movie)
      (F : Finset β) (original : β → PeriodicMovieClip M movie),
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    let streams := E.biUnion fun p => (bridge p).cells
    let world := W.wrappedPhysical ∪ streams
    (M : ℕ) ∣ mid → H ≤ mid → (M : ℕ) ∣ bottom → L.carriers.card ≤ N → R.carriers.card ≤ N →
    (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L (world ∩ slabL) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale) (world ∩ slabR) S.outsideStart S.rightHeight →
    streams ∩ W.wrappedPhysical = W.runChannels →
    (F.biUnion fun p => (original p).movieCells) = W.runChannels →
    (∀ p ∈ E, (bridge p).outgoing.footprint.finsetCells ⊆ base) →
    (∀ p ∈ F, (original p).footprint.finsetCells ⊆ base) →
    (E : Set α).PairwiseDisjoint (fun p => (bridge p).cells) →
    (F : Set β).PairwiseDisjoint (fun p => (original p).movieCells) →
    0 < width → (M : ℕ) ∣ width → (∀ j, (roomFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j) →
    roomFloor ≤ width → footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ width →
    footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ depth → arrayGap ≤ margin →
    ∃ X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H mid,
      GuardedExactArrayMachineData X C exportBound space maxCount guard ∧
      finiteRegionCharge P (streams ∩ slabL) + finiteRegionCharge P (streams ∩ slabR) +
        finiteRegionCharge P (X.forward ∪ X.backward) = 0

def MachineCollectorFaceCompilerAt (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (minWidth slotNeed transverse slot aperture exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth : ℕ) : Prop :=
    ∀ {κ ν : Type} {ambient : HalfOpenLatticeBox 4}
      {events : ℕ} {I : Finset κ} {old : κ → HalfOpenLatticeBox 3}
      {side width depth insideMargin outsideMargin gridGap scale H middle collar center : ℕ}
      {start : ℤ} {L R : ArrayBoundary P movie scale}
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) I old side width depth
        insideMargin outsideMargin gridGap)
      (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R start H middle)
      (T : MachineRecodingTiming M start H middle collar center)
      (C : LiteralMovieChronology T.left.upper T.right.lower M)
      (J : Finset ν) (obstacle : ν → HalfOpenLatticeBox 3) (trackSpace trackCount : ℕ) (guard : ℤ),
    let base := projectedLatticeBox ambient movie
    let upper := aperture + (M : ℕ)
    let portCount := ((M : ℕ) + 1) * exportBound
    transverse ≤ aperture → upper ≤ sourceBound → 0 < outsideMargin →
    portCount * slot ≤ collar → (M : ℕ) ∣ collar →
    (∀ j, (roomWidth : ℤ) ≤ base.upper j - base.lower j) → J.card ≤ obstacleCount →
    (∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n, (obstacle q).upper j - (obstacle q).lower j ≤ (obstacleBound : ℤ)) →
    GuardedExactArrayMachineData X aperture exportBound trackSpace trackCount guard →
    C.count = 3 * (M : ℕ) → (∀ k < C.count, minWidth + (M : ℕ) ≤ (C.cell k).width) →
    ∃ SL : LiteralMoviePorts M movie (start + (H : ℤ)) upper portCount true X.forward,
    ∃ SR : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) upper portCount false X.backward,
    ∃ plan : BilateralMachineUnaryParking (P := P) T SL SR base J obstacle gap margin minWidth slotNeed,
    ∃ F : MachineCollectorFace (P := P) (minWidth := minWidth) SL C plan.left.parked,
    ∃ D : MachineCollectorFace (P := P) (minWidth := minWidth) SR C plan.right.parked,
      GuardedParkingFace SL X.parts.middleInput aperture trackSpace guard ∧
      GuardedParkingFace SR X.parts.middleInput aperture trackSpace guard ∧
      (∀ p u, u ∈ (F.bridge p).cells → T.left.lower ≤ u movie) ∧
      (∀ p u, u ∈ (D.bridge p).cells → u movie < T.right.upper) ∧
      (0 < SL.count → ∃ short : SL.OrientedUnaryParkingPlan (P := P) base J obstacle T.left
        T.left.upper gap margin minWidth slotNeed,
        short.parking = plan.left ∧
        (∀ p : Fin SL.count, F.original p = short.steps.X ⟨p, Finset.mem_univ _⟩) ∧
        ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < T.left.upper) =
          ((Finset.univ.biUnion fun p => (short.steps.Y p).cells).filter fun u => u movie < T.left.upper)) ∧
      (0 < SR.count → ∃ short : SR.OrientedUnaryParkingPlan (P := P) base J obstacle (T.right.movieOriented false)
        (T.right.movieOriented false).upper gap margin minWidth slotNeed,
        short.parking = plan.right ∧
        (∀ p : Fin SR.count, D.original p = (short.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
        ((Finset.univ.biUnion fun p => (D.bridge p).cells).filter fun u => T.right.lower ≤ u movie) =
          ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (short.steps.Y p).cells)).filter
            fun u => T.right.lower ≤ u movie))

def RegisteredMachineCollarCompilerAt (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (minimumPort minimumPhysical C rawBound minWidth pad clearance separation : ℕ)
    (need : Fin 3 → ℕ) (fine : ℕ+) (scale physicalBound nativeCount sourceCount trackCount roomGap roomFloor : ℕ)
    (guard width height srcGap : ℤ) : Prop :=
    ∀ {ι κ τ α β : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top H middle gap countBound maxWidth expansion oldA K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
        gap countBound maxWidth expansion oldA K}
      (W : ScheduledMovieRealization S)
      {events : ℕ} {Q : Finset κ} {oldRegistry : κ → HalfOpenLatticeBox 3}
      {side gridWidth gridDepth insideMargin outsideMargin gridGuard : ℕ}
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) Q oldRegistry
        side gridWidth gridDepth insideMargin outsideMargin gridGuard)
      {L R : ArrayBoundary P movie scale}
      (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H middle)
      {collar center : ℕ} (T : MachineRecodingTiming M S.time.lo H middle collar center)
      (clock : LiteralMovieChronology T.left.upper T.right.lower M)
      (JL : Finset α) (YL : α → StraightMovieBridge M movie)
      (JR : Finset β) (YR : β → StraightMovieBridge M movie)
      {bankMesh : ℕ+} {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
      (bank : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys
        (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
      (key : α ⊕ β ↪ τ)
      {lw rw lb rb parkGap parkMargin slotNeed : ℕ}
      (SL : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
      (SR : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
      (plan : BilateralMachineUnaryParking (P := P) T SL SR (projectedLatticeBox A movie)
        ((bankObstacleKeys I).disjSum (JL.disjSum JR))
        (Sum.elim (W.bankObstacle G.machine) (fun p => (continuingLaneClip YL YR p).footprint))
        parkGap parkMargin minWidth slotNeed)
      (F : MachineCollectorFace (P := P) (minWidth := minWidth) SL clock plan.left.parked)
      (D : MachineCollectorFace (P := P) (minWidth := minWidth) SR clock plan.right.parked)
      (residue : Site 3) (g0 B0 Gclose sourceWidth exportBound trackSpace : ℕ) (portGuard : ℤ),
    let base := projectedLatticeBox A movie
    let U := X.parts.middleInput
    let rooms := bankObstacleKeys I
    let outside := JL.disjSum JR
    let lanes := continuingLaneClip YL YR
    let registry := rooms.disjSum outside
    let obs := Sum.elim (W.bankObstacle G.machine) (fun p => (lanes p).footprint)
    let physical := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let parkedL := JL.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let parkedR := JR.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    (0 < SL.count → ∃ q : SL.OrientedUnaryParkingPlan (P := P) base registry obs T.left T.left.upper
      parkGap parkMargin minWidth slotNeed,
      (∀ p, F.original p = q.steps.X ⟨p, Finset.mem_univ _⟩) ∧
      ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < T.left.upper) =
        ((Finset.univ.biUnion fun p => (q.steps.Y p).cells).filter fun u => u movie < T.left.upper)) →
    (0 < SR.count → ∃ q : SR.OrientedUnaryParkingPlan (P := P) base registry obs (T.right.movieOriented false)
      (T.right.movieOriented false).upper parkGap parkMargin minWidth slotNeed,
      (∀ p, D.original p = (q.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
      ((Finset.univ.biUnion fun p => (D.bridge p).cells).filter fun u => T.right.lower ≤ u movie) =
        ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (q.steps.Y p).cells)).filter fun u => T.right.lower ≤ u movie)) →
    (M : ℕ) ∣ collar → (M : ℕ) ≤ collar →
    0 < H + middle + H →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 Gclose (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard →
    GuardedParkingFace SL U sourceWidth trackSpace portGuard → GuardedParkingFace SR U sourceWidth trackSpace portGuard →
    roomGap ≤ trackSpace → (∀ j, (roomFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j) →
    max guard (clearance : ℤ) ≤ (outsideMargin : ℤ) →
    (∀ p ∈ S.time.active, G.machine.SeparatedBy (projectedLatticeBox (B p) movie) srcGap) →
    srcGap ≤ (trackSpace : ℤ) → srcGap ≤ (bankGap : ℤ) → (separation : ℤ) ≤ portGuard → guard ≤ (Gclose : ℤ) →
    minimumPhysical ≤ g0 → minimumPhysical ≤ scale → B0 ≤ physicalBound →
    scale * (M : ℕ) ≤ physicalBound → S.time.active.card + trackCount ≤ nativeCount →
    max C minimumPort ≤ sourceWidth → lw ≤ rawBound → rw ≤ rawBound →
    clearance ≤ parkMargin → srcGap ≤ (parkGap : ℤ) → SL.count + JL.card ≤ sourceCount → SR.count + JR.card ≤ sourceCount →
    (∀ p ∈ outside, key p ∈ keys) →
    (∀ p ∈ outside, (lanes p).footprint.IsNestedIn (bank.box (key p, (lanes p).normal))) →
    (∀ p ∈ outside, StationaryUnaryRod base (lanes p) C rawBound clearance) →
    (∀ p ∈ outside, let n := (lanes p).normal
      ((lanes p).footprint.lower n = base.lower n ∨ (lanes p).footprint.upper n = base.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (lanes p).footprint.upper n - (lanes p).footprint.lower n) →
    (∀ j, need j ≤ slotNeed) →
    (∀ j, height + 2 * ((pad : ℤ) + (M : ℤ)) ≤ base.upper j - base.lower j) →
    (∀ j, max width (fine : ℤ) ≤ base.upper j - base.lower j) →
    physical ∪ parkedL ⊆ base.finsetCells \ G.machine.finsetCells →
    physical ∪ parkedR ⊆ base.finsetCells \ G.machine.finsetCells →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedL) ∪ G.machine.finsetCells)) →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedR) ∪ G.machine.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width (base.finsetCells \ U.footprintSupport) \
      (extrudedRegion movie T.left.lower T.left.width (physical ∪ parkedL) ∪
        Finset.univ.biUnion (fun p => (F.original p).cells ∪ (F.bridge p).cells))) ∧
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width (base.finsetCells \ U.footprintSupport) \
      (extrudedRegion movie T.right.lower T.right.width (physical ∪ parkedR) ∪
        Finset.univ.biUnion (fun p => (D.original p).cells ∪ (D.bridge p).cells)))

def BankedMachineExteriorCompilerAt (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (minimum laneCount oldCount oldBound fat clearance : ℕ) : Prop :=
    ∀ {ι κ τ α β : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (g0 Gclose : ℕ)
      (J : Finset κ) (O : κ → HalfOpenLatticeBox 3)
      (events side width depth margin outer guard : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J O side width depth margin outer guard)
      (EL : Finset α) (YL : α → StraightMovieBridge M movie)
      (ER : Finset β) (YR : β → StraightMovieBridge M movie)
      {bankMesh : ℕ+} {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
      (bank : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys
        (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
      (key : α ⊕ β ↪ τ) (mesh reach bound : ℕ)
      {cutoff sourceMinimum pad rawBound portBound sourceGuard : ℕ},
    let base := projectedLatticeBox A movie
    let old := fun p => projectedLatticeBox (B p) movie
    let physical := S.time.active.biUnion (fun p => (old p).finsetCells)
    let parkedL := EL.biUnion (fun p => (YL p).outgoing.footprint.finsetCells)
    let parkedR := ER.biUnion (fun p => (YR p).outgoing.footprint.finsetCells)
    let grow := max (4 * mesh) (reach + 2 * mesh)
    0 < length → I.card ≤ oldCount → EL.card ≤ laneCount → ER.card ≤ laneCount →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 oldBound Gclose (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    minimum ≤ g0 → clearance ≤ Gclose → 8 * mesh + 1 ≤ Gclose →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach → fat ≤ reach →
    2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, (2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ)) ≤ base.upper j - base.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < base.upper j - base.lower j) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < base.upper j - base.lower j) →
    minimum ≤ width → minimum ≤ depth → 4 * mesh ≤ outer →
    ((M : ℕ) + 1) * width ≤ bound → depth ≤ bound →
    2 * grow + 1 ≤ guard → 4 * mesh + grow + 1 ≤ guard → guard ≤ bankGap → 4 * mesh ≤ bankMargin →
    (∀ p ∈ S.time.active, ∃ q ∈ J, O q = old p) →
    (∀ p ∈ EL.disjSum ER, key p ∈ keys) →
    (∀ p ∈ EL.disjSum ER, (continuingLaneClip YL YR p).footprint.IsNestedIn
      (bank.box (key p, (continuingLaneClip YL YR p).normal))) →
    CollectorSpatialCatalogue M movie base (EL.disjSum ER) (continuingLaneClip YL YR)
      (bankObstacleKeys I) (W.bankObstacle G.machine) cutoff sourceMinimum pad rawBound portBound sourceGuard →
    minimum ≤ max cutoff sourceMinimum → min rawBound portBound ≤ bound →
    minimum ≤ sourceGuard → minimum ≤ max cutoff (pad + (M : ℕ)) →
    (∀ p ∈ EL.disjSum ER, let c := continuingLaneClip YL YR p
      (minimum : ℤ) ≤ c.footprint.upper c.normal - c.footprint.lower c.normal) →
    (physical ∪ parkedL) ⊆ base.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedL) ∪ G.machine.finsetCells)) ∧
    (physical ∪ parkedR) ⊆ base.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedR) ∪ G.machine.finsetCells))

end ContinuousRectangleTilings


