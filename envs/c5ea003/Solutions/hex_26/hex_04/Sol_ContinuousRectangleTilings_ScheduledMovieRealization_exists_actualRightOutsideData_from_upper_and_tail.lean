-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualRightOutsideData_from_upper_and_tail
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:20:51.594167+00:00
-- url     : https://prove2.me/submissions/7a9fc042-a81e-4234-a388-7ceba45d521e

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
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_f8.hex_63.Def_RectangleTilingsActualRightOutsideData
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Theorems.hex_40.hex_27.Thm_ContinuousRectangleTilings_ScheduledDirectionalMovie_actualRightSourceLedger

/-! The complete forward and backward worlds have the same outside
reserves when their opposite-side channel family is added. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

theorem cells_subset_ambientBox
    {M : ℕ+} {movie : Fin 4} (X : StraightMovieBridge M movie) (A : HalfOpenLatticeBox 4)
    (hStart : A.lower movie ≤ X.outgoing.start) (hEnd : X.arrival + (X.arrivalWidth : ℤ) ≤ A.upper movie)
    (hBase : X.outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells) :
    X.cells ⊆ A.finsetCells := by
  intro u hu
  obtain ⟨hl, hh, hb⟩ := (X.mem_cells_iff_interval u).mp hu
  apply (A.mem_finsetCells_iff u).mpr
  intro j
  by_cases hj : j = movie
  · subst j
    exact ⟨hStart.trans hl, hh.trans_le hEnd⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact ((projectedLatticeBox A movie).mem_finsetCells_iff _).mp (hBase hb) k



end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical







end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical







end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Retiming a parked clip preserves its normal interval, while its
actual selected bank box certifies the new transverse clearances. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings





namespace ProjectedArray



namespace OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
  {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {side gap margin ports : ℕ} {P : Finset (Box 4)}
  {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ}
  {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
  (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))

include F in
theorem FixedBankCertificate.collector_retimedGeometry
    {cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (hMargin : rodClearance ≤ margin)
    (G : ∀ p : Key D, OutsidePortGeometry A (originalAt D p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (forward : Bool) (p : Key D) :
    let clip := if forward then (Y p).outgoing else ((Y p).reflect 0).outgoing
    clip.footprint.IsNestedIn (L.box (FixedBankCertificate.familyKey F p, clip.normal)) ∧
      OutsidePortGeometry A clip cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  intro clip
  have hFoot : clip.footprint = (parkedAt D p).outgoing.footprint := by
    change (if forward then (Y p).outgoing else ((Y p).reflect 0).outgoing).footprint =
      (parkedAt D p).outgoing.footprint
    have h := congrArg PeriodicMovieClip.footprint (hOut p)
    cases forward
    · simpa only [Bool.false_eq_true, if_false] using h
    · simpa only [if_true] using h
  have hNormal : clip.normal = (parkedAt D p).outgoing.normal := by
    change (if forward then (Y p).outgoing else ((Y p).reflect 0).outgoing).normal =
      (parkedAt D p).outgoing.normal
    have h := congrArg PeriodicMovieClip.normal (hOut p)
    cases forward
    · simpa only [Bool.false_eq_true, if_false] using h
    · simpa only [if_true] using h
  have hLane : clip.footprint.IsNestedIn (L.box (FixedBankCertificate.familyKey F p, clip.normal)) := by
    rw [hFoot, hNormal]
    exact (F p.1).parked_in_bank p.2
  have hKey : FixedBankCertificate.familyKey F p ∈ I := (F p.1).key_mem p.2
  obtain ⟨shift, hFix, hAxis, hShape⟩ := (F p.1).parked_shape p.2
  refine ⟨hLane, (G p).transport shift hFix (hNormal.trans hAxis) (hFoot.trans hShape) ?_ ?_⟩
  · intro j
    have h := hLane j
    have hBase := L.nested (FixedBankCertificate.familyKey F p, clip.normal) hKey j
    exact ⟨hBase.1.trans h.1, h.2.1, h.2.2.trans hBase.2.2⟩
  · intro j hj
    have h := hLane j
    have hWalls := L.transverse_margin (FixedBankCertificate.familyKey F p, clip.normal) hKey j hj
    have hC := Int.ofNat_le.mpr hMargin
    exact ⟨by have hLo := h.1; have hWall := hWalls.1; omega,
      by have hHi := h.2.2; have hWall := hWalls.2; omega⟩

end OutsideCellBatch

namespace LiteralMoviePorts.OrientedUnaryParkingPlan



end LiteralMoviePorts.OrientedUnaryParkingPlan
end ProjectedArray
end ContinuousRectangleTilings

end

/-! The actual upper prefix and backward suffix supply the complete
physical right-hand input to the central machine. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch StraightMovieBridge
open scoped Classical BigOperators

variable {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M bankMesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {phase : Site 3} {keys : Finset τ} {machine : HalfOpenLatticeBox 3} {side bankGap bankMargin : ℕ}
  (bank : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys
    (bankObstacleKeys I) (W.bankObstacle machine) side bankGap bankMargin)
  {centerStart centerFinish : ℤ} (C : LiteralMovieChronology centerStart centerFinish M)
  {events : ℕ} (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)



include bank C room in
theorem exists_actualRightOutsideData_from_upper_and_tail_p2mProof_62c2ab22a5e8
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {α : Type} [Fintype α] {start : ℤ} (T : LiteralMovieChronology start (-S.outsideStart) M)
    (D : ∀ k : Fin T.count, OutsideCellBatch T movie (projectedLatticeBox A movie).finsetCells k)
    {ports : ℕ} {address : Fin T.count × Fin ports ↪ τ}
    (cert : ∀ k, FixedBankCertificate (P := P) bank address (D k))
    (capKey : α ↪ τ) (capX capY : α → StraightMovieBridge M movie) (capSource : α → Finset (Site 4))
    (hCapKey : ∀ p, capKey p ∈ keys)
    (hSeparateKey : ∀ p q, capKey p ≠ FixedBankCertificate.familyKey cert q)
    (hCapNest : ∀ p, (capY p).outgoing.footprint.IsNestedIn (bank.box (capKey p, (capY p).outgoing.normal)))
    (hCapAway : ∀ p q, q ∈ keys → ∀ j, Disjoint (bank.box (q, j)).finsetCells (capX p).outgoing.footprint.finsetCells)
    (hCapPair : Pairwise fun p q => Disjoint (capX p).cells (capX q).cells)
    (hCapOriginal : ∀ p, finiteRegionCharge P (capY p).outgoing.movieCells = finiteRegionCharge P (capSource p))
    (hCapX : ∀ p, -A.upper movie ≤ (capX p).outgoing.start ∧ (capX p).arrival + ((capX p).arrivalWidth : ℤ) ≤ start)
    (hCapY : ∀ p, -A.upper movie ≤ (capY p).outgoing.start ∧ (capY p).cut ≤ -S.outsideStart ∧
      -S.outsideStart ≤ (capY p).arrival ∧ (capY p).cut ≡ -S.outsideStart [ZMOD (M : ℤ)])
    (hCapInside : ∀ p, (capX p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hCapPositive : ∀ p, FiniteRegionTiling P (capX p).cells ∧ FiniteRegionTiling P (capY p).cells)
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hArrive : ∀ p, -S.outsideStart ≤ (Y p).arrival)
    (hTailPositive : ∀ p, FiniteRegionTiling P (Y p).cells)
    (hStart : -A.upper movie ≤ start) (hFinish : start ≤ -S.outsideStart)
    {scale arrayGap arrayCount sourceCount cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (rightRuns : Finset (Site 4)) (final : ArrayBoundary P movie scale)
    (placement : EndpointArrayPlacement room true arrayGap final)
    (hArrayCount : final.carriers.card ≤ arrayCount) (hSourceCount : Fintype.card (α ⊕ Key D) ≤ sourceCount)
    (hMargin : rodClearance ≤ bankMargin)
    (stock : ∀ p : Key D, OutsidePortGeometry (projectedLatticeBox A movie) (originalAt D p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (capStock : ∀ p, OutsidePortGeometry (projectedLatticeBox A movie) ((capY p).reflect 0).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum) :
    let XR := Sum.elim (fun p => (capX p).reflect 0) (fun p => (originalAt D p).reflect 0)
    let YR := Sum.elim (fun p => (capY p).reflect 0) (fun p => (Y p).reflect 0)
    let world := Finset.univ.biUnion fun p => (XR p).cells ∪ (YR p).cells
    (∀ p, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧ (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width) →
    (∀ p, minimum ≤ (YR p).outgoing.width ∧ (YR p).outgoing.width ≤ rawBound) →
    (∀ p, A.lower movie ≤ (YR p).outgoing.start) →
    world ∩ W.wrappedPhysical = rightRuns →
    (∃ right : ArrayBoundary P movie scale, right.PhaseMatched M final ∧
      PositiveArrayStage (projectedLatticeBox A movie).finsetCells right (ArrayBoundary.empty P movie scale)
        ((W.wrappedPhysical ∪ world) ∩ extrudedRegion movie S.outsideStart S.rightHeight (projectedLatticeBox A movie).finsetCells)
        S.outsideStart S.rightHeight) →
    ∃ data : W.ActualRightOutsideData bank C room (α ⊕ Key D) scale arrayGap arrayCount sourceCount cutoff minimum
      pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum rightRuns,
      (∀ p, data.address (Sum.inl p) = capKey p) ∧
      (∀ p, data.address (Sum.inr p) = FixedBankCertificate.familyKey cert p) := by
  intro XR YR world hTerminal hTerminalWidth hYStart hOwner hStage
  let family := (Finset.univ : Finset α).disjSum (Finset.univ : Finset (Key D))
  have hFamily : family = Finset.univ := by ext p; cases p <;> simp [family]
  let X := Sum.elim capX (originalAt D)
  let Q := Sum.elim capY Y
  let source := Sum.elim (fun p => reflectRegion movie 0 (capSource p))
    (fun p => reflectRegion movie 0 (originalAt D p).outgoing.movieCells)
  let key := Sum.elim capKey (FixedBankCertificate.familyKey cert)
  let address : (α ⊕ Key D) ↪ τ := ⟨key, by
    intro p q h
    rcases p with p | p <;> rcases q with q | q
    · exact congrArg Sum.inl (capKey.injective h)
    · exact (hSeparateKey p q h).elim
    · exact (hSeparateKey q p h.symm).elim
    · exact congrArg Sum.inr ((FixedBankCertificate.familyKey cert).injective h)⟩
  obtain ⟨hLedger, hPair, hTotal⟩ := S.actualRightSourceLedger bank T D cert Finset.univ capKey capX capY capSource
    (fun p _ => hCapKey p) (fun p _ => hSeparateKey p) (fun p _ => hCapNest p) (fun p _ => hCapAway p)
    (fun _ _ _ _ h => hCapPair h) (fun p _ => hCapOriginal p) (fun p _ => hCapX p) (fun p _ => hCapY p)
    (fun p _ => hCapInside p) (fun p _ => hCapPositive p) Y hOut hArrive hTailPositive hStart hFinish hP hM
  have hBank (p : α ⊕ Key D) : let clip := (YR p).outgoing
      clip.footprint.IsNestedIn (bank.box (address p, clip.normal)) ∧
      OutsidePortGeometry (projectedLatticeBox A movie) clip cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
    rcases p with p | p
    · exact ⟨hCapNest p, capStock p⟩
    · exact FixedBankCertificate.collector_retimedGeometry cert hMargin stock Y hOut false p
  have hKey (p : α ⊕ Key D) : address p ∈ keys := by
    rcases p with p | p
    · exact hCapKey p
    · exact (cert p.1).key_mem p.2
  have hAway (p : α ⊕ Key D) (q : τ) (hq : q ∈ keys) (j : Fin 3) :
      Disjoint (bank.box (q, j)).finsetCells (X p).outgoing.footprint.finsetCells := by
    rcases p with p | p
    · exact hCapAway p q hq j
    · exact (cert p.1).original_avoids_bank p.2 q hq j
  have hXBase (p : α ⊕ Key D) : (XR p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells := by
    rcases p with p | p
    · exact hCapInside p
    · exact (cert p.1).original_inside p.2
  have hRawFoot (p : α ⊕ Key D) : (X p).outgoing.footprint = (XR p).outgoing.footprint := by cases p <;> rfl
  have hYBase (p : α ⊕ Key D) : (YR p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells :=
    (hBank p).1.finsetCells_subset.trans (bank.nested (address p, (YR p).outgoing.normal) (hKey p)).finsetCells_subset
  have hXEnd (p : α ⊕ Key D) : (XR p).arrival + ((XR p).arrivalWidth : ℤ) ≤ A.upper movie := by
    have h : -A.upper movie ≤ (X p).outgoing.start := by
      rcases p with p | p
      · exact (hCapX p).1
      · exact ((hStart.trans (T.cell_bounds p.1.isLt).1).trans ((D p.1).original_start p.2))
    have he : XR p = (X p).reflect 0 := by cases p <;> rfl
    rw [he]
    change 0 - (X p).cut + ((X p).outgoing.width : ℤ) ≤ A.upper movie
    unfold StraightMovieBridge.cut
    omega
  have hYEnd (p : α ⊕ Key D) : (YR p).arrival + ((YR p).arrivalWidth : ℤ) ≤ A.upper movie := by
    have h : -A.upper movie ≤ (Q p).outgoing.start := by
      rcases p with p | p
      · exact (hCapY p).1
      · change -A.upper movie ≤ (Y p).outgoing.start
        rw [hOut p]
        exact (hStart.trans (T.cell_bounds p.1.isLt).1).trans ((D p.1).parked_start p.2)
    have he : YR p = (Q p).reflect 0 := by cases p <;> rfl
    rw [he]
    change 0 - (Q p).cut + ((Q p).outgoing.width : ℤ) ≤ A.upper movie
    unfold StraightMovieBridge.cut
    omega
  obtain ⟨right, hPhase, hRight⟩ := hStage
  have hAll (p : α ⊕ Key D) : p ∈ (Finset.univ : Finset α).disjSum (Finset.univ : Finset (Key D)) := by
    change p ∈ family
    rw [hFamily]
    exact Finset.mem_univ p
  have hLow : A.lower movie ≤ S.outsideStart := by
    have h := S.time.within.1
    unfold ScheduledDirectionalMovie.outsideStart
    omega
  refine ⟨{
    right := right
    placement := placement.transfer (ArrayBoundary.phaseMatched_symm hPhase)
    arrayCount_le := by rw [hPhase.1]; exact hArrayCount
    sourceCount_le := hSourceCount
    original := XR
    parked := YR
    address := address
    key_mem := hKey
    parked_in_bank := fun p => (hBank p).1
    parked_geometry := fun p => (hBank p).2
    original_base := hXBase
    late := fun p => ⟨(hLedger p (hAll p)).1, (hLedger p (hAll p)).2.1⟩
    terminal := hTerminal
    terminalWidth := hTerminalWidth
    positive := fun p => ⟨Finset.union_subset ((XR p).cells_subset_ambientBox A
      (hLow.trans (hLedger p (hAll p)).1) (hXEnd p) (hXBase p))
      ((YR p).cells_subset_ambientBox A (hYStart p) (hYEnd p) (hYBase p)), (hLedger p (hAll p)).2.2.1⟩
    internal := fun p => (XR p).disjoint_of_lane_disjoint (YR p)
      ((hRawFoot p) ▸
        (hAway p (address p) (hKey p) (YR p).outgoing.normal).symm.mono_right (hBank p).1.finsetCells_subset)
    pair := fun p q hn => hPair (hAll p) (hAll q) hn
    owned := hOwner
    stage := hRight
    source := source
    sourceCharge := fun p => (hLedger p (hAll p)).2.2.2
    totalCharge := ?_ }, fun _ => rfl, fun _ => rfl⟩
  change finiteRegionCharge P (world ∩ _) = ∑ p, finiteRegionCharge P (source p)
  have hTotal' : finiteRegionCharge P ((family.biUnion fun p => (XR p).cells ∪ (YR p).cells) ∩
      extrudedRegion movie S.outsideStart S.rightHeight (projectedLatticeBox A movie).finsetCells) =
      ∑ p ∈ family, finiteRegionCharge P (source p) := hTotal
  rwa [hFamily] at hTotal'

end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualRightOutsideData_from_upper_and_tail_p2mProof_62c2ab22a5e8 := @ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualRightOutsideData_from_upper_and_tail_p2mProof_62c2ab22a5e8
