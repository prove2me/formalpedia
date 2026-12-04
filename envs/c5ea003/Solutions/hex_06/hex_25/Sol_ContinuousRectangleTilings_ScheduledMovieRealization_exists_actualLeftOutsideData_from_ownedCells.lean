-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualLeftOutsideData_from_ownedCells
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:20:16.996881+00:00
-- url     : https://prove2.me/submissions/7a9de05d-22f6-444e-80ac-1beff17aa1bb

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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_38.hex_7d.Def_RectangleTilingsCausalOutsideCollectorRetiming
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_d0.hex_11.Def_RectangleTilingsActualForwardEventChronology
import Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
import Definitions.hex_cb.hex_3e.Def_RectangleTilingsScheduledCapWrapReadback
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_94.hex_ad.Def_RectangleTilingsUnaryPhaseForeignRegistry
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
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
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_8d.hex_39.Def_RectangleTilingsCollectorMachineSourceInterleave
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_43.hex_80.Def_RectangleTilingsCausalOrdinaryOwnership
import Definitions.hex_a9.hex_7d.Def_RectangleTilingsCausalOutsideBank
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_4b.hex_d6.Def_RectangleTilingsReflectedRegionCharge
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_d0.hex_b8.Def_RectangleTilingsOrdinaryBankPhysicalAvoidance
import Definitions.hex_b0.hex_f6.Def_RectangleTilingsActualLeftOutsideData
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_cc.hex_bc.Def_RectangleTilingsCausalEndpointArrayPlacement
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals

/-! Compose a finite chronological movie with literal array boundaries. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary

theorem shiftHeight_zero (A : ArrayBoundary P movie scale) : A.shiftHeight 0 = A := by
  cases A
  simp [shiftHeight]

theorem PhaseMatched.shiftHeight_left {M H : ℕ} {A B : ArrayBoundary P movie scale}
    (h : PhaseMatched M A B) (hH : M ∣ H) : PhaseMatched M (A.shiftHeight H) B := by
  refine ⟨h.1, fun p hp => ?_⟩
  have h0 : Nat.ModEq M H 0 := (Nat.modEq_zero_iff_dvd).mpr hH
  simpa only [ArrayBoundary.shiftHeight, zero_add] using h0.add (h.2 p hp)

end ArrayBoundary

namespace PositiveArrayStage

/-- Each internal join is filled by the literal original arrays. The
external boundary and each stage's actual reserve are retained. -/
theorem concat_periodic (M : ℕ) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M)
    (cuts : ℕ → ℤ) (height : ℕ → ℕ)
    (input output : ℕ → ArrayBoundary P movie scale) (keep : ℕ → Finset (Site 4))
    (n : ℕ)
    (hStage : ∀ k ≤ n, PositiveArrayStage base (input k) (output k) (keep k) (cuts k) (height k))
    (hPeriod : ∀ k ≤ n, M ∣ height k)
    (hCuts : ∀ k < n, cuts (k + 1) = cuts k + (height k : ℤ))
    (hPhase : ∀ k < n, ArrayBoundary.PhaseMatched M (output k) (input (k + 1))) :
    let elapsed := (Finset.range n).sum height
    let total := (Finset.range (n + 1)).sum height
    let reserved := (Finset.range (n + 1)).biUnion keep
    cuts n = cuts 0 + (elapsed : ℤ) ∧
      PositiveArrayStage base (input 0) ((output n).shiftHeight elapsed) reserved (cuts 0) total := by
  classical
  induction n with
  | zero =>
    simpa [ArrayBoundary.shiftHeight_zero] using And.intro (rfl : cuts 0 = cuts 0) (hStage 0 le_rfl)
  | succ n ih =>
    obtain ⟨hc, hInitial⟩ := ih (fun k hk => hStage k (hk.trans (Nat.le_succ _)))
      (fun k hk => hPeriod k (hk.trans (Nat.le_succ _)))
      (fun k hk => hCuts k (hk.trans (Nat.lt_succ_self _)))
      (fun k hk => hPhase k (hk.trans (Nat.lt_succ_self _)))
    let H := (Finset.range (n + 1)).sum height
    have hEnd : cuts (n + 1) = cuts 0 + (H : ℤ) := by
      change cuts n = cuts 0 + (((Finset.range n).sum height : ℕ) : ℤ) at hc
      rw [hCuts n (Nat.lt_succ_self n), hc]
      simp only [H, Finset.sum_range_succ, Nat.cast_add, add_assoc]
    have hH : M ∣ H := by
      apply Finset.dvd_sum
      intro k hk
      exact hPeriod k ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans (Nat.le_succ n))
    have hPrev : M ∣ (Finset.range n).sum height := by
      apply Finset.dvd_sum
      intro k hk
      exact hPeriod k ((Nat.le_of_lt (Finset.mem_range.mp hk)).trans (Nat.le_succ n))
    have hNext := hStage (n + 1) le_rfl
    rw [hEnd] at hNext
    have hJoined := hInitial.append hNext hM hH ((hPhase n (Nat.lt_succ_self n)).shiftHeight_left hPrev)
    refine ⟨hEnd, ?_⟩
    have hKeep : (Finset.range (n + 1 + 1)).biUnion keep =
        (Finset.range (n + 1)).biUnion keep ∪ keep (n + 1) := by
      rw [Finset.range_add_one, Finset.biUnion_insert]
      exact Finset.union_comm _ _
    simpa only [hKeep, Finset.sum_range_succ, H] using hJoined



end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-!
# Literal chronological cells of the actual movie cut grid

Increasing actual cut levels give a bounded finite chronology. Every
reserved event or collector interval is retained whole, and every cell
has its literal periodic height and adjacent physical endpoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)











theorem cell_next {k : ℕ} (hk : k + 1 < C.count) : (C.cell k).upper = (C.cell (k + 1)).lower := by
  rw [C.cell_upper (by omega), C.cell_lower hk]









theorem exists_cell {z : ℤ} (hz : start ≤ z) (hz' : z < finish) :
    ∃ k < C.count, (C.cell k).lower ≤ z ∧ z < (C.cell k).upper := by
  have h : ∀ n ≤ C.count, z < C.cut n → ∃ k < n, C.cut k ≤ z ∧ z < C.cut (k + 1) := by
    intro n
    induction n with
    | zero => intro _ hn; rw [C.origin] at hn; omega
    | succ n ih =>
      intro hn hnz
      by_cases hprev : z < C.cut n
      · obtain ⟨k, hk, hl, hu⟩ := ih (by omega) hprev
        exact ⟨k, by omega, hl, hu⟩
      · exact ⟨n, by omega, by omega, hnz⟩
  obtain ⟨k, hk, hl, hu⟩ := h C.count le_rfl (by simpa only [C.final] using hz')
  exact ⟨k, hk, by simpa only [C.cell_lower hk, C.cell_upper hk] using And.intro hl hu⟩

/-- Literal cell slabs cover the whole middle, including a zero-length
middle with no cells. -/
theorem slab_biUnion (movie : Fin 4) (base : Finset (Site 3)) :
    (Finset.range C.count).biUnion (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base) =
      extrudedRegion movie start ((Finset.range C.count).sum (fun k => (C.cell k).width)) base := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_extrudedRegion]
  constructor
  · rintro ⟨k, hk, hl, hu, hb⟩
    have hw := (C.cell k).width_cast
    have hB := C.cell_bounds hk
    have ht := C.total_width
    exact ⟨by omega, by omega, hb⟩
  · rintro ⟨hl, hu, hb⟩
    have ht := C.total_width
    obtain ⟨k, hk, hkl, hku⟩ := C.exists_cell hl (by omega)
    refine ⟨k, hk, hkl, ?_, hb⟩
    have hw := (C.cell k).width_cast
    omega

/-- Clipping each physical reserve to each stage gives precisely its
original restriction to the whole middle slab. -/
theorem physicalReserve_biUnion (movie : Fin 4) (base : Finset (Site 3))
    (physical : Finset (Site 4)) :
    (Finset.range C.count).biUnion (fun k => physical ∩
      extrudedRegion movie (C.cell k).lower (C.cell k).width base) =
      physical ∩ extrudedRegion movie start ((Finset.range C.count).sum (fun k => (C.cell k).width)) base := by
  rw [← C.slab_biUnion movie base]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  aesop

end LiteralMovieChronology







end ContinuousRectangleTilings

end

/-! The exact two outside stages determine the central array charge
comparison even while the complete run reserves are still omitted. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)







theorem leftHeight_end : A.lower movie + (S.leftHeight : ℤ) = S.time.lo := by
  have h := S.time.within.1
  unfold leftHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega









end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! Exact footprints inside the slabs traversed by a positive movie bridge. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4}



/-- Every fully traversed stage sees the exact same stationary footprint. -/
theorem through_readback (X : StraightMovieBridge M movie) (start : ℤ) (height : ℕ)
    (hLo : X.cut ≤ start) (hHi : start + (height : ℤ) ≤ X.arrival) :
    X.cells.filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)) =
      extrudedRegion movie start height X.outgoing.footprint.finsetCells := by
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨_, _, hSpace⟩, hlo, hhi⟩
    exact ⟨hlo, hhi, hSpace⟩
  · rintro ⟨hlo, hhi, hSpace⟩
    refine ⟨⟨?_, ?_, hSpace⟩, hlo, hhi⟩
    · unfold cut at hLo
      omega
    · omega









end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Periodic stationary waits add no true charge to the real outside
reserve. The only retained charge is the original birth-output charge. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.OnlineParkedLedger

open scoped BigOperators Classical

theorem bridge_outside_readback {M : ℕ+} {movie : Fin 4} (X : StraightMovieBridge M movie)
    (start finish : ℤ) (hStart : start ≤ X.outgoing.start) (hEnd : X.cut ≤ finish)
    (hArrival : finish ≤ X.arrival) :
    X.cells.filter (fun u => start ≤ u movie ∧ u movie < finish) =
      X.outgoing.movieCells ∪ extrudedRegion movie X.cut (finish - X.cut).toNat X.outgoing.footprint.finsetCells := by
  have hWidth : ((finish - X.cut).toNat : ℤ) = finish - X.cut := Int.toNat_of_nonneg (sub_nonneg.mpr hEnd)
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, Finset.mem_union,
    PeriodicMovieClip.movieCells, mem_extrudedRegion, hWidth]
  constructor
  · rintro ⟨⟨hl, hu, hs⟩, hwl, hwu⟩
    by_cases h : u movie < X.cut
    · exact Or.inl ⟨hl, h, hs⟩
    · exact Or.inr ⟨by omega, by omega, hs⟩
  · rintro (⟨hl, hu, hs⟩ | ⟨hl, hu, hs⟩)
    · change u movie < X.cut at hu
      exact ⟨⟨hl, by omega, hs⟩, hStart.trans hl, by omega⟩
    · have hCut : X.outgoing.start + (X.outgoing.width : ℤ) = X.cut := rfl
      exact ⟨⟨by omega, by omega, hs⟩, by omega, by omega⟩

theorem bridge_outside_trueCharge {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (X : StraightMovieBridge M movie) (start finish : ℤ)
    (hStart : start ≤ X.outgoing.start) (hEnd : X.cut ≤ finish) (hArrival : finish ≤ X.arrival)
    (hPhase : X.cut ≡ finish [ZMOD (M : ℤ)]) :
    finiteRegionCharge P (X.cells.filter (fun u => start ≤ u movie ∧ u movie < finish)) =
      finiteRegionCharge P X.outgoing.movieCells := by
  rw [bridge_outside_readback X start finish hStart hEnd hArrival]
  have hPeriod : (M : ℕ) ∣ (finish - X.cut).toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hEnd)]
    exact Int.modEq_iff_dvd.mp hPhase
  have hd : Disjoint X.outgoing.movieCells
      (extrudedRegion movie X.cut (finish - X.cut).toNat X.outgoing.footprint.finsetCells) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hu := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hv := (mem_extrudedRegion _ _ _ _ _).mp hv
    have ht : u movie < X.cut := hu.2.1
    omega
  rw [finiteRegionCharge_union _ _ _ hd,
    X.outgoing.periodic_extrusion_charge_zero hP hM X.cut _ hPeriod, add_zero]

variable {ι : Type} [Fintype ι] {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    (C : LiteralMovieChronology start finish M) (birth : ι → Fin C.count)
    (X : ι → StraightMovieBridge M movie)



end ContinuousRectangleTilings.OnlineParkedLedger

end

/-! Original source connectors occupy their event and parking window.
Parked connectors continue until their own collector slot. Window
order and the actual old-lane protection give disjoint positive
restoration of all the connectors on one side of the collector. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

variable {ι β : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem disjoint_of_ordered_times (X Y : StraightMovieBridge M movie)
    (hTime : X.arrival + (X.arrivalWidth : ℤ) ≤ Y.outgoing.start) :
    Disjoint X.cells Y.cells := by
  apply Finset.disjoint_left.mpr
  intro u hX hY
  have hx := (X.movieCells_mem u).mp hX
  have hy := (Y.movieCells_mem u).mp hY
  exact (not_lt_of_ge (hTime.trans hy.1)) hx.2.1



end ContinuousRectangleTilings.StraightMovieBridge

end

/-! The exact reserve of the online movie is read from the original
and parked bridges. A prior batch contributes its complete stationary
columns, and the current batch contributes its literal local reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

variable {ι : Type} {M : ℕ+} {movie : Fin 4} {start finish : ℤ}

theorem filter_time_empty_before (X : StraightMovieBridge M movie) (lo hi : ℤ)
    (h : hi ≤ X.outgoing.start) :
    X.cells.filter (fun u => lo ≤ u movie ∧ u movie < hi) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hx, _, ht⟩ := Finset.mem_filter.mp hu
  exact (not_lt_of_ge (h.trans ((X.movieCells_mem u).mp hx).1)) ht

theorem filter_time_empty_after (X : StraightMovieBridge M movie) (lo hi : ℤ)
    (h : X.arrival + (X.arrivalWidth : ℤ) ≤ lo) :
    X.cells.filter (fun u => lo ≤ u movie ∧ u movie < hi) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hx, ht, _⟩ := Finset.mem_filter.mp hu
  exact (not_lt_of_ge (h.trans ht)) ((X.movieCells_mem u).mp hx).2.1

variable (C : LiteralMovieChronology start finish M)

private theorem separated_cells {i j : ℕ} (hij : i < j) (hj : j < C.count) :
    (C.cell i).upper ≤ (C.cell j).lower := by
  rw [C.cell_upper (hij.trans hj), C.cell_lower hj]
  exact C.cut_mono hij hj.le

theorem online_parkedChain_cell_readback
    (I : Finset ι) (born : ι → Fin C.count) (X Y : ι → StraightMovieBridge M movie)
    (hInput : ∀ p ∈ I,
      (C.cell (born p).val).lower ≤ (X p).outgoing.start ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ (C.cell (born p).val).upper)
    (hPark : ∀ p ∈ I,
      (C.cell (born p).val).lower ≤ (Y p).outgoing.start ∧
      (Y p).cut ≤ (C.cell (born p).val).upper ∧ finish ≤ (Y p).arrival)
    (k : ℕ) (hk : k < C.count) :
    let W := C.cell k
    let across := fun u : Site 4 => W.lower ≤ u movie ∧ u movie < W.upper
    let prior := I.filter fun p => (born p).val < k
    let current := I.filter fun p => (born p).val = k
    ((I.biUnion fun p => (X p).cells ∪ (Y p).cells).filter across) =
      extrudedRegion movie W.lower W.width (prior.biUnion fun p => (Y p).outgoing.footprint.finsetCells) ∪
        current.biUnion (fun p => ((X p).cells ∪ (Y p).cells).filter across) := by
  intro W across prior current
  have hEnd : W.lower + (W.width : ℤ) = W.upper := by
    have h := W.width_cast
    omega
  have oldRead (p : ι) (hp : p ∈ I) (h : (born p).val < k) :
      ((X p).cells ∪ (Y p).cells).filter across =
        extrudedRegion movie W.lower W.width (Y p).outgoing.footprint.finsetCells := by
    have hSep : (C.cell (born p).val).upper ≤ W.lower := separated_cells C h hk
    have hX := (X p).filter_time_empty_after W.lower W.upper ((hInput p hp).2.trans hSep)
    have hY := (Y p).through_readback W.lower W.width ((hPark p hp).2.1.trans hSep)
      (hEnd.symm ▸ (C.cell_bounds hk).2.trans (hPark p hp).2.2)
    rw [hEnd] at hY
    exact (Finset.filter_union _ _ _).trans (by rw [hX, Finset.empty_union, hY])
  have laterRead (p : ι) (hp : p ∈ I) (h : k < (born p).val) :
      ((X p).cells ∪ (Y p).cells).filter across = ∅ := by
    have hSep : W.upper ≤ (C.cell (born p).val).lower :=
      separated_cells C h (born p).isLt
    have hX := (X p).filter_time_empty_before W.lower W.upper (hSep.trans (hInput p hp).1)
    have hY := (Y p).filter_time_empty_before W.lower W.upper (hSep.trans (hPark p hp).1)
    exact (Finset.filter_union _ _ _).trans (by rw [hX, hY, Finset.empty_union])
  rw [Finset.filter_biUnion, extrudedRegion_biUnion]
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion, prior, current, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hCell, hAcross⟩
    have hAll : u ∈ ((X p).cells ∪ (Y p).cells).filter across :=
      Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hCell, hAcross⟩
    rcases lt_trichotomy (born p).val k with h | h | h
    · rw [oldRead p hp h] at hAll
      exact Or.inl ⟨p, ⟨hp, h⟩, hAll⟩
    · exact Or.inr ⟨p, ⟨hp, h⟩, ⟨hCell, hAcross⟩⟩
    · rw [laterRead p hp h] at hAll
      exact (Finset.notMem_empty u hAll).elim
  · rintro (⟨p, ⟨hp, h⟩, hu⟩ | ⟨p, ⟨hp, _⟩, hu, htime⟩)
    · have hAll : u ∈ ((X p).cells ∪ (Y p).cells).filter across := by
        rw [oldRead p hp h]
        exact hu
      obtain ⟨hCell, htime⟩ := Finset.mem_filter.mp hAll
      exact ⟨p, hp, Finset.mem_union.mp hCell, htime⟩
    · exact ⟨p, hp, hu, htime⟩

end ContinuousRectangleTilings.StraightMovieBridge

end

/-! The actual first outside cut is the first original core or the
literal collector.  A positive gap before it has no complete run
wrappers, including in the lower cap, and has one exact stationary
physical inventory all the way from the ambient lower face.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)



theorem initialOutsideCut_le_collector : S.initialOutsideCut ≤ S.time.lo :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)



theorem initialOutsideCut_bounds :
    A.lower movie + (bottom : ℤ) ≤ S.initialOutsideCut ∧ S.initialOutsideCut ≤ A.upper movie - (top : ℤ) := by
  constructor
  · apply Finset.le_min'
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact S.time.within.1
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
      exact (S.band_bounds c hc).1
  · exact S.initialOutsideCut_le_collector.trans (by have h := S.time.within.2; omega)

theorem initialOutsideCut_phase : S.initialOutsideCut ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
  have hm := Finset.min'_mem (insert S.time.lo (S.clusters.image fun c => (S.band c).lower)) (by simp)
  change S.initialOutsideCut ∈ insert S.time.lo (S.clusters.image fun c => (S.band c).lower) at hm
  rcases Finset.mem_insert.mp hm with h | hm
  · rw [h]
    exact S.time.lower_phase
  · obtain ⟨c, hc, h⟩ := Finset.mem_image.mp hm
    rw [← h]
    exact (S.event_phases c hc).1



theorem initialOutsideWidth_cast : (S.initialOutsideWidth : ℤ) =
    S.initialOutsideCut - (A.lower movie + (bottom : ℤ)) :=
  Int.toNat_of_nonneg (sub_nonneg.mpr S.initialOutsideCut_bounds.1)

theorem initialOutsideWidth_dvd : (M : ℕ) ∣ S.initialOutsideWidth := by
  apply Int.natCast_dvd_natCast.mp
  rw [S.initialOutsideWidth_cast]
  exact Int.modEq_iff_dvd.mp S.initialOutsideCut_phase.symm







end ScheduledDirectionalMovie

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)



end ScheduledMovieRealization

end ContinuousRectangleTilings

end

/-! Chronological assembly of literal batches chosen during construction.
Previous batches occupy only their parked columns and later batches do
not enter the present slab. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical BigOperators

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  (C : LiteralMovieChronology start finish M)



namespace OutsideCellBatch

variable {C} {base : Finset (Site 3)}



variable (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)























theorem fullWorld_cell (physical : Finset (Site 4)) (k : ℕ) (hk : k < C.count) :
    fullWorld D physical ∩ slit (base := base) (C := C) (movie := movie) k =
      localWorld D physical k ∩ slit (base := base) (C := C) (movie := movie) k := by
  classical
  let W := C.cell k
  let across := fun u : Site 4 => W.lower ≤ u movie ∧ u movie < W.upper
  let all := (Finset.univ : Finset (Key D)).biUnion
    (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells)
  have hFilter : all.filter across =
      extrudedRegion movie W.lower W.width (priorFootprint D k) ∪ (bornRegion D k).filter across := by
    have hRead := StraightMovieBridge.online_parkedChain_cell_readback C Finset.univ
      (fun p : Key D => p.1) (originalAt D) (parkedAt D)
      (fun p _ => ⟨(D p.1).original_start p.2, (D p.1).original_end p.2⟩)
      (fun p _ => ⟨(D p.1).parked_start p.2, (D p.1).parked_cut p.2, (D p.1).parked_end p.2⟩)
      k hk
    simpa only [all, across, W, priorFootprint_keys, bornRegion, Finset.filter_biUnion] using hRead
  ext u
  simp only [Finset.mem_inter]
  let slab := slit (base := base) (C := C) (movie := movie) k
  change (u ∈ physical ∪ all ∧ u ∈ slab) ↔ (u ∈ localWorld D physical k ∧ u ∈ slab)
  by_cases hu : u ∈ slab
  · have hW : W.lower + (W.width : ℤ) = W.upper := by have h := W.width_cast; omega
    have hU := (mem_extrudedRegion movie W.lower W.width base u).mp hu
    have ht : across u := ⟨hU.1, hW ▸ hU.2.1⟩
    have read := (Finset.mem_filter (s := all) (p := across) (a := u)).symm
    rw [hFilter] at read
    simp only [Finset.mem_union, Finset.mem_filter, ht, and_true] at read
    simp only [hu, and_true, Finset.mem_union, localWorld, W, read]
  · simp only [hu, and_false]

theorem bornRegion_eq (k : Fin C.count) :
    bornRegion D k.val = Finset.univ.biUnion
      (fun p : Fin (D k).count => ((D k).original p).cells ∪ ((D k).parked p).cells) := by
  classical
  ext u
  simp only [bornRegion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, p⟩, hj, hp⟩
    have e : j = k := Fin.ext hj
    subst j
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨⟨k, p⟩, rfl, hp⟩



/-- All slab certificates use only the current birth and the earlier
parked footprints. Placement in the full world follows from their timing. -/
theorem positiveStage {P : Finset (Box 4)} {scale : ℕ}
    (physical : Finset (Site 4)) (state : ℕ → ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hCount : 0 < C.count)
    (hStep : ∀ k : Fin C.count, ∃ input output : ArrayBoundary P movie scale,
      input.PhaseMatched M (state k.val) ∧ output.PhaseMatched M (state (k.val + 1)) ∧
      PositiveArrayStage base input output
        (localWorld D physical k.val ∩ slit (base := base) (C := C) (movie := movie) k.val)
        (C.cell k.val).lower (C.cell k.val).width) :
    ∃ input output : ArrayBoundary P movie scale,
      input.PhaseMatched M (state 0) ∧ output.PhaseMatched M (state C.count) ∧
      PositiveArrayStage base input output
        (fullWorld D physical ∩ extrudedRegion movie start C.height base) start C.height := by
  classical
  let reserve (k : ℕ) := fullWorld D physical ∩ slit (base := base) (C := C) (movie := movie) k
  have all (k : ℕ) : ∃ input output : ArrayBoundary P movie scale, k < C.count →
      input.PhaseMatched M (state k) ∧ output.PhaseMatched M (state (k + 1)) ∧
      PositiveArrayStage base input output (reserve k) (C.cell k).lower (C.cell k).width := by
    by_cases hk : k < C.count
    · obtain ⟨input, output, hInput, hOutput, hStage⟩ := hStep ⟨k, hk⟩
      dsimp only at hStage
      rw [← fullWorld_cell D physical k hk] at hStage
      exact ⟨input, output, fun _ => ⟨hInput, hOutput, hStage⟩⟩
    · exact ⟨state k, state (k + 1), fun h => (hk h).elim⟩
  choose input output h using all
  let n := C.count - 1
  have hn : n + 1 = C.count := by dsimp only [n]; omega
  have hStages (k : ℕ) (hk : k ≤ n) :
      PositiveArrayStage base (input k) (output k) (reserve k) (C.cell k).lower (C.cell k).width :=
    (h k (by omega)).2.2
  have hCuts (k : ℕ) (hk : k < n) :
      (C.cell (k + 1)).lower = (C.cell k).lower + ((C.cell k).width : ℤ) := by
    have hw := (C.cell k).width_cast
    rw [C.cell_next (by omega)] at hw
    omega
  have hPhase (k : ℕ) (hk : k < n) : (output k).PhaseMatched M (input (k + 1)) :=
    ArrayBoundary.phaseMatched_trans (h k (by omega)).2.1
      (ArrayBoundary.phaseMatched_symm (h (k + 1) (by omega)).1)
  obtain ⟨_, hWhole⟩ := PositiveArrayStage.concat_periodic M hM
    (fun k => (C.cell k).lower) (fun k => (C.cell k).width) input output reserve n hStages
    (fun k hk => C.cell_width_dvd (by omega)) hCuts hPhase
  let elapsed := (Finset.range n).sum (fun k => (C.cell k).width)
  have hElapsed : (M : ℕ) ∣ elapsed :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd ((Finset.mem_range.mp hk).trans_le (by omega)))
  have hLast := ((h n (by omega)).2.1).shiftHeight_left hElapsed
  rw [hn] at hLast
  have hStart := (C.cell_lower hCount).trans C.origin
  have hReserve := C.physicalReserve_biUnion movie base (fullWorld D physical)
  change (Finset.range C.count).biUnion reserve = _ at hReserve
  rw [hn, hStart, hReserve] at hWhole
  exact ⟨input 0, (output n).shiftHeight elapsed, (h 0 hCount).1, hLast, hWhole⟩

end OutsideCellBatch
end ContinuousRectangleTilings.ProjectedArray

end

/-! Build each outside cell from the births already chosen, then assemble
the movie in that same chronology. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  {P : Finset (Box 4)} {scale : ℕ}



theorem cellWorld_eq (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (physical : Finset (Site 4)) (k : Fin C.count) :
    cellWorld physical (priorFootprint D k.val) (D k) = localWorld D physical k.val := by
  simp only [cellWorld, localWorld, bornRegion_eq D k]





theorem positiveStage_of_cellCertificates (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (physical : Finset (Site 4)) (state : ℕ → ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hCount : 0 < C.count)
    (hStep : ∀ k : Fin C.count, CellPositive physical (priorFootprint D k.val) (D k)
      (state k.val) (state (k.val + 1))) :
    ∃ input output : ArrayBoundary P movie scale,
      input.PhaseMatched M (state 0) ∧ output.PhaseMatched M (state C.count) ∧
      PositiveArrayStage base input output
        (fullWorld D physical ∩ extrudedRegion movie start C.height base) start C.height := by
  apply positiveStage D physical state hM hCount
  intro k
  obtain ⟨input, output, hIn, hOut, hTiling, _⟩ := hStep k
  rw [cellWorld_eq D physical k] at hTiling
  exact ⟨input, output, hIn, hOut, hTiling⟩



end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! The full set of original and parked connectors is disjoint. A
source stays clear of every preselected envelope, including future ones. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)

theorem original_disjoint
    (hSame : ∀ p q : Key D, p ≠ q → p.1 = q.1 →
      Disjoint (originalAt D p).outgoing.footprint.finsetCells (originalAt D q).outgoing.footprint.finsetCells) :
    Pairwise fun p q : Key D => Disjoint (originalAt D p).cells (originalAt D q).cells := by
  intro p q hne
  by_cases hCell : p.1 = q.1
  · exact (originalAt D p).disjoint_of_lane_disjoint (originalAt D q) (hSame p q hne hCell)
  have hRead {p q : Key D} (h : p.1.val < q.1.val) :
      (C.cell p.1.val).upper ≤ (C.cell q.1.val).lower := by
    rw [C.cell_upper p.1.isLt, C.cell_lower q.1.isLt]
    exact C.cut_mono h q.1.isLt.le
  rcases lt_or_gt_of_ne (fun h : p.1.val = q.1.val => hCell (Fin.ext h)) with h | h
  · exact (originalAt D p).disjoint_of_ordered_times (originalAt D q)
      (((D p.1).original_end p.2).trans ((hRead h).trans ((D q.1).original_start q.2)))
  · exact ((originalAt D q).disjoint_of_ordered_times (originalAt D p)
      (((D q.1).original_end q.2).trans ((hRead h).trans ((D p.1).original_start p.2)))).symm

theorem channels_disjoint_from_preselectedBank
    {τ κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
    {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (key : Key D ↪ τ) (hKey : ∀ p, key p ∈ I)
    (hDest : ∀ p, (parkedAt D p).outgoing.footprint.IsNestedIn
      (L.box (key p, (parkedAt D p).outgoing.normal)))
    (hAway : ∀ p q, q ∈ I → ∀ n,
      Disjoint (L.box (q, n)).finsetCells (originalAt D p).outgoing.footprint.finsetCells)
    (hSame : ∀ p q : Key D, p ≠ q → p.1 = q.1 →
      Disjoint (originalAt D p).outgoing.footprint.finsetCells (originalAt D q).outgoing.footprint.finsetCells) :
    (∀ p q : Key D, Disjoint (originalAt D p).cells (parkedAt D q).cells) ∧
      Pairwise fun p q : Key D =>
        Disjoint ((originalAt D p).cells ∪ (parkedAt D p).cells)
          ((originalAt D q).cells ∪ (parkedAt D q).cells) := by
  have hCross (p q : Key D) : Disjoint (originalAt D p).cells (parkedAt D q).cells :=
    (originalAt D p).disjoint_of_lane_disjoint (parkedAt D q)
      ((hAway p (key q) (hKey q) (parkedAt D q).outgoing.normal).symm.mono_right
        (hDest q).finsetCells_subset)
  have hPark (p q : Key D) (hne : p ≠ q) : Disjoint (parkedAt D p).cells (parkedAt D q).cells := by
    apply (parkedAt D p).disjoint_of_lane_disjoint (parkedAt D q)
    have hp : (key p, (parkedAt D p).outgoing.normal) ∈ I.product Finset.univ :=
      Finset.mem_product.mpr ⟨hKey p, Finset.mem_univ _⟩
    have hq : (key q, (parkedAt D q).outgoing.normal) ∈ I.product Finset.univ :=
      Finset.mem_product.mpr ⟨hKey q, Finset.mem_univ _⟩
    have hApart := L.separated hp hq (fun he => hne (key.injective (congrArg Prod.fst he)))
    exact (hApart.disjoint_finsetCells (Int.natCast_nonneg gap)).mono
      (hDest p).finsetCells_subset (hDest q).finsetCells_subset
  refine ⟨hCross, fun p q hne => ?_⟩
  exact Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨original_disjoint D hSame hne, hCross p q⟩,
      Finset.disjoint_union_right.mpr ⟨(hCross q p).symm, hPark p q hne⟩⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! Read the true charge of a full outside clip from its finite original
source catalogue, including batches selected during earlier cells. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical BigOperators

variable {ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem family_outside_clip_charge
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (X Y : ι → StraightMovieBridge M movie) (source : ι → Finset (Site 4))
    (base : Finset (Site 3)) (lo : ℤ) (height : ℕ) (hi : ℤ) (hClock : lo + (height : ℤ) = hi)
    (hX : ∀ p ∈ I, lo ≤ (X p).outgoing.start ∧ (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ hi)
    (hY : ∀ p ∈ I, lo ≤ (Y p).outgoing.start ∧ (Y p).cut ≤ hi ∧ hi ≤ (Y p).arrival ∧
      (Y p).cut ≡ hi [ZMOD (M : ℤ)])
    (hInside : ∀ p ∈ I, (X p).outgoing.footprint.finsetCells ⊆ base ∧
      (Y p).outgoing.footprint.finsetCells ⊆ base)
    (hPair : (I : Set ι).PairwiseDisjoint (fun p => (X p).cells ∪ (Y p).cells))
    (hDis : ∀ p ∈ I, Disjoint (X p).cells (Y p).cells)
    (hPositive : ∀ p ∈ I, FiniteRegionTiling P (X p).cells)
    (hOriginal : ∀ p ∈ I, finiteRegionCharge P (Y p).outgoing.movieCells = finiteRegionCharge P (source p)) :
    finiteRegionCharge P ((I.biUnion fun p => (X p).cells ∪ (Y p).cells) ∩
      extrudedRegion movie lo height base) = ∑ p ∈ I, finiteRegionCharge P (source p) := by
  classical
  let W := extrudedRegion movie lo height base
  let Yclip (p : ι) := (Y p).cells.filter (fun u => lo ≤ u movie ∧ u movie < hi)
  let clip (p : ι) := (X p).cells ∪ Yclip p
  have hRead (p : ι) (hp : p ∈ I) : ((X p).cells ∪ (Y p).cells) ∩ W = clip p := by
    ext u
    simp only [W, clip, Yclip, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      mem_extrudedRegion, hClock]
    constructor
    · rintro ⟨hx | hy, hl, hu, _⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hy, hl, hu⟩
    · rintro (hx | ⟨hy, hl, hu⟩)
      · obtain ⟨hlo, hhi, hb⟩ := ((X p).movieCells_mem u).mp hx
        exact ⟨Or.inl hx, (hX p hp).1.trans hlo, hhi.trans_le (hX p hp).2, (hInside p hp).1 hb⟩
      · exact ⟨Or.inr hy, hl, hu, (hInside p hp).2 (((Y p).movieCells_mem u).mp hy).2.2⟩
  have hAll : (I.biUnion fun p => (X p).cells ∪ (Y p).cells) ∩ W = I.biUnion clip := by
    ext u
    constructor
    · intro hu
      obtain ⟨hUnion, hSlab⟩ := Finset.mem_inter.mp hu
      obtain ⟨p, hp, hPort⟩ := Finset.mem_biUnion.mp hUnion
      exact Finset.mem_biUnion.mpr ⟨p, hp, hRead p hp ▸ Finset.mem_inter.mpr ⟨hPort, hSlab⟩⟩
    · intro hu
      obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp hu
      rw [← hRead p hp] at hc
      obtain ⟨hPort, hSlab⟩ := Finset.mem_inter.mp hc
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, hPort⟩, hSlab⟩
  have hClips : (I : Set ι).PairwiseDisjoint clip := by
    intro p hp q hq hne
    change Disjoint (clip p) (clip q)
    rw [← hRead p hp, ← hRead q hq]
    exact (hPair hp hq hne).mono Finset.inter_subset_left Finset.inter_subset_left
  change finiteRegionCharge P ((I.biUnion fun p => (X p).cells ∪ (Y p).cells) ∩ W) = _
  rw [hAll, finiteRegionCharge_biUnion_disjoint _ _ _ hClips]
  apply Finset.sum_congr rfl
  intro p hp
  have hPY := hY p hp
  change finiteRegionCharge P ((X p).cells ∪ Yclip p) = _
  rw [finiteRegionCharge_union _ _ _ ((hDis p hp).mono_right (Finset.filter_subset _ _)),
    (hPositive p hp).charge_eq_zero, zero_add]
  exact (OnlineParkedLedger.bridge_outside_trueCharge hP hM (Y p) lo hi
    hPY.1 hPY.2.1 hPY.2.2.1 hPY.2.2.2).trans (hOriginal p hp)



end ContinuousRectangleTilings.StraightMovieBridge

end

/-! A local parking proof records its addresses, geometry and true
charges. The causal chronology preserves those certificates verbatim. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical BigOperators

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
  {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {side gap margin ports : ℕ} {P : Finset (Box 4)}







variable {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ}
  {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
  (certificate : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))



include certificate in
theorem FixedBankCertificate.full_channel_geometry :
    (∀ p q : Key D, Disjoint (originalAt D p).cells (parkedAt D q).cells) ∧
    Pairwise fun p q : Key D =>
      Disjoint ((originalAt D p).cells ∪ (parkedAt D p).cells)
        ((originalAt D q).cells ∪ (parkedAt D q).cells) := by
  apply channels_disjoint_from_preselectedBank D L (FixedBankCertificate.familyKey certificate)
    (fun p => (certificate p.1).key_mem p.2) (fun p => (certificate p.1).parked_in_bank p.2)
    (fun p => (certificate p.1).original_avoids_bank p.2)
  rintro ⟨k, p⟩ ⟨j, q⟩ hne hEq
  change k = j at hEq
  subst j
  exact (certificate k).original_pairwise (fun h => hne (by cases h; rfl))



end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! Read the collector's true geometry from the fixed lane envelopes and
the original normal intervals of the completed outside batches. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







namespace PreselectedTransverseLanes

variable {ι κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)

theorem source_boxes_separated {x y : ι × Fin 3} (hx : x.1 ∈ I) (hy : y.1 ∈ I)
    (hxy : x ≠ y) {B C : HalfOpenLatticeBox 3}
    (hB : B.IsNestedIn (L.box x)) (hC : C.IsNestedIn (L.box y)) :
    B.SeparatedBy C (gap : ℤ) := by
  apply (((L.separated (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)
    (Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩) hxy).mono_endpoints
      (fun j => ⟨(hB j).1, (hB j).2.2⟩)).symm.mono_endpoints
      (fun j => ⟨(hC j).1, (hC j).2.2⟩)).symm



end PreselectedTransverseLanes

namespace ProjectedArray.OutsideCellBatch

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
    {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
    {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
    {side gap margin ports : ℕ} {P : Finset (Box 4)}
    {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
    {address : Fin C.count × Fin ports ↪ τ}
    {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
    (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))





end ProjectedArray.OutsideCellBatch

end ContinuousRectangleTilings

end

/-! Retime completed outside and cap channels directly to their selected
collector cells while preserving their original emitted clips. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical





end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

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
theorem FixedBankCertificate.collector_channels
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hPositive : ∀ p, FiniteRegionTiling P (Y p).cells) :
    (∀ p : Key D, FiniteRegionTiling P ((originalAt D p).cells ∪ (Y p).cells)) ∧
    Pairwise fun p q : Key D =>
      Disjoint ((originalAt D p).cells ∪ (Y p).cells) ((originalAt D q).cells ∪ (Y q).cells) := by
  let key := FixedBankCertificate.familyKey F
  have hBetween (p q : Key D) : Disjoint (originalAt D p).cells (Y q).cells := by
    apply StraightMovieBridge.disjoint_of_lane_disjoint
    rw [hOut q]
    exact ((F p.1).original_avoids_bank p.2 (key q) ((F q.1).key_mem q.2)
      (parkedAt D q).outgoing.normal).symm.mono_right
      ((F q.1).parked_in_bank q.2).finsetCells_subset
  constructor
  · intro p
    exact ((F p.1).original_positive p.2).union (hPositive p) (hBetween p p)
  · intro p q hne
    obtain ⟨_, hOriginal⟩ := FixedBankCertificate.full_channel_geometry F
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨(hOriginal hne).mono Finset.subset_union_left Finset.subset_union_left, hBetween p q⟩,
      (hBetween q p).symm, ?_⟩
    apply StraightMovieBridge.disjoint_of_lane_disjoint
    rw [hOut p, hOut q]
    exact (L.source_boxes_separated ((F p.1).key_mem p.2) ((F q.1).key_mem q.2)
      (fun he => hne (key.injective (congrArg Prod.fst he)))
      ((F p.1).parked_in_bank p.2) ((F q.1).parked_in_bank q.2)).disjoint_finsetCells (Int.natCast_nonneg _)

include F in
theorem FixedBankCertificate.collector_channel_charge
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (p : Key D) :
    finiteRegionCharge P (originalAt D p).outgoing.movieCells + finiteRegionCharge P (Y p).incoming.movieCells = 0 := by
  have h := (Y p).endpoint_charges_zero hP hM
  rw [hOut p] at h
  exact ((F p.1).true_charge p.2) ▸ h

include F in
theorem FixedBankCertificate.collector_outside_clip_charge
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hPositive : ∀ p, FiniteRegionTiling P (Y p).cells) (hArrival : ∀ p, finish ≤ (Y p).arrival)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (lo : ℤ) (height : ℕ) (hLo : lo ≤ start) (hClock : lo + (height : ℤ) = finish) :
    finiteRegionCharge P ((Finset.univ.biUnion fun p : Key D => (originalAt D p).cells ∪ (Y p).cells) ∩
      extrudedRegion movie lo height A.finsetCells) =
      ∑ p : Key D, finiteRegionCharge P (originalAt D p).outgoing.movieCells := by
  obtain ⟨_, hPair⟩ := FixedBankCertificate.collector_channels F Y hOut hPositive
  apply StraightMovieBridge.family_outside_clip_charge hP hM Finset.univ (originalAt D) Y
    (fun p => (originalAt D p).outgoing.movieCells) A.finsetCells lo height finish hClock
  · intro p _
    obtain ⟨hLeft, hRight⟩ := C.cell_bounds p.1.isLt
    exact ⟨(hLo.trans hLeft).trans ((D p.1).original_start p.2), ((D p.1).original_end p.2).trans hRight⟩
  · intro p _
    obtain ⟨hLeft, hRight⟩ := C.cell_bounds p.1.isLt
    have hCut : (Y p).cut = (parkedAt D p).cut := by simp only [StraightMovieBridge.cut, hOut p]
    refine ⟨?_, hCut.symm ▸ ((D p.1).parked_cut p.2).trans hRight, hArrival p, hCut.symm ▸ (F p.1).parked_phase p.2⟩
    rw [hOut p]
    exact (hLo.trans hLeft).trans ((D p.1).parked_start p.2)
  · intro p _
    rw [hOut p]
    exact ⟨(F p.1).original_inside p.2, (D p.1).parked_inside p.2⟩
  · exact fun _ _ _ _ hn => hPair hn
  · intro p _
    apply StraightMovieBridge.disjoint_of_lane_disjoint
    rw [hOut p]
    exact ((F p.1).original_avoids_bank p.2 (FixedBankCertificate.familyKey F p) ((F p.1).key_mem p.2)
      (parkedAt D p).outgoing.normal).symm.mono_right ((F p.1).parked_in_bank p.2).finsetCells_subset
  · exact fun p _ => (F p.1).original_positive p.2
  · intro p _
    rw [hOut p]
    exact (F p.1).true_charge p.2

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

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

/-! Full-normal bank envelopes are separated from every original physical
wrapper. All later retimings of an occupied lane use the same footprint. -/
set_option autoImplicit false
set_option maxHeartbeats 7800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {phase : Site 3} {keys : Finset τ} {room : HalfOpenLatticeBox 3} {side bankGap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
    (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle room) side bankGap margin)





theorem bankBridge_avoids_actualPhysical {v : τ} {n : Fin 3} (hv : v ∈ keys)
    (Y : StraightMovieBridge M movie) (hY : Y.outgoing.footprint.IsNestedIn (L.box (v, n))) (reverse : Bool) :
    Disjoint Y.cells (if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical) := by
  have hFoot (u : Site 4) :
      u ∈ (if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical) →
      ∃ i ∈ I, movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox i) movie).finsetCells := by
    have nested (s : Site 4) (hs : s ∈ W.wrappedPhysical) :
        ∃ i ∈ I, movie.removeNth s ∈ (projectedLatticeBox (W.physicalBox i) movie).finsetCells := by
      obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp hs
      refine ⟨i, hi, ((projectedLatticeBox (W.physicalBox i) movie).mem_finsetCells_iff _).mpr ?_⟩
      intro j
      exact ((W.physicalBox i).mem_finsetCells_iff s).mp hsi (movie.succAbove j)
    cases reverse
    · exact nested u
    · intro h
      change u ∈ reflectRegion movie 0 W.wrappedPhysical at h
      obtain ⟨i, hi, hu⟩ := nested (reflectSite movie 0 u) ((mem_reflectRegion movie 0 _ _).mp h)
      have he : movie.removeNth (reflectSite movie 0 u) = movie.removeNth u := by
        funext j
        simp [reflectSite, Fin.removeNth]
      exact ⟨i, hi, he ▸ hu⟩
  refine Finset.disjoint_left.mpr ?_
  intro u hu hx
  obtain ⟨i, hi, hProj⟩ := hFoot u hx
  have hSep := L.clears_obstacles (v, n) hv (.inl i) (Finset.inl_mem_disjSum.mpr hi)
  exact Finset.disjoint_left.mp (hSep.disjoint_finsetCells (Int.natCast_nonneg bankGap))
    (hY.finsetCells_subset ((Y.movieCells_mem u).mp hu).2.2) hProj





end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The earlier ordinary cells retain the exact ownership of the run
channels that they actually removed from the wrapped physical world. -/
set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}





theorem whole_channels_eq_by_cell (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k) :
    (Finset.univ : Finset (Key D)).biUnion (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells) =
      (Finset.univ : Finset (Fin C.count)).biUnion (fun k => (D k).channelCells) := by
  ext u
  constructor
  · intro h
    obtain ⟨⟨k, p⟩, _, hp⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩⟩
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_biUnion.mpr ⟨⟨k, p⟩, Finset.mem_univ _, hp⟩

theorem whole_channels_owned_by_cell (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (physical : Finset (Site 4)) (owner : Fin C.count → Finset (Site 4))
    (hOwner : ∀ k, (D k).channelCells ∩ physical = owner k) :
    ((Finset.univ : Finset (Key D)).biUnion (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells)) ∩ physical =
      (Finset.univ : Finset (Fin C.count)).biUnion owner := by
  rw [whole_channels_eq_by_cell]
  ext u
  constructor
  · intro h
    obtain ⟨hk, hp⟩ := Finset.mem_inter.mp h
    obtain ⟨k, _, hx⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hOwner k ▸ Finset.mem_inter.mpr ⟨hx, hp⟩⟩
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hx, hp⟩ := Finset.mem_inter.mp ((hOwner k).symm ▸ hk)
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hx⟩, hp⟩



end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! Keep the actual ordinary room atlas and the cap's fixed initial stock
through each chronological cell. The right state reads its machine phase
from the periodic dual of the inward arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical



namespace CausalOrdinaryArrayState

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
  {mesh gap slotsPerBirth arraysPerSlot : ℕ} {cap held born next : ArrayBoundary P movie scale} {k : ℕ}





theorem total_count (X : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held) :
    held.carriers.card ≤ cap.carriers.card + k * slotsPerBirth * arraysPerSlot := by
  have h : X.ordinary.carriers.card ≤ Fintype.card X.catalogue.Slot * arraysPerSlot := by
    rw [X.catalogue.covers]
    apply Finset.card_biUnion_le_card_mul
    intro z _
    exact X.arrays z
  rw [X.split]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (h.trans (Nat.mul_le_mul_right _ X.slots)) _)





end CausalOrdinaryArrayState
end ContinuousRectangleTilings.ProjectedArray

end

/-! Attach the actual outer cap to the later causal stages. A cap with its
own parks has those bridges in the fixed world of the ordinary chronology. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)

theorem fullWorld_before (physical : Finset (Site 4)) (lo : ℤ) (height : ℕ)
    (hEnd : lo + (height : ℤ) ≤ start) :
    fullWorld D physical ∩ extrudedRegion movie lo height base =
      physical ∩ extrudedRegion movie lo height base := by
  ext u
  simp only [fullWorld, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hu | ⟨p, hX | hY⟩, hSlab⟩
    · exact ⟨hu, hSlab⟩
    · have ht := ((originalAt D p).movieCells_mem u).mp hX
      have hlo := ((C.cell_bounds p.1.isLt).1.trans ((D p.1).original_start p.2)).trans ht.1
      have hhi := ((mem_extrudedRegion movie lo height base u).mp hSlab).2.1
      omega
    · have ht := ((parkedAt D p).movieCells_mem u).mp hY
      have hlo := ((C.cell_bounds p.1.isLt).1.trans ((D p.1).parked_start p.2)).trans ht.1
      have hhi := ((mem_extrudedRegion movie lo height base u).mp hSlab).2.1
      omega
  · rintro ⟨hu, hSlab⟩
    exact ⟨Or.inl hu, hSlab⟩

theorem fullWorld_of_emptyChronology (physical : Finset (Site 4)) (hEmpty : C.count = 0) :
    fullWorld D physical = physical := by
  have hKeys : (Finset.univ : Finset (Key D)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p _
    have h := p.1.isLt
    omega
  simp only [fullWorld, hKeys, Finset.biUnion_empty, Finset.union_empty]

theorem append_outerPrefix {P : Finset (Box 4)} {scale : ℕ}
    (physical : Finset (Site 4)) (state : ℕ → ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hCells : ∀ k : Fin C.count,
      CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)))
    (lo : ℤ) (height : ℕ) (entry held : ArrayBoundary P movie scale)
    (hEnd : lo + (height : ℤ) = start) (hPeriod : (M : ℕ) ∣ height)
    (hHeld : held.PhaseMatched M (state 0))
    (hPrefix : PositiveArrayStage base entry held (physical ∩ extrudedRegion movie lo height base) lo height) :
    ∃ output : ArrayBoundary P movie scale, output.PhaseMatched M (state C.count) ∧
      PositiveArrayStage base entry output
        (fullWorld D physical ∩ extrudedRegion movie lo (height + C.height) base) lo (height + C.height) := by
  by_cases hEmpty : C.count = 0
  · have hHeight : C.height = 0 := by simp [LiteralMovieChronology.height, hEmpty]
    rw [hEmpty, hHeight, Nat.add_zero, fullWorld_of_emptyChronology D physical hEmpty]
    exact ⟨held, hHeld, hPrefix⟩
  obtain ⟨L, R, hIn, hOut, hSuffix⟩ :=
    positiveStage_of_cellCertificates D physical state hM (Nat.pos_of_ne_zero hEmpty) hCells
  rw [← fullWorld_before D physical lo height hEnd.le] at hPrefix
  have hSuffix' : PositiveArrayStage base L R
      (fullWorld D physical ∩ extrudedRegion movie (lo + (height : ℤ)) C.height base)
      (lo + (height : ℤ)) C.height :=
    Eq.mp (congrArg (fun z => PositiveArrayStage base L R
      (fullWorld D physical ∩ extrudedRegion movie z C.height base) z C.height) hEnd.symm) hSuffix
  have hJoin := hPrefix.append hSuffix' hM hPeriod (ArrayBoundary.phaseMatched_trans hHeld
    (ArrayBoundary.phaseMatched_symm hIn))
  rw [← Finset.inter_union_distrib_left, (extrudedRegion_append movie base lo height C.height).2] at hJoin
  exact ⟨R.shiftHeight height, hOut.shiftHeight_left hPeriod, hJoin⟩



end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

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

/-! Set each parked connector's actual collector arrival after the
outside was built. Every earlier slab keeps the identical reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
  (Y : Key D → StraightMovieBridge M movie)
  (hOut : ∀ p : Key D, (Y p).outgoing = (parkedAt D p).outgoing)
  (hArrival : ∀ p : Key D, finish ≤ (Y p).arrival)



theorem withCollectorArrivals_before (physical : Finset (Site 4)) (lo : ℤ) (height : ℕ)
    (hEnd : lo + (height : ℤ) ≤ finish) :
    fullWorld (withCollectorArrivals D Y hOut hArrival) physical ∩ extrudedRegion movie lo height base =
      fullWorld D physical ∩ extrudedRegion movie lo height base := by
  let E := withCollectorArrivals D Y hOut hArrival
  let slab := extrudedRegion movie lo height base
  have hY (p : Key D) (u : Site 4) (hu : u ∈ slab) :
      u ∈ (Y p).cells ↔ u ∈ (parkedAt D p).cells := by
    rw [(Y p).movieCells_mem, (parkedAt D p).movieCells_mem, hOut p]
    have hBefore := ((mem_extrudedRegion movie lo height base u).mp hu).2.1.trans_le hEnd
    have hP := (D p.1).parked_end p.2
    have hYN := Int.natCast_nonneg (Y p).arrivalWidth
    have hXN := Int.natCast_nonneg (parkedAt D p).arrivalWidth
    change finish ≤ (parkedAt D p).arrival at hP
    have hN := hArrival p
    have h₁ : u movie < (Y p).arrival + ((Y p).arrivalWidth : ℤ) := by omega
    have h₂ : u movie < (parkedAt D p).arrival + ((parkedAt D p).arrivalWidth : ℤ) := by omega
    simp only [h₁, h₂, true_and]
  ext u
  simp only [fullWorld, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  change (u ∈ physical ∨ ∃ p : Key D, u ∈ (originalAt D p).cells ∨ u ∈ (Y p).cells) ∧ u ∈ slab ↔
    (u ∈ physical ∨ ∃ p : Key D, u ∈ (originalAt D p).cells ∨ u ∈ (parkedAt D p).cells) ∧ u ∈ slab
  constructor
  · rintro ⟨hPhys | ⟨p, hX | hY'⟩, hSlab⟩
    · exact ⟨Or.inl hPhys, hSlab⟩
    · exact ⟨Or.inr ⟨p, Or.inl hX⟩, hSlab⟩
    · exact ⟨Or.inr ⟨p, Or.inr ((hY p u hSlab).mp hY')⟩, hSlab⟩
  · rintro ⟨hPhys | ⟨p, hX | hY'⟩, hSlab⟩
    · exact ⟨Or.inl hPhys, hSlab⟩
    · exact ⟨Or.inr ⟨p, Or.inl hX⟩, hSlab⟩
    · exact ⟨Or.inr ⟨p, Or.inr ((hY p u hSlab).mpr hY')⟩, hSlab⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! The genuine bottom prefix and all causally chosen forward cells meet
the collector in the exact world of their retimed original bridges. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem wholeForward_from_actualBottomBootstrap {scale : ℕ} (F : S.ForwardEventChronology)
    (D : ∀ k : Fin F.timeline.count, OutsideCellBatch F.timeline movie (projectedLatticeBox A movie).finsetCells k)
    (state : ℕ → ArrayBoundary P movie scale)
    (hInitial : state 0 = ArrayBoundary.empty P movie scale)
    (hCells : ∀ k : Fin F.timeline.count,
      CellPositive W.wrappedPhysical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)))
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hArrive : ∀ p, S.time.lo ≤ (Y p).arrival)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom) :
    let base := (projectedLatticeBox A movie).finsetCells
    let streams := Finset.univ.biUnion fun p : Key D => (originalAt D p).cells ∪ (Y p).cells
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth) base)
      (A.lower movie) (bottom + S.initialOutsideWidth) →
    ∃ output : ArrayBoundary P movie scale,
      output.PhaseMatched M (state F.timeline.count) ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) output
        ((W.wrappedPhysical ∪ streams) ∩ extrudedRegion movie (A.lower movie) S.leftHeight base)
        (A.lower movie) S.leftHeight := by
  intro base streams hCap
  let height := bottom + S.initialOutsideWidth
  have hEnd : A.lower movie + (height : ℤ) = S.initialOutsideCut := by
    dsimp only [height]
    rw [Nat.cast_add, S.initialOutsideWidth_cast]
    ring
  have hWhole : height + F.timeline.height = S.leftHeight := by
    have hF := F.timeline.height_cast
    have hL := S.leftHeight_end
    omega
  have hInitialPhase : (ArrayBoundary.empty P movie scale).PhaseMatched M (state 0) := by
    rw [hInitial]
    exact ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
  obtain ⟨output, hPhase, hStage⟩ := append_outerPrefix D W.wrappedPhysical state hM hCells
    (A.lower movie) height (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale) hEnd
    (Nat.dvd_add hBottom S.initialOutsideWidth_dvd) hInitialPhase hCap
  rw [hWhole] at hStage
  rw [← withCollectorArrivals_before D Y hOut hArrive W.wrappedPhysical
    (A.lower movie) S.leftHeight S.leftHeight_end.le] at hStage
  exact ⟨output, hPhase, hStage⟩

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The actual forward chronology supplies its complete left input to the central machine. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge





end ContinuousRectangleTilings.StraightMovieBridge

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
theorem exists_actualLeftOutsideData_from_ownedCells_p2mProof_f0796e30283b
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (F : S.ForwardEventChronology)
    (D : ∀ k : Fin F.timeline.count, OutsideCellBatch F.timeline movie (projectedLatticeBox A movie).finsetCells k)
    {ports : ℕ} {address : Fin F.timeline.count × Fin ports ↪ τ}
    (cert : ∀ k, FixedBankCertificate (P := P) bank address (D k))
    {scale mesh stateGap arrayGap slotsPerBirth arraysPerSlot arrayCount sourceCount cutoff minimum pad rawBound
      sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (state : ℕ → ArrayBoundary P movie scale)
    (hInitial : state 0 = ArrayBoundary.empty P movie scale)
    (hState : CausalOrdinaryArrayState room false mesh stateGap slotsPerBirth arraysPerSlot (ArrayBoundary.empty P movie scale)
      F.timeline.count (state F.timeline.count))
    (hGap : arrayGap ≤ stateGap)
    (hArrayCount : F.timeline.count * slotsPerBirth * arraysPerSlot ≤ arrayCount)
    (hSourceCount : Fintype.card (Key D) ≤ sourceCount)
    (hCells : ∀ k : Fin F.timeline.count,
      CellPositive W.wrappedPhysical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)))
    (leftRuns : Finset (Site 4))
    (cellOwner : Fin F.timeline.count → Finset (Site 4))
    (hOwner : ∀ k, (D k).channelCells ∩ W.wrappedPhysical = cellOwner k)
    (hRuns : Finset.univ.biUnion cellOwner = leftRuns)
    (stock : ∀ p : Key D, OutsidePortGeometry (projectedLatticeBox A movie) (originalAt D p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (hArrival : ∀ p : Key D, (parkedAt D p).arrival = S.time.lo)
    (hArrivalWidth : ∀ p : Key D, minimum ≤ (parkedAt D p).arrivalWidth ∧ (parkedAt D p).arrivalWidth ≤ rawBound)
    (hCenterCount : C.count = 3 * (M : ℕ)) (hCenterStart : S.time.lo ≤ centerStart)
    (hCenterPhase : S.time.lo ≡ centerStart [ZMOD (M : ℤ)]) (hCenterFinish : centerFinish ≤ A.upper movie)
    (hCenterWidth : ∀ p : Key D, ∀ k < C.count, (parkedAt D p).arrivalWidth ≤ (C.cell k).width)
    (hMargin : rodClearance ≤ bankMargin) (hBottom : (M : ℕ) ∣ bottom)
    (bootstrap : PositiveArrayStage (projectedLatticeBox A movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth)
        (projectedLatticeBox A movie).finsetCells) (A.lower movie) (bottom + S.initialOutsideWidth))
    (retime : LeftOutsideRetiming P M movie C S.time.lo (max cutoff minimum)) :
    ∃ X : ActualLeftOutsideData W bank C room (Key D) scale arrayGap arrayCount sourceCount cutoff minimum pad
        rawBound sourceGuard rodMinimum rodClearance exteriorMinimum leftRuns,
      X.address = FixedBankCertificate.familyKey cert ∧ X.original = originalAt D := by
  let base := projectedLatticeBox A movie
  let old := parkedAt D
  let addr := FixedBankCertificate.familyKey cert
  have hOldGeometry (p : Key D) : OutsidePortGeometry base (old p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum :=
    (FixedBankCertificate.collector_retimedGeometry cert hMargin stock old (fun _ => rfl) true p).2
  obtain ⟨Y, hY, hTerminal⟩ := retime old hArrival hCenterPhase (fun p j hj => ((hOldGeometry p).collector.short_widths j hj).1)
    hCenterWidth
  have hOut (p) := (hY p).1
  have hArrive (p) := (hY p).2.2.1
  have hPositive (p) := (hY p).2.2.2
  have hBank (p) := FixedBankCertificate.collector_retimedGeometry cert hMargin stock Y hOut true p
  have hDim (p : Key D) : (Y p).outgoing.footprint.IsNestedIn (bank.box (addr p, (Y p).outgoing.normal)) :=
    (hBank p).1
  have hKey (p : Key D) : addr p ∈ keys := (cert p.1).key_mem p.2
  have hYBase (p : Key D) : (Y p).outgoing.footprint.finsetCells ⊆ base.finsetCells :=
    (hDim p).finsetCells_subset.trans (bank.nested _ (hKey p)).finsetCells_subset
  have hStart : A.lower movie ≤ S.initialOutsideCut :=
    (le_add_of_nonneg_right (Int.natCast_nonneg bottom)).trans S.initialOutsideCut_bounds.1
  have hCenter : centerStart ≤ centerFinish := by
    have h := C.cut_mono (Nat.zero_le C.count) le_rfl
    rwa [C.origin, C.final] at h
  have hEnd : S.time.lo ≤ A.upper movie := hCenterStart.trans (hCenter.trans hCenterFinish)
  have hYEnd (p : Key D) : (Y p).arrival + ((Y p).arrivalWidth : ℤ) ≤ A.upper movie := by
    have hIndex : actualCollectorReceive Y p < C.count :=
      hCenterCount.symm ▸ (collectorPhaseIndex M (Y p).incoming.phaseGroup).isLt
    have hSlot := hTerminal p
    have hCast := (C.cell (actualCollectorReceive Y p)).width_cast
    have hLast := (C.cell_bounds hIndex).2.trans hCenterFinish
    omega
  have hOldDis (p : Key D) : Disjoint (old p).cells W.wrappedPhysical :=
    W.bankBridge_avoids_actualPhysical bank (hKey p) (old p) ((cert p.1).parked_in_bank p.2) false
  have hNewDis (p : Key D) : Disjoint (Y p).cells W.wrappedPhysical :=
    W.bankBridge_avoids_actualPhysical bank (hKey p) (Y p) (hDim p) false
  have hOriginalOwner :
      (Finset.univ.biUnion fun p : Key D => (originalAt D p).cells) ∩ W.wrappedPhysical = leftRuns := by
    rw [← hRuns, ← whole_channels_owned_by_cell D W.wrappedPhysical cellOwner hOwner]
    ext u
    constructor
    · intro hu
      obtain ⟨hx, hp⟩ := Finset.mem_inter.mp hu
      obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_union_left _ h⟩, hp⟩
    · intro hu
      obtain ⟨hx, hp⟩ := Finset.mem_inter.mp hu
      obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, h⟩, hp⟩
      · exact (Finset.disjoint_left.mp (hOldDis p) h hp).elim
  have hOwned :
      (Finset.univ.biUnion fun p : Key D => (originalAt D p).cells ∪ (Y p).cells) ∩ W.wrappedPhysical = leftRuns := by
    rw [← hOriginalOwner]
    ext u
    constructor
    · intro hu
      obtain ⟨hx, hp⟩ := Finset.mem_inter.mp hu
      obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, h⟩, hp⟩
      · exact (Finset.disjoint_left.mp (hNewDis p) h hp).elim
    · intro hu
      obtain ⟨hx, hp⟩ := Finset.mem_inter.mp hu
      obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_union_left _ h⟩, hp⟩
  obtain ⟨output, hPhase, hWhole⟩ := W.wholeForward_from_actualBottomBootstrap F D state hInitial hCells
    Y hOut hArrive (fun R hR => hM R hR movie) hBottom bootstrap
  obtain ⟨storedPlace, _⟩ := hState.placement
  let place : EndpointArrayPlacement room false arrayGap (state F.timeline.count) :=
    { storedPlace with sameRoomSeparated := fun _ hp _ hq hn he =>
        (storedPlace.sameRoomSeparated hp hq hn he).lower_gap (Int.ofNat_le.mpr hGap) }
  have hPhase' : (state F.timeline.count).PhaseMatched M output :=
    ⟨hPhase.1.symm, fun p hp => (hPhase.2 p (hPhase.1.symm ▸ hp)).symm⟩
  obtain ⟨hTile, hPair⟩ := FixedBankCertificate.collector_channels cert Y hOut hPositive
  refine ⟨{
    left := output
    placement := place.transfer hPhase'
    arrayCount_le := ?_
    sourceCount_le := hSourceCount
    original := originalAt D
    parked := Y
    address := addr
    key_mem := hKey
    parked_in_bank := hDim
    parked_geometry := fun p => (hBank p).2
    original_base := fun p => (cert p.1).original_inside p.2
    early := ?_
    terminal := hTerminal
    terminalWidth := fun p => (hY p).2.1.symm ▸ hArrivalWidth p
    positive := ?_
    internal := ?_
    pair := hPair
    owned := hOwned
    stage := hWhole
    sourceCharge := FixedBankCertificate.collector_channel_charge cert Y hOut hP hM
    totalCharge := FixedBankCertificate.collector_outside_clip_charge cert Y hOut hPositive hArrive hP hM
      (A.lower movie) S.leftHeight hStart S.leftHeight_end }, rfl, rfl⟩
  · rw [hPhase.1]
    exact hState.total_count.trans (by simpa only [ArrayBoundary.empty, Finset.card_empty, Nat.zero_add] using hArrayCount)
  · intro p
    have hCell := F.timeline.cell_bounds p.1.isLt
    exact ⟨((D p.1).original_end p.2).trans hCell.2, by
      rw [StraightMovieBridge.cut, hOut p]
      exact ((D p.1).parked_cut p.2).trans hCell.2⟩
  · intro p
    have hCell := F.timeline.cell_bounds p.1.isLt
    refine ⟨Finset.union_subset ?_ ?_, hTile p⟩
    · exact (originalAt D p).cells_subset_ambientBox A
        (hStart.trans (hCell.1.trans ((D p.1).original_start p.2)))
        (((D p.1).original_end p.2).trans (hCell.2.trans hEnd)) ((cert p.1).original_inside p.2)
    · apply (Y p).cells_subset_ambientBox A _ (hYEnd p) (hYBase p)
      rw [hOut p]
      exact hStart.trans (hCell.1.trans ((D p.1).parked_start p.2))
  · intro p
    have hApart := (cert p.1).original_avoids_bank p.2 (addr p) (hKey p) (Y p).outgoing.normal
    exact (originalAt D p).disjoint_of_lane_disjoint (Y p) (hApart.symm.mono_right (hDim p).finsetCells_subset)

end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualLeftOutsideData_from_ownedCells_p2mProof_f0796e30283b := @ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualLeftOutsideData_from_ownedCells_p2mProof_f0796e30283b
