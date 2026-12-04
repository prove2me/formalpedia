-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_uniform_positiveGroupedMachineCollar_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:29:44.524335+00:00
-- url     : https://prove2.me/submissions/6bd09e16-6857-48cd-85f1-7c8349c95a51

import Mathlib.Data.Multiset.Powerset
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_1e.hex_c4.Def_RectangleTilingsStationaryMovieInterval
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_21.hex_c8.Def_RectangleTilingsExactGuardedArrayMachine
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_52.hex_2d.Def_RectangleTilingsGuardedMachineParkedFaces
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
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
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_2c.hex_8c.Def_RectangleTilingsActualScheduledParkingConnectors
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Theorems.hex_66.hex_dd.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_groupedUnaryProcessor_withStationary_four
import Theorems.hex_5d.hex_62.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_nativeColumns_with_unchangedPhysical

/-! Literal stationary physical columns in the periodic intervals between events. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings





private theorem mem_box_of_slice {B : HalfOpenLatticeBox 4} (movie : Fin 4) (v : Site 4) :
    v ∈ B.finsetCells ↔
      (B.lower movie ≤ v movie ∧ v movie < B.upper movie) ∧
      Fin.removeNth movie v ∈ (projectedLatticeBox B movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
  · rintro ⟨h₀, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact h₀
    · exact h k

/-- Read the complete punctured subset in a stationary interval, and
derive its exact projected neutrality from the full physical region. -/
theorem stationaryMovieInterval_exact {P : Finset (Box 4)} {ι : Type*}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (lo : ℤ) (length : ℕ) (J : Finset ι) (hJ : J ⊆ I)
    (hLen : 0 < length) (hSpan : ambient.lower movie ≤ lo ∧ lo + (length : ℤ) ≤ ambient.upper movie)
    (hFixed : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
      (((B p).lower movie ≤ z ∧ z < (B p).upper movie) ↔ p ∈ J))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    let base := (projectedLatticeBox ambient movie).finsetCells
    let physical := J.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    let whole := ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)
    extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base ∧
      projectedRegionSlice movie lo whole = base \ physical ∧
      finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 := by
  intro base physical whole
  have hRegion : extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base := by
    ext v
    simp only [whole, base, physical, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion, mem_extrudedRegion,
      mem_box_of_slice movie]
    constructor
    · rintro ⟨hl, hu, hb, hn⟩
      refine ⟨⟨⟨⟨hSpan.1.trans hl, hu.trans_le hSpan.2⟩, hb⟩, ?_⟩, hl, hu, hb⟩
      · rintro ⟨p, hp, hT, hf⟩
        exact hn ⟨p, (hFixed p hp _ hl hu).mp hT, hf⟩
    · rintro ⟨⟨_, hn⟩, hl, hu, hb⟩
      refine ⟨hl, hu, hb, ?_⟩
      rintro ⟨p, hp, hf⟩
      exact hn ⟨p, hJ hp, (hFixed p (hJ hp) _ hl hu).mpr hp, hf⟩
  have hSlice : projectedRegionSlice movie lo whole = base \ physical := by
    ext v
    let u : Site 4 := Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie lo v
    have hUeq : u movie = lo := Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℤ) movie lo v
    have hVeq : Fin.removeNth movie u = v := Fin.removeNth_insertNth (α := fun _ : Fin 4 => ℤ) movie lo v
    have hLength : lo < lo + (length : ℤ) := lt_add_of_pos_right _ (by exact_mod_cast hLen)
    rw [mem_projectedRegionSlice]
    change u ∈ whole ↔ v ∈ base \ physical
    have hBase (hv : u ∈ whole) : u ∈ extrudedRegion movie lo length base := by
      have hu : u ∈ ambient.finsetCells := Finset.mem_sdiff.mp hv |>.1
      rw [mem_extrudedRegion, hUeq, hVeq]
      exact ⟨le_rfl, hLength, hVeq ▸ ((mem_box_of_slice movie u).mp hu).2⟩
    have he : u ∈ extrudedRegion movie lo length (base \ physical) ↔ v ∈ base \ physical := by
      rw [mem_extrudedRegion, hUeq, hVeq]
      simp only [le_refl, hLength, true_and]
    rw [← he, hRegion, Finset.mem_inter]
    exact ⟨fun hu => ⟨hu, hBase hu⟩, And.left⟩
  exact ⟨hRegion, hSlice, hSlice ▸ finiteRegionCharge_projectedSlice_eq_zero P movie lo whole hZero⟩

end ContinuousRectangleTilings

end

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

/-! Read the exact normal intervals of movie clips into the phase processor. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings



namespace PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}













theorem normalLength_dvd (C : PeriodicMovieClip M movie) : (M : ℕ) ∣ C.normalLength := by
  apply Int.natCast_dvd_natCast.mp
  rw [C.normalLength_cast]
  exact C.periodic





end PeriodicMovieClip
end ContinuousRectangleTilings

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



end LiteralMovieChronology







end ContinuousRectangleTilings

end

/-! Exact outside charge for the actual free collector interval. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem mem_literalMovie_ambient (ambient : HalfOpenLatticeBox 4) (movie : Fin 4) (u : Site 4) :
    u ∈ ambient.finsetCells ↔
      ambient.lower movie ≤ u movie ∧ u movie < ambient.upper movie ∧
        movie.removeNth u ∈ (projectedLatticeBox ambient movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    exact ⟨(h movie).1, (h movie).2, fun j => h (movie.succAbove j)⟩
  · rintro ⟨hl, hu, ht⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact ⟨hl, hu⟩
    · exact ht k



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

theorem rightHeight_end : S.outsideStart + (S.rightHeight : ℤ) = A.upper movie := by
  have h := S.time.within.2
  unfold outsideStart rightHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega







end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! The actual complete run shells account for their exact positive
replacement and lie outside the stationary collector. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (R : ScheduledMovieRealization S)

theorem reserve_difference_cells :
    R.wrappedPhysical \ R.rawPhysical =
      (physicalRunInventory I kind).biUnion (fun p => (R.packet p).reserve.finsetCells \ (B p.val).finsetCells) := by
  ext u
  simp only [wrappedPhysical, rawPhysical, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨p, hp, hu⟩, hRaw⟩
    cases hr : (kind p).isBaseRun
    · exact False.elim (hRaw ⟨p, hp, R.physicalBox_eq_native p hr ▸ hu⟩)
    · let r : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have he : R.physicalBox p = (R.packet r).reserve := R.physicalBox_eq_run r
      rw [he] at hu
      exact ⟨r, mem_physicalRunInventory r, hu, fun hb => hRaw ⟨p, hp, hb⟩⟩
  · rintro ⟨r, _, hu, hHole⟩
    have he : R.physicalBox r.val = (R.packet r).reserve := R.physicalBox_eq_run r
    refine ⟨⟨r.val, r.property.1, he.symm ▸ hu⟩, ?_⟩
    rintro ⟨p, hp, hb⟩
    by_cases h : r.val = p
    · exact hHole (h.symm ▸ hb)
    · exact Finset.disjoint_left.mp (R.run_avoids_physical r p hp h) hu hb



theorem reserveDifference_subset_outside :
    let base := (projectedLatticeBox A movie).finsetCells
    R.wrappedPhysical \ R.rawPhysical ⊆
      extrudedRegion movie (A.lower movie) S.leftHeight base ∪
        extrudedRegion movie S.outsideStart S.rightHeight base := by
  intro base
  rw [R.reserve_difference_cells]
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  let packet := R.packet p
  have hReserve := Finset.mem_sdiff.mp hu |>.1
  have hU := (packet.reserve.mem_finsetCells_iff u).mp hReserve movie
  have hIn := (mem_literalMovie_ambient A movie u).mp (packet.geometry.in_ambient.finsetCells_subset hReserve)
  have hOwner := S.assigned p
  rw [← List.mem_toFinset, S.order_cover] at hOwner
  have hLeft := S.leftHeight_end
  have hRight := S.rightHeight_end
  have hW := packet.geometry.in_band
  change _ ≤ packet.reserve.lower movie ∧ packet.reserve.upper movie ≤ _ at hW
  rcases S.time.run_clear (S.assign p) hOwner with h | h
  · apply Finset.mem_union_right
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    refine ⟨?_, hRight.symm ▸ hIn.2.1, hIn.2.2⟩
    unfold ScheduledDirectionalMovie.outsideStart
    omega
  · apply Finset.mem_union_left
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    exact ⟨hIn.1, hLeft.symm ▸ (show u movie < S.time.lo by omega), hIn.2.2⟩



end ScheduledMovieRealization

end ContinuousRectangleTilings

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

/-- The arrival slab sees the actual protected incoming port alone. -/
theorem arrival_readback (X : StraightMovieBridge M movie) (height : ℕ)
    (hHeight : X.arrivalWidth ≤ height) :
    X.cells.filter (fun u => X.arrival ≤ u movie ∧ u movie < X.arrival + (height : ℤ)) =
      X.incoming.movieCells := by
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, incoming, PeriodicMovieClip.movieCells,
    PeriodicMovieClip.atFace, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨_, hh, hs⟩, hl, _⟩
    exact ⟨hl, hh, hs⟩
  · rintro ⟨hl, hh, hs⟩
    have hBefore := X.ordered
    exact ⟨⟨by omega, hh, hs⟩, hl, by omega⟩

/-- The sending slab sees the actual protected outgoing port alone. -/
theorem departure_readback (X : StraightMovieBridge M movie) (lo : ℤ) (hLo : lo ≤ X.outgoing.start) :
    X.cells.filter (fun u => lo ≤ u movie ∧ u movie < X.cut) = X.outgoing.movieCells := by
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, PeriodicMovieClip.movieCells, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨hl, _, hs⟩, _, hh⟩
    exact ⟨hl, hh, hs⟩
  · rintro ⟨hl, hh, hs⟩
    have hBefore := X.ordered
    refine ⟨⟨hl, by omega, hs⟩, hLo.trans hl, hh⟩





end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Exact active and waiting stream regions on every literal collector slab. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}

/-- A stream passes through every earlier collector slab and has only
its incoming port in the assigned slab. Later slabs contain no part
of that stream. -/
theorem collectorCell_readback (X : StraightMovieBridge M movie)
    (C : LiteralMovieChronology start finish M) (q : Fin C.count)
    (hCut : X.cut ≤ start) (hArrival : X.arrival = (C.cell q.val).lower)
    (hFit : X.arrivalWidth ≤ (C.cell q.val).width) (k : ℕ) (hk : k < C.count) :
    let I := C.cell k
    X.cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) =
      if k < q.val then extrudedRegion movie I.lower I.width X.outgoing.footprint.finsetCells
      else if k = q.val then X.incoming.movieCells else ∅ := by
  intro I
  have hW : I.lower + (I.width : ℤ) = I.upper := by
    have h := I.width_cast
    omega
  rcases lt_trichotomy k q.val with hb | he | ha
  · rw [if_pos hb, ← hW]
    have hLo : X.cut ≤ I.lower := hCut.trans (C.cell_bounds hk).1
    have hHi : I.upper ≤ X.arrival := by
      rw [hArrival, show I.upper = C.cut (k + 1) from C.cell_upper hk, C.cell_lower q.isLt]
      exact C.cut_mono (by omega) q.isLt.le
    exact X.through_readback I.lower I.width hLo (hW.symm ▸ hHi)
  · subst k
    rw [if_neg (lt_irrefl _), if_pos rfl, ← hW]
    change X.cells.filter (fun u => (C.cell q.val).lower ≤ u movie ∧
      u movie < (C.cell q.val).lower + ((C.cell q.val).width : ℤ)) = X.incoming.movieCells
    rw [← hArrival]
    exact X.arrival_readback _ hFit
  · rw [if_neg (not_lt_of_ge ha.le), if_neg ha.ne.symm]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hU, hLo, _⟩ := Finset.mem_filter.mp hu
    have hEarlier : (C.cell q.val).upper ≤ I.lower := by
      change (C.cell q.val).upper ≤ (C.cell k).lower
      rw [C.cell_upper q.isLt, C.cell_lower hk]
      exact C.cut_mono (by omega) hk.le
    have hEnd : X.arrival + (X.arrivalWidth : ℤ) ≤ (C.cell q.val).upper := by
      rw [hArrival]
      have hw : (X.arrivalWidth : ℤ) ≤ ((C.cell q.val).width : ℤ) := Int.ofNat_le.mpr hFit
      rw [(C.cell q.val).width_cast] at hw
      omega
    exact (not_le_of_gt ((X.movieCells_mem u).mp hU).2.1) (hEnd.trans (hEarlier.trans hLo))

/-- The actual collector reserves on a slab are precisely the incoming
ports assigned there and the wholly continuing parked footprints. -/
theorem collectorBridgeFamily_readback {ι : Type*} (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (C : LiteralMovieChronology start finish M) (receive : ι → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut ≤ start)
    (hArrival : ∀ p ∈ J, (X p).arrival = (C.cell (receive p).val).lower)
    (hFit : ∀ p ∈ J, (X p).arrivalWidth ≤ (C.cell (receive p).val).width)
    (k : ℕ) (hk : k < C.count) :
    let I := C.cell k
    let live := J.filter (fun p => k < (receive p).val)
    let here := J.filter (fun p => k = (receive p).val)
    (J.biUnion fun p => (X p).cells).filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) =
      extrudedRegion movie I.lower I.width (live.biUnion fun p => (X p).outgoing.footprint.finsetCells) ∪
        here.biUnion (fun p => (X p).incoming.movieCells) := by
  classical
  intro I live here
  have hEach (p : ι) (hp : p ∈ J) := (X p).collectorCell_readback C (receive p)
    (hCut p hp) (hArrival p hp) (hFit p hp) k hk
  rw [extrudedRegion_biUnion]
  ext u
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_union, live, here]
  constructor
  · rintro ⟨⟨p, hp, hu⟩, htime⟩
    have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) :=
      Finset.mem_filter.mpr ⟨hu, htime⟩
    rw [hEach p hp] at hClip
    rcases lt_trichotomy k (receive p).val with hb | he | ha
    · simp only [if_pos hb] at hClip
      exact Or.inl ⟨p, ⟨hp, hb⟩, hClip⟩
    · simp only [if_neg (not_lt_of_ge he.ge), if_pos he] at hClip
      exact Or.inr ⟨p, ⟨hp, he⟩, hClip⟩
    · simpa only [if_neg (not_lt_of_ge ha.le), if_neg ha.ne.symm, Finset.notMem_empty] using hClip
  · rintro (⟨p, ⟨hp, hb⟩, hu⟩ | ⟨p, ⟨hp, he⟩, hu⟩)
    · have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) := by
        rw [hEach p hp, if_pos hb]
        exact hu
      obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hClip
      exact ⟨⟨p, hp, hs⟩, ht⟩
    · have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) := by
        rw [hEach p hp, if_neg (not_lt_of_ge he.ge), if_pos he]
        exact hu
      obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hClip
      exact ⟨⟨p, hp, hs⟩, ht⟩

end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Read a stream arriving from the upper outside face on the same collector cut grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}

/-- A bridge from the upper outside movie is processed on the top face
of its assigned collector cell. Its stationary pieces are precisely in
the subsequent cells. -/
theorem reverseCollectorCell_readback (X : StraightMovieBridge M movie)
    (C : LiteralMovieChronology start finish M) (q : Fin C.count)
    (hCut : X.cut = (C.cell q.val).upper) (hArrival : finish ≤ X.arrival)
    (hFit : X.outgoing.width ≤ (C.cell q.val).width) (k : ℕ) (hk : k < C.count) :
    let I := C.cell k
    X.cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) =
      if q.val < k then extrudedRegion movie I.lower I.width X.outgoing.footprint.finsetCells
      else if k = q.val then X.outgoing.movieCells else ∅ := by
  intro I
  have hW : I.lower + (I.width : ℤ) = I.upper := by have h := I.width_cast; omega
  have hOut : (C.cell q.val).lower ≤ X.outgoing.start := by
    have h := (C.cell q.val).width_cast
    have hCut' := hCut
    change X.outgoing.start + (X.outgoing.width : ℤ) = (C.cell q.val).upper at hCut'
    have hFit' : (X.outgoing.width : ℤ) ≤ ((C.cell q.val).width : ℤ) := Int.ofNat_le.mpr hFit
    omega
  rcases lt_trichotomy q.val k with hb | he | ha
  · rw [if_pos hb, ← hW]
    have hLo : X.cut ≤ I.lower := by
      rw [hCut, show I.lower = C.cut k from C.cell_lower hk, C.cell_upper q.isLt]
      exact C.cut_mono (by omega) hk.le
    exact X.through_readback I.lower I.width hLo (hW.symm ▸ (C.cell_bounds hk).2.trans hArrival)
  · have he' : k = q.val := he.symm
    subst k
    rw [if_neg (lt_irrefl _), if_pos rfl]
    change X.cells.filter (fun u =>
      (C.cell q.val).lower ≤ u movie ∧ u movie < (C.cell q.val).upper) = X.outgoing.movieCells
    rw [← hCut]
    exact X.departure_readback _ hOut
  · rw [if_neg (not_lt_of_ge ha.le), if_neg ha.ne]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hU, _, hHi⟩ := Finset.mem_filter.mp hu
    have hEarlier : I.upper ≤ (C.cell q.val).lower := by
      change (C.cell k).upper ≤ (C.cell q.val).lower
      rw [C.cell_upper hk, C.cell_lower q.isLt]
      exact C.cut_mono (by omega) q.isLt.le
    have hStart := ((X.movieCells_mem u).mp hU).1
    exact (not_le_of_gt hHi) (hEarlier.trans (hOut.trans hStart))

end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Exact phase-cell reserves for streams entering from either end. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}

theorem reverseCollectorBridgeFamily_readback {ι : Type*} (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (C : LiteralMovieChronology start finish M) (emit : ι → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut = (C.cell (emit p).val).upper)
    (hArrival : ∀ p ∈ J, finish ≤ (X p).arrival)
    (hFit : ∀ p ∈ J, (X p).outgoing.width ≤ (C.cell (emit p).val).width)
    (k : ℕ) (hk : k < C.count) :
    let I := C.cell k
    let live := J.filter (fun p => (emit p).val < k)
    let here := J.filter (fun p => k = (emit p).val)
    (J.biUnion fun p => (X p).cells).filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) =
      extrudedRegion movie I.lower I.width (live.biUnion fun p => (X p).outgoing.footprint.finsetCells) ∪
        here.biUnion (fun p => (X p).outgoing.movieCells) := by
  classical
  intro I live here
  have hEach (p : ι) (hp : p ∈ J) := (X p).reverseCollectorCell_readback C (emit p)
    (hCut p hp) (hArrival p hp) (hFit p hp) k hk
  rw [extrudedRegion_biUnion, Finset.filter_biUnion]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union, live, here, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hX, htime⟩
    have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) :=
      Finset.mem_filter.mpr ⟨hX, htime⟩
    rw [hEach p hp] at hClip
    rcases lt_trichotomy (emit p).val k with hb | he | ha
    · simp only [if_pos hb] at hClip
      exact Or.inl ⟨p, ⟨hp, hb⟩, hClip⟩
    · simp only [if_neg (not_lt_of_ge he.ge), if_pos he.symm] at hClip
      exact Or.inr ⟨p, ⟨hp, he.symm⟩, hClip⟩
    · simpa only [if_neg (not_lt_of_ge ha.le), if_neg ha.ne, Finset.notMem_empty] using hClip
  · rintro (⟨p, ⟨hp, hb⟩, hu⟩ | ⟨p, ⟨hp, he⟩, hu⟩)
    · have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) := by
        rw [hEach p hp, if_pos hb]
        exact hu
      exact ⟨p, hp, Finset.mem_filter.mp hClip⟩
    · have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) := by
        rw [hEach p hp, if_neg (not_lt_of_ge he.le), if_pos he]
        exact hu
      exact ⟨p, hp, Finset.mem_filter.mp hClip⟩

end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Exact two-ended collector reserves and positive slab assembly. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)

theorem stationary_extrusion_cell_readback (movie : Fin 4) (physical : Finset (Site 3))
    (k : ℕ) (hk : k < C.count) :
    (extrudedRegion movie start C.height physical).filter
        (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) =
      extrudedRegion movie (C.cell k).lower (C.cell k).width physical := by
  ext u
  have hBounds := C.cell_bounds hk
  have hTotal := C.height_cast
  have hWidth := (C.cell k).width_cast
  simp only [Finset.mem_filter, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨_, _, hp⟩, hl, hu⟩
    exact ⟨hl, by omega, hp⟩
  · rintro ⟨hl, hu, hp⟩
    exact ⟨⟨by omega, by omega, hp⟩, hl, by omega⟩

/-- Literal chronology slabs are disjoint, including at their shared
half-open faces. This statement also supports a zero-cell chronology. -/
theorem slabs_pairwiseDisjoint (movie : Fin 4) (base : Finset (Site 3)) :
    ((Finset.range C.count : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base) := by
  intro k hk j hj hn
  have hk' := Finset.mem_range.mp hk
  have hj' := Finset.mem_range.mp hj
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hku := (mem_extrudedRegion _ _ _ _ _).mp hu
  have hju := (mem_extrudedRegion _ _ _ _ _).mp hv
  have hkw := (C.cell k).width_cast
  have hjw := (C.cell j).width_cast
  rcases lt_or_gt_of_ne hn with hkj | hjk
  · have he : (C.cell k).upper ≤ (C.cell j).lower := by
      rw [C.cell_upper hk', C.cell_lower hj']
      exact C.cut_mono (by omega) hj'.le
    omega
  · have he : (C.cell j).upper ≤ (C.cell k).lower := by
      rw [C.cell_upper hj', C.cell_lower hk']
      exact C.cut_mono (by omega) hk'.le
    omega

/-- Positive complements glue directly over the actual disjoint
slabs. No periodic-height join or nonempty-chronology hypothesis is
needed because every cell has empty array interfaces. -/
theorem tile_cell_complements {P : Finset (Box 4)} (movie : Fin 4)
    (base : Finset (Site 3)) (reserved : Finset (Site 4))
    (hPositive : ∀ k < C.count, FiniteRegionTiling P
      (extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved)) :
    FiniteRegionTiling P (extrudedRegion movie start C.height base \ reserved) := by
  have hCover : (Finset.range C.count).biUnion
      (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved) =
      extrudedRegion movie start C.height base \ reserved := by
    rw [show extrudedRegion movie start C.height base =
      (Finset.range C.count).biUnion (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base)
      from (C.slab_biUnion movie base).symm]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    aesop
  rw [← hCover]
  apply FiniteRegionTiling.biUnion
  · intro k hk j hj hn
    exact (C.slabs_pairwiseDisjoint movie base hk hj hn).mono Finset.sdiff_subset Finset.sdiff_subset
  · intro k hk
    exact hPositive k (Finset.mem_range.mp hk)



end LiteralMovieChronology

namespace StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
variable {ι β : Type*}







/-- On each actual slab, the global physical and two-ended bridge
reserve is exactly its fixed physical extrusion, continuing lanes, and
the two actual endpoint clip families processed on that slab. -/
theorem twoEndedCollectorReserve_readback (C : LiteralMovieChronology start finish M)
    (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → Fin C.count)
    (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut ≤ start)
    (hArrival : ∀ p ∈ J, (X p).arrival = (C.cell (receive p).val).lower)
    (hFit : ∀ p ∈ J, (X p).arrivalWidth ≤ (C.cell (receive p).val).width)
    (hReverseCut : ∀ p ∈ K, (Y p).cut = (C.cell (emit p).val).upper)
    (hReverseArrival : ∀ p ∈ K, finish ≤ (Y p).arrival)
    (hReverseFit : ∀ p ∈ K, (Y p).outgoing.width ≤ (C.cell (emit p).val).width)
    (k : ℕ) (hk : k < C.count) :
    (extrudedRegion movie start C.height physical ∪
      ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells))).filter
        (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) =
      twoEndedCollectorReserve C physical J X receive K Y emit k := by
  rw [Finset.filter_union, Finset.filter_union,
    C.stationary_extrusion_cell_readback movie physical k hk,
    collectorBridgeFamily_readback J X C receive hCut hArrival hFit k hk,
    reverseCollectorBridgeFamily_readback K Y C emit hReverseCut hReverseArrival hReverseFit k hk]
  unfold twoEndedCollectorReserve continuingCollectorLanes activeCollectorClips
  ext u
  simp only [Finset.mem_union, mem_extrudedRegion]
  tauto



/-- The local positive phase fillers see exactly the physical and
continuing-lane complement, with the active original clips removed.
Their disjoint literal slabs tile the whole collector residual outside
the complete two-ended bridge union. No supplied global tiling is used. -/
theorem tile_twoEndedCollector_residual {P : Finset (Box 4)}
    (C : LiteralMovieChronology start finish M) (base physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → Fin C.count)
    (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut ≤ start)
    (hArrival : ∀ p ∈ J, (X p).arrival = (C.cell (receive p).val).lower)
    (hFit : ∀ p ∈ J, (X p).arrivalWidth ≤ (C.cell (receive p).val).width)
    (hReverseCut : ∀ p ∈ K, (Y p).cut = (C.cell (emit p).val).upper)
    (hReverseArrival : ∀ p ∈ K, finish ≤ (Y p).arrival)
    (hReverseFit : ∀ p ∈ K, (Y p).outgoing.width ≤ (C.cell (emit p).val).width)
    (hLocal : ∀ k < C.count, FiniteRegionTiling P
      (extrudedRegion movie (C.cell k).lower (C.cell k).width
          (base \ (physical ∪ continuingCollectorLanes J X (fun p => (receive p).val)
            K Y (fun p => (emit p).val) k)) \
        activeCollectorClips J X (fun p => (receive p).val) K Y (fun p => (emit p).val) k)) :
    FiniteRegionTiling P
      (extrudedRegion movie start C.height (base \ physical) \
        ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells))) := by
  let reserved := extrudedRegion movie start C.height physical ∪
    ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells))
  have hCell (k : ℕ) (hk : k < C.count) :
      extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved =
        extrudedRegion movie (C.cell k).lower (C.cell k).width
          (base \ (physical ∪ continuingCollectorLanes J X (fun p => (receive p).val)
            K Y (fun p => (emit p).val) k)) \
          activeCollectorClips J X (fun p => (receive p).val) K Y (fun p => (emit p).val) k := by
    have hRead := twoEndedCollectorReserve_readback C physical J X receive K Y emit
      hCut hArrival hFit hReverseCut hReverseArrival hReverseFit k hk
    change reserved.filter _ = twoEndedCollectorReserve C physical J X receive K Y emit k at hRead
    have hWidth : (C.cell k).lower + ((C.cell k).width : ℤ) = (C.cell k).upper := by
      have hw := (C.cell k).width_cast
      omega
    have hFilter : extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved =
        extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved.filter
          (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_filter, mem_extrudedRegion, hWidth]
      tauto
    rw [hFilter, hRead]
    ext u
    simp only [twoEndedCollectorReserve, Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
    tauto
  have hTile := C.tile_cell_complements movie base reserved (fun k hk => (hCell k hk).symm ▸ hLocal k hk)
  have hWhole : extrudedRegion movie start C.height base \ reserved =
      extrudedRegion movie start C.height (base \ physical) \
        ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells)) := by
    ext u
    simp only [reserved, Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
    tauto
  exact hWhole ▸ hTile

end StraightMovieBridge

end ContinuousRectangleTilings

end

/-! Enumerate the actual sources for unary parking. Throughout the
sequence every stationary footprint is either the unchanged original
or its one prescribed translation. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
  {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
  {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}





theorem unaryOrder_eq_iff {p q : ι} (hp : p ∈ I) (hq : q ∈ I) :
    unaryOrder I p = unaryOrder I q ↔ p = q := by
  simp only [unaryOrder, dif_pos hp, dif_pos hq]
  constructor
  · intro h
    exact congrArg Subtype.val (I.equivFin.injective (Fin.ext h))
  · rintro rfl
    rfl

theorem unaryOrder_pick (k : ℕ) (hk : k < I.card) :
    ∃! p, p ∈ I ∧ unaryOrder I p = k := by
  let q := I.equivFin.symm ⟨k, hk⟩
  have hq : unaryOrder I q.val = k := by
    simp only [unaryOrder, dif_pos q.property, Subtype.coe_eta, q, Equiv.apply_symm_apply]
  refine ⟨q.val, ⟨q.property, hq⟩, ?_⟩
  intro p hp
  exact (unaryOrder_eq_iff hp.1 q.property).mp (hp.2.trans hq.symm)











end ContinuousRectangleTilings.FixedRunParking

end

/-! The successive unary slots keep the exact old-or-parked footpoint
of every other channel. Their two positive connector families can then
be inserted as one literal union. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open StraightMovieBridge
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {arrival : ℤ} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)







theorem continuing_readback (p : ↥I) :
    continuingCollectorLanes Finset.univ D.X (fun q => (index (C := C) (hCount := hCount) q).val)
      Finset.univ D.Y (fun q => (index (C := C) (hCount := hCount) q).val) (unaryOrder I p.val) =
      (I.erase p.val).biUnion (fun q => (R.state (unaryOrder I) (unaryOrder I p.val) q).footprint.finsetCells) := by
  let k := unaryOrder I p.val
  ext u
  simp only [continuingCollectorLanes, index, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, D.Xfoot, D.Yfoot]
  change (∃ q : ↥I, k < unaryOrder I q.val ∧ u ∈ (source q.val).footprint.finsetCells) ∨
    (∃ q : ↥I, unaryOrder I q.val < k ∧ u ∈ (R.parked q.val).footprint.finsetCells) ↔
      ∃ q, (q ≠ p.val ∧ q ∈ I) ∧ u ∈ (R.state (unaryOrder I) k q).footprint.finsetCells
  constructor
  · rintro (⟨q, hq, hu⟩ | ⟨q, hq, hu⟩)
    · have hne : q.val ≠ p.val := by
        intro he
        rw [he] at hq
        exact (lt_irrefl _ hq).elim
      exact ⟨q.val, ⟨hne, q.property⟩, by simpa only [state, if_neg (not_lt_of_gt hq)] using hu⟩
    · have hne : q.val ≠ p.val := by
        intro he
        rw [he] at hq
        exact (lt_irrefl _ hq).elim
      exact ⟨q.val, ⟨hne, q.property⟩, by simpa only [state, if_pos hq] using hu⟩
  · rintro ⟨q, ⟨hne, hq⟩, h⟩
    rcases lt_trichotomy (unaryOrder I q) k with hlt | he | hgt
    · exact Or.inr ⟨⟨q, hq⟩, hlt, by simpa only [state, if_pos hlt] using h⟩
    · exact (hne ((unaryOrder_eq_iff hq p.property).mp he)).elim
    · exact Or.inl ⟨⟨q, hq⟩, hgt, by simpa only [state, if_neg (not_lt_of_gt hgt)] using h⟩

theorem active_readback (p : ↥I) :
    activeCollectorClips Finset.univ D.X (fun q => (index (C := C) (hCount := hCount) q).val)
      Finset.univ D.Y (fun q => (index (C := C) (hCount := hCount) q).val) (unaryOrder I p.val) =
      (D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells := by
  have pick (q : ↥I) : unaryOrder I p.val = unaryOrder I q.val ↔ q = p := by
    rw [unaryOrder_eq_iff p.property q.property, eq_comm]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  ext u
  simp only [activeCollectorClips, index, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, pick, exists_eq_left]

theorem tile_ordered_slots (physical : Finset (Site 3))
    (hStep : ∀ p : ↥I,
      let k := unaryOrder I p.val
      let raw := (I.erase p.val).biUnion (fun q => (R.state (unaryOrder I) k q).footprint.finsetCells)
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
        (ambient.finsetCells \ (physical ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) :
    FiniteRegionTiling P (extrudedRegion movie start C.height (ambient.finsetCells \ physical) \
      ((Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells))) := by
  have hArrive (p : ↥I) : (D.X p).arrival = (C.cell (index (C := C) (hCount := hCount) p).val).lower :=
    congrArg PeriodicMovieClip.start (D.arrivalExact p)
  have hSizeX (p : ↥I) : (D.X p).arrivalWidth ≤ (C.cell (index (C := C) (hCount := hCount) p).val).width := by
    have he : (D.X p).arrivalWidth = D.before p := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    rw [he]
    exact (Nat.le_add_right _ _).trans (D.slotWidth p)
  have hSizeY (p : ↥I) : (D.Y p).outgoing.width ≤ (C.cell (index (C := C) (hCount := hCount) p).val).width := by
    have he : (D.Y p).outgoing.width = D.after p := congrArg PeriodicMovieClip.width (D.departingExact p)
    rw [he]
    exact (Nat.le_add_left _ _).trans (D.slotWidth p)
  apply tile_twoEndedCollector_residual C ambient.finsetCells physical Finset.univ D.X index Finset.univ D.Y index
    (fun p _ => D.beforeCut p) (fun p _ => hArrive p) (fun p _ => hSizeX p)
    (fun p _ => D.afterCut p) (fun p _ => D.finalCut p) (fun p _ => hSizeY p)
  intro k hk
  obtain ⟨p, ⟨hp, he⟩, _⟩ := unaryOrder_pick (I := I) k (hCount ▸ hk)
  let q : ↥I := ⟨p, hp⟩
  have hq : unaryOrder I q.val = k := he
  rw [← hq, D.continuing_readback q, D.active_readback q]
  exact hStep q



end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

end

/-! A gap between two exact source ports at the same movie face is a
genuine projected gap. A positive periodic support is at least one period. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
  {U : Finset (Site 4)}



theorem one_period_le_normalLength
    (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (M : ℕ) ≤ (S.asPeriodicMovieClip p).normalLength := by
  let C := S.asPeriodicMovieClip p
  have hPos : 0 < (C.normalLength : ℤ) := by
    rw [C.normalLength_cast]
    change (0 : ℤ) < (S.box p).upper (movie.succAbove (S.clipNormal p)) -
      (S.box p).lower (movie.succAbove (S.clipNormal p))
    rw [S.clipNormal_eq]
    exact sub_pos.mpr (S.normal_pos p)
  exact Nat.le_of_dvd (Int.natCast_pos.mp hPos) C.normalLength_dvd

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! The parking hypotheses follow from the unchanged exposed machine
ports and the actual margins of their shared room. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ}
  {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper countBound forward U)



theorem orientedParkingClip_normal_lower (p : Fin T.count) :
    (M : ℤ) ≤ (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal -
      (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal := by
  have h := Int.ofNat_le.mpr (T.one_period_le_normalLength p)
  change (M : ℤ) ≤ ((T.asPeriodicMovieClip p).normalLength : ℤ) at h
  rw [PeriodicMovieClip.normalLength_cast] at h
  exact h

theorem stationaryUnaryRod_of_interior
    (A : HalfOpenLatticeBox 3) (minimum minWidth rawBound clearance : ℕ)
    (hMinimum : 0 < minimum) (hShortMinimum : minimum ≤ minWidth) (hPeriodMinimum : minimum ≤ (M : ℕ))
    (hBound : upper ≤ rawBound) (hClearance : 0 < clearance)
    (hWidth : ∀ p j, j ≠ T.normal p → (minWidth : ℤ) ≤ (T.box p).upper j - (T.box p).lower j)
    (hWalls : ∀ p j, A.lower j + (clearance : ℤ) ≤ (T.footprint p).lower j ∧
      (T.footprint p).upper j + (clearance : ℤ) ≤ A.upper j) (p : Fin T.count) :
    StationaryUnaryRod A (T.orientedParkingClip p) minimum rawBound clearance := by
  let X := T.orientedParkingClip p
  have hMargin (j : Fin 3) : A.lower j + (clearance : ℤ) ≤ X.footprint.lower j ∧
      X.footprint.upper j + (clearance : ℤ) ≤ A.upper j := hWalls p j
  have hW (j : Fin 3) : (minimum : ℤ) ≤ X.footprint.upper j - X.footprint.lower j := by
    by_cases h : j = X.normal
    · subst j
      exact (Int.ofNat_le.mpr hPeriodMinimum).trans (T.orientedParkingClip_normal_lower p)
    · exact (Int.ofNat_le.mpr hShortMinimum).trans (T.orientedParkingClip_short_lower minWidth hWidth p j h)
  have hCL : 0 < (clearance : ℤ) := Int.ofNat_lt.mpr hClearance
  have hNest : X.footprint.IsNestedIn A := by
    intro j
    obtain ⟨hLo, hHi⟩ := hMargin j
    have h := hW j
    exact ⟨by omega, by omega, by omega⟩
  have hLo := (hMargin X.normal).1
  have hHi := (hMargin X.normal).2
  have hNormalLo : (clearance : ℤ) ≤ X.footprint.lower X.normal - A.lower X.normal := by omega
  have hNormalHi : (clearance : ℤ) ≤ A.upper X.normal - X.footprint.upper X.normal := by omega
  have hNonspan : A.lower X.normal < X.footprint.lower X.normal := by omega
  exact ⟨hNest, hW,
    (fun j hj => (T.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hBound)),
    (fun j _ => hMargin j), ⟨Or.inr hNormalLo, Or.inr hNormalHi⟩, Or.inl hNonspan⟩

theorem orientedParkingClip_no_wall_contact
    (A : HalfOpenLatticeBox 3) (clearance : ℕ) (hClearance : 0 < clearance)
    (hWalls : ∀ p j, A.lower j + (clearance : ℤ) ≤ (T.footprint p).lower j ∧
      (T.footprint p).upper j + (clearance : ℤ) ≤ A.upper j)
    (p : Fin T.count) (j : Fin 3) :
    (T.orientedParkingClip p).footprint.lower j ≠ A.lower j ∧
      (T.orientedParkingClip p).footprint.upper j ≠ A.upper j := by
  have hPos : 0 < (clearance : ℤ) := Int.ofNat_lt.mpr hClearance
  obtain ⟨hl, hu⟩ : A.lower j + (clearance : ℤ) ≤ (T.orientedParkingClip p).footprint.lower j ∧
      (T.orientedParkingClip p).footprint.upper j + (clearance : ℤ) ≤ A.upper j := hWalls p j
  exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Read the literal stationary columns of every subwindow of the machine. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

private theorem mem_box_of_slice (Q : HalfOpenLatticeBox 4) (movie : Fin 4) (v : Site 4) :
    v ∈ Q.finsetCells ↔
      (Q.lower movie ≤ v movie ∧ v movie < Q.upper movie) ∧
      Fin.removeNth movie v ∈ (projectedLatticeBox Q movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
  · rintro ⟨h₀, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact h₀
    · exact h k

theorem stationary_machine_columns (W : ScheduledMovieRealization S) (hLen : 0 < length)
    (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0) :
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := S.time.active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 ∧
    ∀ t : ℤ, ∀ H : ℕ, S.time.lo ≤ t → t + (H : ℤ) ≤ S.time.lo + (length : ℤ) →
      W.wrappedPhysical ∩ extrudedRegion movie t H base = extrudedRegion movie t H physical := by
  intro base physical
  have hBounds := S.time.within
  obtain ⟨_, _, hNeutral⟩ := stationaryMovieInterval_exact A I B movie S.time.lo length S.time.active
    S.time.active_subset hLen ⟨by omega, by omega⟩ S.time.active_exact hZero
  refine ⟨hNeutral, ?_⟩
  intro t H ht hH
  ext u
  have hEq : W.rawPhysical ∩ extrudedRegion movie t H base = extrudedRegion movie t H physical := by
    ext v
    simp only [rawPhysical, physical, Finset.mem_biUnion, Finset.mem_inter, mem_extrudedRegion]
    constructor
    · rintro ⟨⟨p, hp, hbox⟩, hl, hu, _⟩
      obtain ⟨hv, hq⟩ := (mem_box_of_slice (B p) movie v).mp hbox
      exact ⟨hl, hu, p, (S.time.active_exact p hp _ (ht.trans hl) (hu.trans_le hH)).mp hv, hq⟩
    · rintro ⟨hl, hu, p, hp, hq⟩
      have hi := S.time.active_subset hp
      have hb : movie.removeNth v ∈ base :=
        (show (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) from
          fun j => hRaw p hi (movie.succAbove j)).finsetCells_subset hq
      exact ⟨⟨p, hi, (mem_box_of_slice (B p) movie v).mpr
        ⟨(S.time.active_exact p hi _ (ht.trans hl) (hu.trans_le hH)).mpr hp, hq⟩⟩, hl, hu, hb⟩
  rw [← hEq, Finset.mem_inter, Finset.mem_inter]
  refine ⟨?_, fun ⟨hR, hS⟩ => ⟨W.raw_subset_wrapped hR, hS⟩⟩
  rintro ⟨hW, hS⟩
  refine ⟨?_, hS⟩
  by_contra hR
  have hOut := W.reserveDifference_subset_outside (Finset.mem_sdiff.mpr ⟨hW, hR⟩)
  obtain ⟨hl, hu, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp hS
  rcases Finset.mem_union.mp hOut with h | h
  · have hp := ((mem_extrudedRegion _ _ _ _ u).mp h).2.1
    have he := S.leftHeight_end
    omega
  · have hp := ((mem_extrudedRegion _ _ _ _ u).mp h).1
    change S.time.lo + (length : ℤ) ≤ u movie at hp
    omega

/-- The original active machine inventory inherits the late transverse
wall and pair clearance, even though the latter was given in four axes. -/
theorem stationary_machine_geometry {g0 B0 G : ℕ}
    (hLen : 0 < length)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) :
    let K := S.time.active
    let base := projectedLatticeBox A movie
    let boxes := fun p => projectedLatticeBox (B p) movie
    (∀ p ∈ K, (boxes p).IsNestedIn base) ∧
    (∀ p ∈ K, ∀ j, (g0 : ℤ) ≤ (boxes p).upper j - (boxes p).lower j ∧
      (boxes p).upper j - (boxes p).lower j ≤ (B0 : ℤ)) ∧
    (∀ p ∈ K, ∀ j, ((boxes p).lower j = base.lower j ∨ (G : ℤ) ≤ (boxes p).lower j - base.lower j) ∧
      ((boxes p).upper j = base.upper j ∨ (G : ℤ) ≤ base.upper j - (boxes p).upper j)) ∧
    ((K : Set ι).Pairwise fun p q => (boxes p).SeparatedBy (boxes q) (G : ℤ)) := by
  intro K base boxes
  have hActive (p : ι) (hp : p ∈ K) :
      (B p).lower movie ≤ S.time.lo ∧ S.time.lo < (B p).upper movie :=
    (S.time.active_exact p (S.time.active_subset hp) S.time.lo le_rfl
      (lt_add_of_pos_right _ (Int.ofNat_lt.mpr hLen))).mpr hp
  refine ⟨fun p hp j => (hGeom p (S.time.active_subset hp)).nested (movie.succAbove j), ?_, ?_, ?_⟩
  · intro p hp j
    let h := hGeom p (S.time.active_subset hp)
    exact ⟨h.minimum_width (movie.succAbove j), h.projected_width_bound (S.time.active_nonrun p hp) j⟩
  · intro p hp j
    have h := (hGeom p (S.time.active_subset hp)).boundary_gaps (movie.succAbove j)
    rw [(kind p).base_gap_of_not_run (S.time.active_nonrun p hp) g0 G j] at h
    exact h
  · intro p hp q hq hn
    obtain ⟨j, hj⟩ := hSep (S.time.active_subset hp) (S.time.active_subset hq) hn
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · have hP := hActive p hp
      have hQ := hActive q hq
      have hG : 0 ≤ (G : ℤ) := Int.natCast_nonneg _
      rcases hj with h | h <;> omega
    · exact ⟨j, hj⟩

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Tile the actual center of a guarded machine. The bounded native
obstacles are the original stationary holes and the machine's unchanged
array footprints. The full-channel reserve is read on the same clock
as the collector, so sources outside that interval disappear there. -/

set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical BigOperators

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
    gap countBound maxWidth expansion a K}
  {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}

/-- The literal fixed native registry consists of actual active holes and
the exact live machine tracks. Its charge and geometry follow from their
original realizations. -/
theorem literal_machine_native_geometry
    (W : ScheduledMovieRealization S)
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) (hLen : 0 < H + middle + H)
    {g0 B0 G sourceWidth exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMachine : GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard)
    (minimum bound count : ℕ) (guard : ℤ) (hGuard : 0 ≤ guard)
    (hRoom : room.IsNestedIn (projectedLatticeBox A movie))
    (hRoomWall : ∀ j, (projectedLatticeBox A movie).lower j + guard ≤ room.lower j ∧
      room.upper j + guard ≤ (projectedLatticeBox A movie).upper j)
    (hRoomPhysical : ∀ p ∈ S.time.active, room.SeparatedBy (projectedLatticeBox (B p) movie) guard)
    (hGuardPhysical : guard ≤ (G : ℤ)) (hGuardTrack : guard ≤ (trackSpace : ℤ))
    (hMinPhysical : minimum ≤ g0) (hMinTrack : minimum ≤ scale)
    (hBoundPhysical : B0 ≤ bound) (hBoundTrack : scale * (M : ℕ) ≤ bound)
    (hCountPhysical : S.time.active.card + trackCount ≤ count) :
    let U := X.parts.middleInput
    let ambient := projectedLatticeBox A movie
    let phys := fun p => projectedLatticeBox (B p) movie
    let raw := (S.time.active.biUnion fun p => (phys p).finsetCells) ∪ U.footprintSupport
    let key := S.time.active.disjSum U.carriers
    let box := Sum.elim phys (fun p => arrayFootprint movie (U.atom p) scale)
    key.card ≤ count ∧
    (key.biUnion fun p => (box p).finsetCells) = raw ∧
    (∀ p ∈ key, (box p).IsNestedIn ambient) ∧
    (∀ p ∈ key, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (bound : ℤ)) ∧
    (∀ p ∈ key, ∀ j, ((box p).lower j = ambient.lower j ∨ guard ≤ (box p).lower j - ambient.lower j) ∧
      ((box p).upper j = ambient.upper j ∨ guard ≤ ambient.upper j - (box p).upper j)) ∧
    ((key : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) guard) ∧
    finiteRegionCharge (deleteAxisPalette P movie) (ambient.finsetCells \ raw) = 0 := by
  intro U ambient phys raw key box
  obtain ⟨hNested, hSizes, hWalls, hPair⟩ := stationary_machine_geometry (S := S) hLen hGeom hSep
  have hTrack : ∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).IsNestedIn room := by
    intro p hp j
    obtain ⟨hl, hu⟩ := (hMachine.2.1 p hp).2 j
    change room.lower j + (trackSpace : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).lower j at hl
    change (arrayFootprint movie (U.atom p) scale).upper j + (trackSpace : ℤ) ≤ room.upper j at hu
    have hspace : (0 : ℤ) ≤ trackSpace := Int.natCast_nonneg _
    have horder : (arrayFootprint movie (U.atom p) scale).lower j ≤
        (arrayFootprint movie (U.atom p) scale).upper j := by
      apply sub_nonneg.mp
      rw [arrayFootprint_width]
      positivity
    exact ⟨by omega, horder, by omega⟩
  obtain ⟨hCard, hUnion, hNest, hSize, hWall, hBoxes, hCharge⟩ :=
    U.nativeColumns_with_unchangedPhysical M hM ambient room S.time.active phys minimum bound count guard
      hMinTrack hBoundTrack hGuard ((Nat.add_le_add_left hMachine.1 _).trans hCountPhysical)
      hRoom hRoomWall hTrack (fun p hp q hq hne => (hMachine.2.2.1 hp hq hne).lower_gap hGuardTrack)
      hNested
      (fun p hp j => ⟨(Int.ofNat_le.mpr hMinPhysical).trans (hSizes p hp j).1,
        (hSizes p hp j).2.trans (Int.ofNat_le.mpr hBoundPhysical)⟩)
      (fun p hp j => ⟨(hWalls p hp j).1.imp_right (hGuardPhysical.trans ·),
        (hWalls p hp j).2.imp_right (hGuardPhysical.trans ·)⟩)
      (fun p hp q hq hne => (hPair hp hq hne).lower_gap hGuardPhysical) hRoomPhysical
  have hNeutral := (W.stationary_machine_columns hLen (fun p hp => (hGeom p hp).nested) hZero).1
  exact ⟨hCard, hUnion, hNest, hSize, hWall, hBoxes, hCharge hNeutral⟩





end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The actual machine ports are separated from the native collar
registry and from the outside parked columns. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical



/-- Use individual immutable live-track footprints as native obstacles.
The machine's own room is reserved only on the exterior slabs. -/
theorem GuardedParkingFace.clears_collar_registry
    {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    {face : ℤ} {upper countBound : ℕ} {forward : Bool} {cells : Finset (Site 4)}
    {S : LiteralMoviePorts M movie face upper countBound forward cells}
    {U : ArrayBoundary P movie scale} {minimum space : ℕ} {portGuard : ℤ}
    (hFace : GuardedParkingFace S U minimum space portGuard)
    (room : HalfOpenLatticeBox 3) (I : Finset ι) (old : ι → HalfOpenLatticeBox 3)
    (J : Finset κ) (parked : κ → PeriodicMovieClip M movie) (guard : ℤ)
    (hSource : ∀ p, (S.orientedParkingClip p).footprint.IsNestedIn room)
    (hTrack : ∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).IsNestedIn room)
    (hOld : ∀ p ∈ I, room.SeparatedBy (old p) guard)
    (hParked : ∀ p ∈ J, room.SeparatedBy (parked p).footprint guard)
    (hOldParked : ∀ p ∈ J, ∀ q ∈ I, (parked p).footprint.SeparatedBy (old q) guard)
    (hGuard : guard ≤ (space : ℤ)) :
    let native := I.disjSum U.carriers
    let column := Sum.elim old (fun p => arrayFootprint movie (U.atom p) scale)
    let registry := native.disjSum J
    let obstacle := Sum.elim column (fun p => (parked p).footprint)
    (∀ p, ∀ q ∈ registry, (S.orientedParkingClip p).footprint.SeparatedBy (obstacle q) guard) ∧
    (∀ p ∈ J, ∀ q ∈ native, (parked p).footprint.SeparatedBy (column q) guard) := by
  intro native column registry obstacle
  constructor
  · rintro p ((q | q) | q) hq
    · exact (hOld q (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hq))).subbox_left (hSource p)
    · exact (hFace.tracks p q (Finset.inr_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hq))).lower_gap hGuard
    · exact (hParked q (Finset.inr_mem_disjSum.mp hq)).subbox_left (hSource p)
  · rintro p hp (q | q) hq
    · exact hOldParked p hp q (Finset.inl_mem_disjSum.mp hq)
    · exact ((hParked p hp).subbox_left (hTrack q (Finset.inr_mem_disjSum.mp hq))).symm

end ContinuousRectangleTilings.ProjectedArray

end

/-! Read each checked unary slot in the whole collar. Earlier parked
lanes stay in the same projected columns through every local move. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

namespace FixedRunParking.UnaryParkingConnectors

theorem tile_original_collar_withStationary
    {ι κ σ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
    {R : FixedRunParking M movie ambient I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)
    (fixed : Finset σ) (lane : σ → PeriodicMovieClip M movie)
    (physical held : Finset (Site 3)) :
    let lanes := fixed.biUnion (fun q => (lane q).footprint.finsetCells)
    let bridges := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    (∀ p : ↥I,
      let k := unaryOrder I p.val
      let live := (I.erase p.val).disjSum fixed
      let source := Sum.elim (R.state (unaryOrder I) k) lane
      let raw := live.biUnion (fun q => (source q).footprint.finsetCells)
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
        (ambient.finsetCells \ ((physical ∪ held) ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) →
    FiniteRegionTiling P (extrudedRegion movie start C.height (ambient.finsetCells \ held) \
      (extrudedRegion movie start C.height (physical ∪ lanes) ∪ bridges)) := by
  intro lanes bridges hSlots
  have hStep (p : ↥I) :
      let k := unaryOrder I p.val
      let raw := (I.erase p.val).biUnion (fun q => (R.state (unaryOrder I) k q).footprint.finsetCells)
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
        (ambient.finsetCells \ (((physical ∪ lanes) ∪ held) ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells)) := by
    intro k raw
    have h := hSlots p
    dsimp only at h
    have hRaw : ((I.erase p.val).disjSum fixed).biUnion (fun q =>
        ((Sum.elim (R.state (unaryOrder I) k) lane) q).footprint.finsetCells) = raw ∪ lanes := by
      ext u
      simp only [Finset.mem_union, Finset.mem_biUnion, raw, lanes]
      constructor
      · rintro ⟨q | q, hq, hu⟩
        · exact Or.inl ⟨q, Finset.inl_mem_disjSum.mp hq, hu⟩
        · exact Or.inr ⟨q, Finset.inr_mem_disjSum.mp hq, hu⟩
      · rintro (⟨q, hq, hu⟩ | ⟨q, hq, hu⟩)
        · exact ⟨.inl q, Finset.inl_mem_disjSum.mpr hq, hu⟩
        · exact ⟨.inr q, Finset.inr_mem_disjSum.mpr hq, hu⟩
    change FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
      (ambient.finsetCells \ ((physical ∪ held) ∪
        ((I.erase p.val).disjSum fixed).biUnion (fun q =>
          ((Sum.elim (R.state (unaryOrder I) k) lane) q).footprint.finsetCells))) \ _) at h
    rw [hRaw] at h
    simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using h
  have h := D.tile_ordered_slots ((physical ∪ lanes) ∪ held) hStep
  have hRead :
      extrudedRegion movie start C.height (ambient.finsetCells \ ((physical ∪ lanes) ∪ held)) \ bridges =
      extrudedRegion movie start C.height (ambient.finsetCells \ held) \
        (extrudedRegion movie start C.height (physical ∪ lanes) ∪ bridges) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
    tauto
  exact hRead ▸ h

end FixedRunParking.UnaryParkingConnectors



end ContinuousRectangleTilings

end

/-! Read the collector-length bridges inside their original unary
collars, where the shorter positive construction already applies. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

theorem FiniteRegionTiling.replace_reserve_with_same_movie_window
    {P : Finset (Box 4)} (movie : Fin 4) (start : ℤ) (height : ℕ) (base : Finset (Site 3))
    (physical auxiliary original replacement : Finset (Site 4))
    (hSame : original.filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)) =
      replacement.filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)))
    (h : FiniteRegionTiling P (extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ original))) :
    FiniteRegionTiling P (extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ replacement)) := by
  have he : extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ original) =
      extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ replacement) := by
    ext u
    by_cases hs : start ≤ u movie ∧ u movie < start + (height : ℤ)
    · have hm := Finset.ext_iff.mp hSame u
      simp only [Finset.mem_filter, hs, and_true] at hm
      simp only [Finset.mem_sdiff, Finset.mem_union, hm]
    · simp only [Finset.mem_sdiff, mem_extrudedRegion]
      exact ⟨fun hu => (hs ⟨hu.1.1, hu.1.2.1⟩).elim, fun hu => (hs ⟨hu.1.1, hu.1.2.1⟩).elim⟩
  exact he ▸ h

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}

theorem tile_collar_with_extendedArrivals
    (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)
    (Y : ↥I → StraightMovieBridge M movie)
    (fixed held : Finset (Site 3))
    (hRead : (Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => u movie < finish) =
      (Finset.univ.biUnion fun p => (D.Y p).cells).filter (fun u => u movie < finish)) :
    let slab := extrudedRegion movie start C.height (ambient.finsetCells \ held)
    let columns := extrudedRegion movie start C.height fixed
    let before := Finset.univ.biUnion fun p => (D.X p).cells
    FiniteRegionTiling P (slab \ (columns ∪ (before ∪ Finset.univ.biUnion fun p => (D.Y p).cells))) →
    FiniteRegionTiling P (slab \ (columns ∪ (before ∪ Finset.univ.biUnion fun p => (Y p).cells))) := by
  intro slab columns before hTile
  have hEnd : start + (C.height : ℤ) = finish := by have := C.height_cast; omega
  have hEq : (Finset.univ.biUnion fun p => (D.Y p).cells).filter
      (fun u => start ≤ u movie ∧ u movie < start + (C.height : ℤ)) =
      (Finset.univ.biUnion fun p => (Y p).cells).filter
        (fun u => start ≤ u movie ∧ u movie < start + (C.height : ℤ)) := by
    rw [hEnd]
    ext u
    have h := Finset.ext_iff.mp hRead u
    simp only [Finset.mem_filter] at h ⊢
    tauto
  have hTile' : FiniteRegionTiling P (slab \ ((columns ∪ before) ∪ Finset.univ.biUnion fun p => (D.Y p).cells)) := by
    simpa only [Finset.union_assoc] using hTile
  have h := hTile'.replace_reserve_with_same_movie_window movie start C.height
    (ambient.finsetCells \ held) columns before
    (Finset.univ.biUnion fun p => (D.Y p).cells) (Finset.univ.biUnion fun p => (Y p).cells) hEq
  simpa only [Finset.union_assoc] using h

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings

end

/-! Build the positive unary collar from all its actual slots and keep the entire
original stationary reserve, including earlier parked connectors. -/

set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_uniform_groupedUnaryCollar_withStationary_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → capMinimum ≤ pad →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ fine : ℕ+,
    (M : ℕ) ∣ (fine : ℕ) ∧
    let growth := C + 2 * (fine : ℕ)
    let rim := 3 * (fine : ℕ) + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C fine pad depth) (rim + growth)
    let separation := 1 + growth + growth
    let need (axis : Fin 3) := max C (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis))
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    let srcGap := max (guard + (growth : ℤ)) (separation : ℤ)
    ∀ {ι κ σ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish : ℤ}
      (R : FixedRunParking M movie A I source J obstacle gap margin)
      (chron : LiteralMovieChronology start finish M) (hCount : chron.count = I.card)
      (D : FixedRunParking.UnaryParkingConnectors (P := P) R chron hCount finish minWidth)
      (residue : Site 3) (active : Finset κ) (physical held : Finset (Site 3))
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let grouped := active.biUnion (fun i => (obstacle i).finsetCells)
    clearance ≤ margin → srcGap ≤ (gap : ℤ) →
    (∀ j, A.lower j ≤ A.upper j) →
    I.card + fixed.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, (source q).footprint.IsNestedIn A) →
    (∀ q ∈ I, ∀ j, (C : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = A.lower n ∨ (source q).footprint.upper n = A.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper n - (source q).footprint.lower n) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j ∧
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (rawBound : ℤ)) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, A.lower j + (clearance : ℤ) ≤ (source q).footprint.lower j ∧
      (source q).footprint.upper j + (clearance : ℤ) ≤ A.upper j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = A.lower n ∨ (clearance : ℤ) ≤ (source q).footprint.lower n - A.lower n) ∧
      ((source q).footprint.upper n = A.upper n ∨ (clearance : ℤ) ≤ A.upper n - (source q).footprint.upper n)) →
    (∀ q ∈ I, let n := (source q).normal
      A.lower n < (source q).footprint.lower n ∨ (source q).footprint.upper n < A.upper n) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) srcGap) →
    (∀ u ∈ fixed, StationaryUnaryRod A (fixedClip u) C rawBound clearance) →
    (∀ u ∈ fixed, let n := (fixedClip u).normal
      ((fixedClip u).footprint.lower n = A.lower n ∨ (fixedClip u).footprint.upper n = A.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper n - (fixedClip u).footprint.lower n) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint srcGap) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) srcGap) →
    (∀ p : ↥I, need (source p.val).normal ≤ (chron.cell (FixedRunParking.unaryOrder I p.val)).width) →
    (∀ axis, (height + 2 * ((pad : ℤ) + (M : ℤ))) ≤ A.upper axis - A.lower axis) →
    (∀ j, max width (fine : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ guard ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ guard ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) guard) →
    physical ∪ held ⊆ grouped →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) (grouped \ (physical ∪ held)) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ (physical ∪ held)) = 0 →
    ∀ (Y : ↥I → StraightMovieBridge M movie),
      (Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => u movie < finish) =
        (Finset.univ.biUnion fun p => (D.Y p).cells).filter (fun u => u movie < finish) →
    let fixedRaw := fixed.biUnion (fun q => (fixedClip q).footprint.finsetCells)
    FiniteRegionTiling P (extrudedRegion movie start chron.height (A.finsetCells \ held) \
      (extrudedRegion movie start chron.height (physical ∪ fixedRaw) ∪
        ((Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (Y p).cells)))) := by
  obtain ⟨threshold, hThreshold, solve⟩ := hP.exists_uniform_groupedUnaryProcessor_withStationary_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hDM
  obtain ⟨minPort, minPhysical, C, hPort, hPhysicalMin, hC, hCM, solve⟩ := solve M hM hDM
  refine ⟨minPort, minPhysical, C, hPort, hPhysicalMin, hC, hCM, ?_⟩
  intro a ha haM
  obtain ⟨capMin, fineMin, hCap, hFine, solve⟩ := solve a ha haM
  refine ⟨capMin, fineMin, hCap, hFine, ?_⟩
  intro rawBound minWidth pad hMin hPad
  obtain ⟨moveGap, depth, mesh, fine, hFinePer, solve⟩ := solve rawBound minWidth pad hMin hPad
  refine ⟨moveGap, depth, mesh, fine, hFinePer, ?_⟩
  intro growth rim clearance separation need physicalBound nativeCount sourceCount
  obtain ⟨guard, width, height, hGuard, hWidth, hHeight, solve⟩ := solve physicalBound nativeCount sourceCount
  refine ⟨guard, width, height, hGuard, hWidth, hHeight, ?_⟩
  intro srcGap ι κ σ A I source J obstacle gap margin start finish R chron hCount D residue active physical held
    fixed fixedClip registered grouped hClear hGap hOrder hSourceCount hNativeCount hActive
    hSourceNest hSourceSize hContactSource hSourceWidth hSourceWalls hNormal hNonspan hSourcePair hSourceOld
    hFixed hContactFixed hRegistered hFixedPair hFixedNative hSlot hHeightRoom hWidthRoom
    hNativeNest hNativeSize hNativeWalls hNativePair hPhysical hPatch hZero Y hRead fixedRaw
  have hTile := D.tile_original_collar_withStationary fixed fixedClip physical held (fun p =>
    solve R chron hCount D p residue active (physical ∪ held) fixed fixedClip registered
      hClear hGap hOrder hSourceCount hNativeCount hActive hSourceNest hSourceSize hContactSource hSourceWidth
      hSourceWalls hNormal hNonspan hSourcePair hSourceOld hFixed hContactFixed hRegistered hFixedPair hFixedNative
      (hSlot p) (hHeightRoom _) (fun j _ => hWidthRoom j)
      hNativeNest hNativeSize hNativeWalls hNativePair hPhysical hPatch hZero)
  exact D.tile_collar_with_extendedArrivals Y (physical ∪ fixedRaw) held hRead hTile

end ContinuousRectangleTilings

end

/-! Run the positive grouped unary solver on the literal guarded machine
ports, its exact live array and physical columns, and real parked lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 17000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

theorem exists_uniform_positiveGroupedMachineCollar_four_p2mProof_7e71569e5cd9 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → capMinimum ≤ pad →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ fine : ℕ+,
    (M : ℕ) ∣ (fine : ℕ) ∧
    let growth := C + 2 * (fine : ℕ)
    let rim := 3 * (fine : ℕ) + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C fine pad depth) (rim + growth)
    let separation := 1 + growth + growth
    let need (axis : Fin 3) := max C (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis))
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    let srcGap := max (guard + (growth : ℤ)) (separation : ℤ)
    ∀ {ι κ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top H middle gap countBound maxWidth expansion oldA K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
        gap countBound maxWidth expansion oldA K}
      (W : ScheduledMovieRealization S) {scale : ℕ} {room : HalfOpenLatticeBox 3}
      {L R : ArrayBoundary P movie scale}
      (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
      {face : ℤ} {portUpper portCount : ℕ} {forward : Bool} {ports : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face portUpper portCount forward ports)
      {Q : EventInterval} (J fixed : Finset κ) (parked : κ → PeriodicMovieClip M movie)
      {parkGap parkMargin slotNeed : ℕ},
    let base := projectedLatticeBox A movie
    let U := X.parts.middleInput
    let old := fun p => projectedLatticeBox (B p) movie
    let native := S.time.active.disjSum U.carriers
    let column := Sum.elim old (fun p => arrayFootprint movie (U.atom p) scale)
    let registry := native.disjSum J
    let obstacle := Sum.elim column (fun p => (parked p).footprint)
    let physical := S.time.active.biUnion fun p => (old p).finsetCells
    let fixedRaw := fixed.biUnion (fun q => (parked q).footprint.finsetCells)
    ∀ (plan : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) T base registry obstacle Q
      Q.upper parkGap parkMargin minWidth slotNeed)
      (residue : Site 3) (g0 B0 G sourceWidth exportBound trackSpace trackCount : ℕ) (portGuard : ℤ),
    0 < H + middle + H →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard →
    GuardedParkingFace T U sourceWidth trackSpace portGuard →
    (∀ p, (T.orientedParkingClip p).footprint.IsNestedIn room) →
    room.IsNestedIn base →
    (∀ j, base.lower j + max guard (clearance : ℤ) ≤ room.lower j ∧
      room.upper j + max guard (clearance : ℤ) ≤ base.upper j) →
    (∀ p ∈ S.time.active, room.SeparatedBy (old p) srcGap) →
    (∀ p ∈ J, room.SeparatedBy (parked p).footprint srcGap) →
    (∀ p ∈ J, ∀ q ∈ S.time.active, (parked p).footprint.SeparatedBy (old q) srcGap) →
    srcGap ≤ (trackSpace : ℤ) → (separation : ℤ) ≤ portGuard → guard ≤ (G : ℤ) →
    minimumPhysical ≤ g0 → minimumPhysical ≤ scale → B0 ≤ physicalBound →
    scale * (M : ℕ) ≤ physicalBound → S.time.active.card + trackCount ≤ nativeCount →
    max C minimumPort ≤ sourceWidth → portUpper ≤ rawBound →
    clearance ≤ parkMargin → srcGap ≤ (parkGap : ℤ) → T.count + fixed.card ≤ sourceCount →
    fixed ⊆ J →
    (∀ p ∈ fixed, StationaryUnaryRod base (parked p) C rawBound clearance) →
    (∀ p ∈ fixed, let n := (parked p).normal
      ((parked p).footprint.lower n = base.lower n ∨ (parked p).footprint.upper n = base.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (parked p).footprint.upper n - (parked p).footprint.lower n) →
    ((fixed : Set κ).Pairwise fun p q => (parked p).footprint.SeparatedBy (parked q).footprint srcGap) →
    (∀ j, need j ≤ slotNeed) →
    (∀ j, height + 2 * ((pad : ℤ) + (M : ℤ)) ≤ base.upper j - base.lower j) →
    (∀ j, max width (fine : ℤ) ≤ base.upper j - base.lower j) →
    FiniteRegionTiling P (extrudedRegion movie Q.lower Q.width (base.finsetCells \ U.footprintSupport) \
      (extrudedRegion movie Q.lower Q.width (physical ∪ fixedRaw) ∪
        ((Finset.univ.biUnion fun p => (plan.steps.X p).cells) ∪ (Finset.univ.biUnion fun p => (plan.steps.Y p).cells)))) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_uniform_groupedUnaryCollar_withStationary_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hPeriod
  obtain ⟨minPort, minPhysical, C, hPort, hPhysical, hC, hCM, fill⟩ := fill M hM hPeriod
  refine ⟨minPort, minPhysical, C, hPort, hPhysical, hC, hCM, ?_⟩
  intro a ha haM
  obtain ⟨capMin, fineMin, hCap, hFine, fill⟩ := fill a ha haM
  refine ⟨capMin, fineMin, hCap, hFine, ?_⟩
  intro rawBound minWidth pad hMin hPad
  obtain ⟨moveGap, depth, mesh, fine, hFinePeriod, fill⟩ := fill rawBound minWidth pad hMin hPad
  refine ⟨moveGap, depth, mesh, fine, hFinePeriod, ?_⟩
  intro growth rim clearance separation need physicalBound nativeCount sourceCount
  obtain ⟨guard, width, height, hGuard, hWidth, hHeight, solve⟩ := fill physicalBound nativeCount sourceCount
  refine ⟨guard, width, height, hGuard, hWidth, hHeight, ?_⟩
  intro srcGap ι κ _ A I B kind bottom top H middle gap countBound maxWidth expansion oldA K S W scale room L R X
    face portUpper portCount forward ports T Q J fixed parked parkGap parkMargin slotNeed
    base U old native column registry obstacle physical fixedRaw plan residue g0 B0 G sourceWidth exportBound trackSpace
    trackCount portGuard hLen hGeom hSep hZero hMachine hFace hSourceRoom hRoom hRoomWall hRoomOld hRoomParked
    hOldParked hTrackGap hPortGap hOldGap hMinOld hMinTrack hMaxOld hMaxTrack hCountNative hSourceMin hSourceMax
    hMargin hGap hCountSource hFixedSub hFixed hContact hFixedPair hNeed hLong hWide
  have hSrcGuard : guard ≤ srcGap := (le_add_of_nonneg_right (Int.natCast_nonneg growth)).trans (le_max_left _ _)
  have hRoomWalls (g : ℤ) (hg : g ≤ max guard (clearance : ℤ)) (j : Fin 3) :
      base.lower j + g ≤ room.lower j ∧ room.upper j + g ≤ base.upper j :=
    ⟨(add_le_add_right hg _).trans (hRoomWall j).1, (add_le_add_right hg _).trans (hRoomWall j).2⟩
  have hTrack : ∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).IsNestedIn room := by
    intro p hp j
    obtain ⟨hl, hu⟩ := (hMachine.2.1 p hp).2 j
    change room.lower j + (trackSpace : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).lower j at hl
    change (arrayFootprint movie (U.atom p) scale).upper j + (trackSpace : ℤ) ≤ room.upper j at hu
    have hspace : (0 : ℤ) ≤ trackSpace := Int.natCast_nonneg _
    have horder : (arrayFootprint movie (U.atom p) scale).lower j ≤
        (arrayFootprint movie (U.atom p) scale).upper j := by
      apply sub_nonneg.mp
      rw [arrayFootprint_width]
      positivity
    exact ⟨by omega, horder, by omega⟩
  obtain ⟨hOldCount, hNativeUnion, hNativeNest, hNativeSize, hNativeWall, hNativePair, hNativeCharge⟩ :=
    W.literal_machine_native_geometry X hM hLen hGeom hSep hZero hMachine minPhysical physicalBound nativeCount
      guard hGuard.le hRoom (hRoomWalls guard (le_max_left _ _))
      (fun p hp => (hRoomOld p hp).lower_gap hSrcGuard) hOldGap (hSrcGuard.trans hTrackGap)
      hMinOld hMinTrack hMaxOld hMaxTrack hCountNative
  obtain ⟨hSourceClear, hFixedClear⟩ := hFace.clears_collar_registry room S.time.active old J parked srcGap hSourceRoom
    hTrack hRoomOld hRoomParked hOldParked hTrackGap
  have hClearance : 0 < clearance := by
    have hh : 0 < rim + growth := by dsimp [rim]; omega
    exact hh.trans_le (le_max_right _ _)
  have hPortWalls (p : Fin T.count) (j : Fin 3) : base.lower j + (clearance : ℤ) ≤ (T.footprint p).lower j ∧
      (T.footprint p).upper j + (clearance : ℤ) ≤ base.upper j := by
    have h := hSourceRoom p j
    exact ⟨(hRoomWalls clearance (le_max_right _ _) j).1.trans h.1,
      (add_le_add_left h.2.2 _).trans (hRoomWalls clearance (le_max_right _ _) j).2⟩
  have hRods (p : Fin T.count) := T.stationaryUnaryRod_of_interior base C sourceWidth rawBound clearance hC
    ((le_max_left _ _).trans hSourceMin) hCM hSourceMax hClearance (fun p j hj => (hFace.widths p j hj).1) hPortWalls p
  let inl : ι ⊕ ArrayCarrier P ↪ (ι ⊕ ArrayCarrier P) ⊕ κ := ⟨Sum.inl, Sum.inl_injective⟩
  let active := native.map inl
  have hGroup : (active.biUnion fun p => (obstacle p).finsetCells) = physical ∪ U.footprintSupport := by
    calc
      _ = (native.biUnion fun p => (column p).finsetCells) := by
        ext u
        simp only [active, Finset.mem_biUnion, Finset.mem_map]
        exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hu⟩ => ⟨p, hp, hu⟩, fun ⟨p, hp, hu⟩ => ⟨inl p, ⟨p, hp, rfl⟩, hu⟩⟩
      _ = _ := hNativeUnion
  have hActiveSub : active ⊆ registry := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.inl_mem_disjSum.mpr hq
  have hActiveCount : active.card ≤ nativeCount := by simpa only [active, Finset.card_map] using hOldCount
  have hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
      ((active.biUnion fun p => (obstacle p).finsetCells) \ (physical ∪ U.footprintSupport)) := by
    rw [hGroup, Finset.sdiff_self]
    exact FiniteRegionTiling.empty _
  have hTile := solve plan.parking plan.chronology plan.count plan.steps residue active physical U.footprintSupport
    fixed parked Sum.inr hMargin hGap (fun j => (hRoom j).1.trans ((hRoom j).2.1.trans (hRoom j).2.2))
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hCountSource)
    hActiveCount hActiveSub (fun p _ => (hRods p).nested) (fun p _ => (hRods p).minWidth)
    (fun p _ h => by
      obtain ⟨hl, hr⟩ := T.orientedParkingClip_no_wall_contact base clearance hClearance hPortWalls p
        (T.orientedParkingClip p).normal
      exact (hl (h.resolve_right hr)).elim)
    (fun p _ j hj => ⟨(Int.ofNat_le.mpr ((le_max_right _ _).trans hSourceMin)).trans
      (T.orientedParkingClip_short_lower sourceWidth (fun p j hj => (hFace.widths p j hj).1) p j hj),
      (hRods p).maxWidth j hj⟩)
    (fun p _ => (hRods p).transverse) (fun p _ => (hRods p).normal) (fun p _ => (hRods p).nonspan)
    (fun _ _ _ _ hne => (hFace.pair hne).lower_gap hPortGap) (fun p _ q hq => hSourceClear p q hq)
    hFixed hContact (fun p hp => ⟨Finset.inr_mem_disjSum.mpr (hFixedSub hp), rfl⟩) hFixedPair
    (fun p hp q hq => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
      exact hFixedClear p (hFixedSub hp) r hr)
    (fun p => (hNeed _).trans (plan.slot_width _ (plan.count.symm ▸ FixedRunParking.unaryOrder_lt p.property)))
    hLong hWide
    (fun p hp => by obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp; exact hNativeNest q hq)
    (fun p hp => by obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp; exact hNativeSize q hq)
    (fun p hp => by obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp; exact hNativeWall q hq)
    (fun p hp q hq hne => by
      obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
      exact hNativePair hp' hq' (fun h => hne (congrArg inl h)))
    (hGroup.symm ▸ Finset.Subset.refl _) hPatch hNativeCharge plan.steps.Y rfl
  have hHeightEq : plan.chronology.height = Q.width :=
    Int.ofNat_inj.mp (plan.chronology.height_cast.trans Q.width_cast.symm)
  simpa only [hHeightEq] using hTile

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_uniform_positiveGroupedMachineCollar_four_p2mProof_7e71569e5cd9 := @ContinuousRectangleTilings.ProjectedArray.exists_uniform_positiveGroupedMachineCollar_four_p2mProof_7e71569e5cd9
