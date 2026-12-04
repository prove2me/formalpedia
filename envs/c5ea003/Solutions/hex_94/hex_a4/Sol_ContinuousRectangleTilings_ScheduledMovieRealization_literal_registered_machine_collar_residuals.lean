-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.literal_registered_machine_collar_residuals
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:17:29.178866+00:00
-- url     : https://prove2.me/submissions/a2a0bb8e-3982-431e-bb6b-370abb25d3a1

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
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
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
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads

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



end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The actual long bridges of earlier sources are stationary columns on
each machine's unary collar. The opposite collar's sources disappear on
that time window. These two readbacks also apply when a face has no keys. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StraightMovieBridge
open scoped Classical

private theorem through_bridge_family_on_window {κ : Type} {M : ℕ+} {movie : Fin 4}
    (Q : EventInterval) (base : Finset (Site 3)) (J : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (hFull : ∀ p ∈ J, (Y p).outgoing.start ≤ Q.lower ∧
      Q.upper ≤ (Y p).arrival + (Y p).arrivalWidth ∧
      (Y p).outgoing.footprint.finsetCells ⊆ base) :
    (J.biUnion fun p => (Y p).cells) ∩ extrudedRegion movie Q.lower Q.width base =
      extrudedRegion movie Q.lower Q.width (J.biUnion fun p => (Y p).outgoing.footprint.finsetCells) := by
  ext u
  rw [Finset.mem_inter]
  have hWidth : Q.lower + (Q.width : ℤ) = Q.upper := by rw [Q.width_cast]; ring
  simp only [mem_extrudedRegion, hWidth, Finset.mem_biUnion, mem_cells_iff_interval]
  constructor
  · rintro ⟨⟨p, hp, _, _, hFoot⟩, hLo, hHi, _⟩
    exact ⟨hLo, hHi, p, hp, hFoot⟩
  · rintro ⟨hLo, hHi, p, hp, hFoot⟩
    obtain ⟨hStart, hEnd, hBase⟩ := hFull p hp
    exact ⟨⟨p, hp, hStart.trans hLo, hHi.trans_le hEnd, hFoot⟩, hLo, hHi, hBase hFoot⟩

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
    gap countBound maxWidth expansion a K}
  {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}

/-- Replacing stationary and absent pieces by the actual full channels
does not change the positive collar region. -/
theorem literal_machine_collar_residual {κ : Type}
    (W : ScheduledMovieRealization S)
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center) (forward : Bool)
    (hLen : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (J : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (localStreams absentStreams : Finset (Site 4)) :
    let Q := if forward then T.left else T.right
    let base := (projectedLatticeBox A movie).finsetCells
    let free := base \ X.parts.middleInput.footprintSupport
    let physical := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let parked := J.biUnion fun p => (Y p).outgoing.footprint.finsetCells
    let streams := (J.biUnion fun p => (Y p).cells) ∪ (localStreams ∪ absentStreams)
    (∀ p ∈ J, (Y p).outgoing.start ≤ Q.lower ∧ Q.upper ≤ (Y p).arrival + (Y p).arrivalWidth ∧
      (Y p).outgoing.footprint.finsetCells ⊆ base) →
    (∀ u ∈ absentStreams, u movie < Q.lower ∨ Q.upper ≤ u movie) →
    extrudedRegion movie Q.lower Q.width free \ (W.wrappedPhysical ∪ streams) =
      extrudedRegion movie Q.lower Q.width free \
        (extrudedRegion movie Q.lower Q.width (physical ∪ parked) ∪ localStreams) := by
  intro Q base free physical parked streams hFull hAway
  have hWidth : Q.lower + (Q.width : ℤ) = Q.upper := by rw [Q.width_cast]; ring
  have hStart : S.time.lo ≤ Q.lower := by
    cases forward
    · have hLeft := T.left.ordered
      have hLl := T.left_lower
      have hRl := T.right_lower
      change S.time.lo ≤ T.right.lower
      omega
    · change S.time.lo ≤ T.left.lower
      rw [T.left_lower]
      exact le_add_of_nonneg_right (Int.natCast_nonneg H)
  have hEnd : Q.lower + (Q.width : ℤ) ≤ S.time.lo + ((H + middle + H : ℕ) : ℤ) := by
    rw [hWidth]
    have hRu := T.right_upper
    cases forward
    · change T.right.upper ≤ _
      push_cast at hRu ⊢
      omega
    · have hRight := T.right.ordered
      have hRl := T.right_lower
      change T.left.upper ≤ _
      push_cast at hRu ⊢
      omega
  have hPhysical := (W.stationary_machine_columns hLen hRaw hZero).2 Q.lower Q.width hStart hEnd
  have hParked := through_bridge_family_on_window Q base J Y hFull
  ext u
  by_cases hu : u ∈ extrudedRegion movie Q.lower Q.width free
  · have ht := (mem_extrudedRegion _ _ _ _ u).mp hu
    have hb : u ∈ extrudedRegion movie Q.lower Q.width base :=
      (mem_extrudedRegion _ _ _ _ u).mpr ⟨ht.1, ht.2.1, (Finset.mem_sdiff.mp ht.2.2).1⟩
    have hNot : u ∉ absentStreams := by
      intro h
      obtain h | h := hAway u h
      · exact (not_lt_of_ge ht.1) h
      · exact (not_lt_of_ge h) (hWidth ▸ ht.2.1)
    have hp := Finset.ext_iff.mp hPhysical u
    have hy := Finset.ext_iff.mp hParked u
    change u ∈ W.wrappedPhysical ∩ extrudedRegion movie Q.lower Q.width base ↔
      u ∈ extrudedRegion movie Q.lower Q.width physical at hp
    simp only [Finset.mem_inter, hb, and_true, mem_extrudedRegion, ht.1, ht.2.1, true_and] at hp hy
    simp only [Finset.mem_sdiff, hu, true_and, streams, mem_extrudedRegion,
      ht.1, ht.2.1, Finset.mem_union, hNot, or_false, hp, hy]
    tauto
  · simp [hu]

end ScheduledMovieRealization
end ContinuousRectangleTilings

end

/-! Both unary collar reserves are exact restrictions of the same complete
external and machine channels used in the registered center. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical

theorem forward_bridge_bounds {α : Type} {M : ℕ+} {movie : Fin 4} {left right : ℤ}
    (C : LiteralMovieChronology left right M) (hCount : C.count = 3 * (M : ℕ))
    (Y : α → StraightMovieBridge M movie) (p : α)
    (hTime : (Y p).arrival = (C.cell (actualCollectorReceive Y p)).lower)
    (hWidth : (Y p).arrivalWidth ≤ (C.cell (actualCollectorReceive Y p)).width) :
    left ≤ (Y p).arrival ∧ (Y p).arrival + ((Y p).arrivalWidth : ℤ) ≤ right := by
  let k := actualCollectorReceive Y p
  have hk : k < C.count := hCount.symm ▸ (collectorPhaseIndex M (Y p).incoming.phaseGroup).isLt
  have hSlab := C.cell_bounds hk
  have hSize := (C.cell k).width_cast
  have hWidth' : ((Y p).arrivalWidth : ℤ) ≤ (C.cell k).width := Int.ofNat_le.mpr hWidth
  change (Y p).arrival = (C.cell k).lower at hTime
  omega

theorem backward_bridge_bounds {α : Type} {M : ℕ+} {movie : Fin 4} {left right : ℤ}
    (C : LiteralMovieChronology left right M) (hCount : C.count = 3 * (M : ℕ))
    (Y : α → StraightMovieBridge M movie) (p : α)
    (hTime : (Y p).cut = (C.cell (actualCollectorEmit Y p)).upper)
    (hWidth : (Y p).outgoing.width ≤ (C.cell (actualCollectorEmit Y p)).width) :
    left ≤ (Y p).outgoing.start ∧ (Y p).cut ≤ right := by
  let k := actualCollectorEmit Y p
  have hk : k < C.count := hCount.symm ▸ (collectorPhaseIndex M (Y p).outgoing.phaseGroup).isLt
  have hSlab := C.cell_bounds hk
  have hSize := (C.cell k).width_cast
  have hWidth' : ((Y p).outgoing.width : ℤ) ≤ (C.cell k).width := Int.ofNat_le.mpr hWidth
  change (Y p).cut = (C.cell k).upper at hTime
  have hCut : (Y p).outgoing.start + ((Y p).outgoing.width : ℤ) = (C.cell k).upper := hTime
  exact ⟨by omega, hTime.trans_le hSlab.2⟩

private theorem biUnion_channels {α : Type} {M : ℕ+} {movie : Fin 4} (J : Finset α)
    (X Y : α → StraightMovieBridge M movie) :
    (J.biUnion fun p => (X p).cells ∪ (Y p).cells) =
      (J.biUnion fun p => (X p).cells) ∪ (J.biUnion fun p => (Y p).cells) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union, and_or_left, exists_or]



theorem literal_registered_machine_collar_residuals_p2mProof_c0444d58703d
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (hLen : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    {α β : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    {lw rw lb rb minimum : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    {parkedL : Fin Sₗ.count → PeriodicMovieClip M movie} {parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hOldLeft : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ T.left.lower ∧
      (YL p).cut ≤ T.left.lower ∧ (YL p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hOldRight : ∀ p ∈ E, T.right.upper ≤ (XR p).outgoing.start ∧
      T.right.upper ≤ (YR p).arrival ∧ (YR p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells) :
    let base := (projectedLatticeBox A movie).finsetCells
    let free := base \ X.parts.middleInput.footprintSupport
    let physical := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    let padL := J.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let padR := E.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    let localL := Finset.univ.biUnion fun p => (F.original p).cells ∪ (F.bridge p).cells
    let localR := Finset.univ.biUnion fun p => (D.original p).cells ∪ (D.bridge p).cells
    (extrudedRegion movie T.left.lower T.left.width free \ (W.wrappedPhysical ∪ streams) =
      extrudedRegion movie T.left.lower T.left.width free \
        (extrudedRegion movie T.left.lower T.left.width (physical ∪ padL) ∪ localL)) ∧
    (extrudedRegion movie T.right.lower T.right.width free \ (W.wrappedPhysical ∪ streams) =
      extrudedRegion movie T.right.lower T.right.width free \
        (extrudedRegion movie T.right.lower T.right.width (physical ∪ padR) ∪ localR)) := by
  intro base free physical channelL channelR streams padL padR localL localR
  let eL := J.biUnion fun p => (XL p).cells
  let eR := E.biUnion fun p => (XR p).cells
  let yL := J.biUnion fun p => (YL p).cells
  let yR := E.biUnion fun p => (YR p).cells
  have hSplitL : (J.disjSum Finset.univ).biUnion channelL = (eL ∪ yL) ∪ localL := by
    change _ = ((J.biUnion fun p => (XL p).cells) ∪ (J.biUnion fun p => (YL p).cells)) ∪ localL
    rw [← biUnion_channels J XL YL]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and, localL]
    constructor
    · rintro ⟨p | p, hp, hu⟩
      · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, Finset.mem_union.mp hu⟩
      · exact Or.inr ⟨p, Finset.mem_union.mp hu⟩
    · rintro (⟨p, hp, hu⟩ | ⟨p, hu⟩)
      · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, Finset.mem_union.mpr hu⟩
      · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _), Finset.mem_union.mpr hu⟩
  have hSplitR : (E.disjSum Finset.univ).biUnion channelR = (eR ∪ yR) ∪ localR := by
    change _ = ((E.biUnion fun p => (XR p).cells) ∪ (E.biUnion fun p => (YR p).cells)) ∪ localR
    rw [← biUnion_channels E XR YR]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and, localR]
    constructor
    · rintro ⟨p | p, hp, hu⟩
      · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, Finset.mem_union.mp hu⟩
      · exact Or.inr ⟨p, Finset.mem_union.mp hu⟩
    · rintro (⟨p, hp, hu⟩ | ⟨p, hu⟩)
      · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, Finset.mem_union.mpr hu⟩
      · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _), Finset.mem_union.mpr hu⟩
  have hSplit : streams = ((eL ∪ yL) ∪ (eR ∪ yR)) ∪ (localL ∪ localR) := by
    change (J.disjSum Finset.univ).biUnion channelL ∪ (E.disjSum Finset.univ).biUnion channelR = _
    rw [hSplitL, hSplitR]
    ac_rfl
  have hOrder : T.left.upper ≤ T.right.lower := by
    rw [T.right_lower]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hOldLAway : ∀ u ∈ eL, u movie < T.left.lower := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (((XL p).mem_cells_iff_interval u).mp hu).2.1.trans_le (hOldLeft p hp).1
  have hOldRAway : ∀ u ∈ eR, T.right.upper ≤ u movie := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hOldRight p hp).1.trans (((XR p).mem_cells_iff_interval u).mp hu).1
  have hParkLAway : ∀ u ∈ yL, u movie < T.right.lower := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (((YL p).mem_cells_iff_interval u).mp hu).2.1.trans_le
      (forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).2
  have hParkRAway : ∀ u ∈ yR, T.left.upper ≤ u movie := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).1.trans
      (((YR p).mem_cells_iff_interval u).mp hu).1
  have hLocalLAway : ∀ u ∈ localL, u movie < T.right.lower := by
    intro u hu
    obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact (F.originalAway p u hu).trans_le hOrder
    · exact (((F.bridge p).mem_cells_iff_interval u).mp hu).2.1.trans_le
        (forward_bridge_bounds C hCount F.bridge p (F.terminalTime p).2.1 (F.terminalTime p).2.2).2
  have hLocalRAway : ∀ u ∈ localR, T.left.upper ≤ u movie := by
    intro u hu
    obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hOrder.trans (D.originalAway p u hu)
    · exact (backward_bridge_bounds C hCount D.bridge p (D.terminalTime p).2.1 (D.terminalTime p).2.2).1.trans
        (((D.bridge p).mem_cells_iff_interval u).mp hu).1
  have hFullL : ∀ p ∈ J, (YL p).outgoing.start ≤ T.left.lower ∧
      T.left.upper ≤ (YL p).arrival + ((YL p).arrivalWidth : ℤ) ∧ (YL p).outgoing.footprint.finsetCells ⊆ base := by
    intro p hp
    have hStart : (YL p).outgoing.start ≤ (YL p).cut := le_add_of_nonneg_right (Int.natCast_nonneg _)
    have hArrive := (forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).1
    exact ⟨hStart.trans (hOldLeft p hp).2.1, hArrive.trans (le_add_of_nonneg_right (Int.natCast_nonneg _)),
      (hOldLeft p hp).2.2⟩
  have hFullR : ∀ p ∈ E, (YR p).outgoing.start ≤ T.right.lower ∧
      T.right.upper ≤ (YR p).arrival + ((YR p).arrivalWidth : ℤ) ∧ (YR p).outgoing.footprint.finsetCells ⊆ base := by
    intro p hp
    have hStart : (YR p).outgoing.start ≤ (YR p).cut := le_add_of_nonneg_right (Int.natCast_nonneg _)
    exact ⟨hStart.trans (backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).2,
      (hOldRight p hp).2.1.trans (le_add_of_nonneg_right (Int.natCast_nonneg _)), (hOldRight p hp).2.2⟩
  have hLeftAway : ∀ u ∈ (eL ∪ eR) ∪ (yR ∪ localR), u movie < T.left.lower ∨ T.left.upper ≤ u movie := by
    intro u hu
    simp only [Finset.mem_union] at hu
    rcases hu with (hu | hu) | (hu | hu)
    · exact Or.inl (hOldLAway u hu)
    · exact Or.inr (hOrder.trans (T.right.ordered.trans (hOldRAway u hu)))
    · exact Or.inr (hParkRAway u hu)
    · exact Or.inr (hLocalRAway u hu)
  have hRightAway : ∀ u ∈ (eL ∪ eR) ∪ (yL ∪ localL), u movie < T.right.lower ∨ T.right.upper ≤ u movie := by
    intro u hu
    simp only [Finset.mem_union] at hu
    rcases hu with (hu | hu) | (hu | hu)
    · exact Or.inl ((hOldLAway u hu).trans_le (T.left.ordered.trans hOrder))
    · exact Or.inr (hOldRAway u hu)
    · exact Or.inl (hParkLAway u hu)
    · exact Or.inl (hLocalLAway u hu)
  constructor
  · have hStreamL : streams = yL ∪ (localL ∪ ((eL ∪ eR) ∪ (yR ∪ localR))) := by rw [hSplit]; ac_rfl
    rw [hStreamL]
    exact W.literal_machine_collar_residual X T true hLen hRaw hZero J YL localL ((eL ∪ eR) ∪ (yR ∪ localR))
      hFullL hLeftAway
  · have hStreamR : streams = yR ∪ (localR ∪ ((eL ∪ eR) ∪ (yL ∪ localL))) := by rw [hSplit]; ac_rfl
    rw [hStreamR]
    exact W.literal_machine_collar_residual X T false hLen hRaw hZero E YR localR ((eL ∪ eR) ∪ (yL ∪ localL))
      hFullR hRightAway

end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.literal_registered_machine_collar_residuals_p2mProof_c0444d58703d := @ContinuousRectangleTilings.ScheduledMovieRealization.literal_registered_machine_collar_residuals_p2mProof_c0444d58703d
