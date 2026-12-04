-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_scheduledBottomCap_of_footprints_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:20:24.265155+00:00
-- url     : https://prove2.me/submissions/5cc34a72-9139-46fd-ac69-e9eb1a7acd98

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_cb.hex_3e.Def_RectangleTilingsScheduledCapWrapReadback
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Theorems.hex_61.hex_4b.Thm_ContinuousRectangleTilings_exists_scheduledCapInputFootprints_of_geometry_four
import Theorems.hex_49.hex_10.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_periodic_waitingLaneEnclosures_four
import Theorems.hex_83.hex_84.Thm_ContinuousRectangleTilings_ProjectedArray_exists_uniform_constructedMixedWaiting_four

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

/-! Compose a finite chronological movie with literal array boundaries. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary





end ArrayBoundary

namespace PositiveArrayStage



/-- Restore a disjoint positive temporary reserve while retaining the
arrays and all permanent reserved cells in place. -/
theorem restoreReserve {A B : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ}
    {permanent temporary : Finset (Site 4)}
    (h : PositiveArrayStage base A B (permanent ∪ temporary) start height)
    (hDis : Disjoint permanent temporary) (hTile : FiniteRegionTiling P temporary) :
    PositiveArrayStage base A B permanent start height := by
  let occupied := A.below start ∪ B.above start height
  let full := extrudedRegion movie start height base
  have hOldD : Disjoint (permanent ∪ temporary) occupied := h.reserveDisjoint
  have hSub : temporary ⊆ full \ (permanent ∪ occupied) := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨h.reserveSubset (Finset.mem_union_right _ hu), ?_⟩
    intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.disjoint_left.mp hDis hx hu
    · exact Finset.disjoint_left.mp hOldD (Finset.mem_union_right _ hu) hx
  have hEq : (full \ (permanent ∪ occupied)) \ temporary = full \ ((permanent ∪ temporary) ∪ occupied) := by
    have hh : (full \ (permanent ∪ occupied)) \ temporary = full \ ((permanent ∪ occupied) ∪ temporary) :=
      sdiff_sdiff _ _ _
    rw [hh]
    simp only [Finset.union_comm, Finset.union_assoc, Finset.union_left_comm]
  have hFill : FiniteRegionTiling P (full \ (permanent ∪ occupied)) := by
    rw [← Finset.sdiff_union_of_subset hSub]
    refine FiniteRegionTiling.union ?_ hTile Finset.sdiff_disjoint
    rw [hEq]
    exact h.positive
  exact ⟨h.inputFits, h.outputFits, Finset.subset_union_left.trans h.reserveSubset,
    h.boundaryDisjoint, (Finset.disjoint_union_left.mp hOldD).1, hFill⟩

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! The array and movie charges do not see the temporary long-run reserves. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace ScheduledRunPacket

variable {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {M bottom top expansion minSide maxPorts : ℕ} {band : EventInterval}







end ScheduledRunPacket

/-- Removing any separated family of projected-neutral temporary
reserves preserves the exact charge of the physical projected slice. -/
theorem finiteRegionCharge_sdiff_neutral_reserves {d : ℕ} {P : Finset (Box d)}
    {ι : Type*} (U : Finset (Site d)) (I : Finset ι) (reserve : ι → Finset (Site d))
    (hSub : ∀ p ∈ I, reserve p ⊆ U) (hPair : (I : Set ι).PairwiseDisjoint reserve)
    (hCharge : ∀ p ∈ I, finiteRegionCharge P (reserve p) = 0) :
    finiteRegionCharge P (U \ I.biUnion reserve) = finiteRegionCharge P U := by
  have hU : I.biUnion reserve ⊆ U := Finset.biUnion_subset.mpr hSub
  have hZ : finiteRegionCharge P (I.biUnion reserve) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hPair]
    exact Finset.sum_eq_zero hCharge
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hU, hZ, sub_zero]

end ContinuousRectangleTilings

end

/-! Actual projected geometry of cap-attached scheduled run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings





namespace ScheduledRunReserve

variable {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {bottom top expansion : ℕ} {band : EventInterval}

theorem projected_nested (R : ScheduledRunReserve A B W movie normal bottom top expansion band) :
    (projectedLatticeBox W movie).IsNestedIn (projectedLatticeBox A movie) :=
  fun j => R.in_ambient (movie.succAbove j)





end ScheduledRunReserve

end ContinuousRectangleTilings

end

/-! Base geometry shared by complete runs in either orientation. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings





namespace ScheduledRunFootprint

variable {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
  {M bottom top expansion : ℕ} {band : EventInterval}
  (R : ScheduledRunFootprint A B movie normal M bottom top expansion band)



theorem cap_active_iff {g0 B0 G : ℕ} {kind : DirectionalHoleKind movie}
    (hB : DirectionalHoleAdmissible A B movie M g0 B0 G kind)
    (hBand : A.lower movie + (bottom : ℤ) ≤ band.lower ∧ band.upper ≤ A.upper movie - (top : ℤ))
    (upper : Bool) (height : ℕ) (hHeight : height < g0)
    (hCap : if upper then height ≤ top else height ≤ bottom) (z : ℤ)
    (hz : if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
      else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ)) :
    (R.reserve.lower movie ≤ z ∧ z < R.reserve.upper movie) ↔
      (if upper then B.upper movie = A.upper movie else B.lower movie = A.lower movie) := by
  have hPhysical := hB.cap_active_iff upper height hHeight z hz
  refine ⟨?_, fun h => ?_⟩
  · intro h
    cases upper
    · by_contra hn
      change B.lower movie ≠ A.lower movie at hn
      have he := R.geometry.movie_window.1
      rw [directionalRunWindowLower, if_neg hn] at he
      simp only [Bool.false_eq_true, if_false] at hCap hz
      have hCap' : (height : ℤ) ≤ bottom := Int.ofNat_le.mpr hCap
      omega
    · by_contra hn
      change B.upper movie ≠ A.upper movie at hn
      have he := R.geometry.movie_window.2
      rw [directionalRunWindowUpper, if_neg hn] at he
      simp only [if_true] at hCap hz
      have hCap' : (height : ℤ) ≤ top := Int.ofNat_le.mpr hCap
      omega
  · obtain ⟨hl, hh⟩ := hPhysical.mpr h
    have hN := R.geometry.contains_hole movie
    exact ⟨hN.1.trans hl, hh.trans_le hN.2.2⟩

end ScheduledRunFootprint

end ContinuousRectangleTilings

/-! Read the exact wrapped physical omission on each outer cap. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

namespace ContinuousRectangleTilings



/-- The positive cap's projected input denotes exactly the local slice
of the globally wrapped physical union. -/
theorem scheduledMovieFootprintBox_cap_readback
    {ι β : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
    (band : β → EventInterval) (M g0 B0 G bottom top expansion : ℕ)
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (band (assign p)))
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hBands : ∀ p : PhysicalRunIndex I kind,
      A.lower movie + (bottom : ℤ) ≤ (band (assign p)).lower ∧
        (band (assign p)).upper ≤ A.upper movie - (top : ℤ))
    (upper : Bool) (height : ℕ) (hHeight : height < g0)
    (hCap : if upper then height ≤ top else height ≤ bottom) :
    let start := if upper then A.upper movie - (height : ℤ) else A.lower movie
    let J := physicalCapInventory I A B movie upper
    let W := scheduledMovieFootprintBox pack
    let base := projectedLatticeBox A movie
    (I.biUnion (fun p => (W p).finsetCells)) ∩ extrudedRegion movie start height base.finsetCells =
      extrudedRegion movie start height (J.biUnion (fun p => (projectedLatticeBox (W p) movie).finsetCells)) := by
  classical
  intro start J W base
  have hNest (p : ι) (hp : p ∈ I) : (projectedLatticeBox (W p) movie).IsNestedIn base := by
    cases hr : (kind p).isBaseRun
    · intro j
      simp only [W, scheduledMovieFootprintBox, hr, Bool.false_eq_true, and_false, dite_false]
      exact (hGeom p hp).nested (movie.succAbove j)
    · have hh : W p = (pack ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
      rw [hh]
      exact (pack ⟨p, hp, hr⟩).geometry.projected_nested
  have hTime (p : ι) (hp : p ∈ I) (z : ℤ)
      (hz : start ≤ z ∧ z < start + (height : ℤ)) :
      ((W p).lower movie ≤ z ∧ z < (W p).upper movie) ↔ p ∈ J := by
    have hz' : if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
        else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ) := by
      cases upper
      · simpa only [start, Bool.false_eq_true, if_false] using hz
      · simpa only [start, if_true, sub_add_cancel] using hz
    rw [mem_physicalCapInventory, and_iff_right hp]
    cases hr : (kind p).isBaseRun
    · have hh : W p = B p := by simp [W, scheduledMovieFootprintBox, hr]
      rw [hh]
      exact (hGeom p hp).cap_active_iff upper height hHeight z hz'
    · have hh : W p = (pack ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
      rw [hh]
      exact (pack ⟨p, hp, hr⟩).cap_active_iff (hGeom p hp) (hBands _) upper height hHeight hCap z hz'
  have hBox (p : ι) (u : Site 4) :
      u ∈ (W p).finsetCells ↔
        ((W p).lower movie ≤ u movie ∧ u movie < (W p).upper movie) ∧
          movie.removeNth u ∈ (projectedLatticeBox (W p) movie).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
    · rintro ⟨h, hProj⟩ j
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · exact h
      · exact hProj k
  ext u
  simp only [Finset.mem_inter, Finset.mem_biUnion, mem_extrudedRegion, hBox]
  constructor
  · rintro ⟨⟨p, hp, hMovie, hBase⟩, hl, hu, _⟩
    exact ⟨hl, hu, p, (hTime p hp (u movie) ⟨hl, hu⟩).mp hMovie, hBase⟩
  · rintro ⟨hl, hu, p, hp, hBase⟩
    have hpI := ((mem_physicalCapInventory I A B movie upper p).mp hp).1
    exact ⟨⟨p, hpI, (hTime p hpI (u movie) ⟨hl, hu⟩).mpr hp, hBase⟩,
      hl, hu, (hNest p hpI).finsetCells_subset hBase⟩





end ContinuousRectangleTilings

end

/-! Raw cap charge and global restoration for actual outer run collars. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace ProjectedArray.PositiveArrayStage

/-- Consume exactly the globally tiled annulus union returned by the
separated collar compiler. No decomposition of that positive tiling
into individually chosen pieces is required. -/
theorem restore_foreign_annulus_union {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {ι : Type*} (I : Finset ι) (inner outer : ι → HalfOpenLatticeBox 3)
    (base fixed : Finset (Site 3)) (A B : ArrayBoundary P movie scale) (start : ℤ) (height : ℕ)
    (hNested : ∀ r ∈ I, (inner r).IsNestedIn (outer r))
    (hApart : (I : Set ι).PairwiseDisjoint fun r => (outer r).finsetCells)
    (hFixed : Disjoint fixed (I.biUnion fun r => (outer r).finsetCells))
    (hStage : PositiveArrayStage base A B
      (extrudedRegion movie start height (fixed ∪ I.biUnion (fun r => (outer r).finsetCells))) start height)
    (hAnnulus : FiniteRegionTiling P (extrudedRegion movie start height
      (I.biUnion fun r => (outer r).finsetCells \ (inner r).finsetCells))) :
    PositiveArrayStage base A B
      (extrudedRegion movie start height (fixed ∪ I.biUnion (fun r => (inner r).finsetCells))) start height := by
  let raw := fixed ∪ I.biUnion (fun r => (inner r).finsetCells)
  let annuli := I.biUnion fun r => (outer r).finsetCells \ (inner r).finsetCells
  have hCover : fixed ∪ I.biUnion (fun r => (outer r).finsetCells) = raw ∪ annuli := by
    ext u
    simp only [raw, annuli, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro (hu | ⟨r, hr, hu⟩)
      · exact Or.inl (Or.inl hu)
      · by_cases hi : u ∈ (inner r).finsetCells
        · exact Or.inl (Or.inr ⟨r, hr, hi⟩)
        · exact Or.inr ⟨r, hr, hu, hi⟩
    · rintro ((hu | ⟨r, hr, hu⟩) | ⟨r, hr, hu, _⟩)
      · exact Or.inl hu
      · exact Or.inr ⟨r, hr, (hNested r hr).finsetCells_subset hu⟩
      · exact Or.inr ⟨r, hr, hu⟩
  have hDisjoint : Disjoint raw annuli := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨r, hr, hCell⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨ho, hn⟩ := Finset.mem_sdiff.mp hCell
    rcases Finset.mem_union.mp hu with hu | hu
    · exact Finset.disjoint_left.mp hFixed hu (Finset.mem_biUnion.mpr ⟨r, hr, ho⟩)
    · obtain ⟨s, hs, hu⟩ := Finset.mem_biUnion.mp hu
      by_cases he : r = s
      · subst s
        exact hn hu
      · exact Finset.disjoint_left.mp (hApart hr hs he) ho ((hNested s hs).finsetCells_subset hu)
  have hReserve : extrudedRegion movie start height (fixed ∪ I.biUnion (fun r => (outer r).finsetCells)) =
      extrudedRegion movie start height raw ∪ extrudedRegion movie start height annuli := by
    rw [hCover]
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  rw [hReserve] at hStage
  exact hStage.restoreReserve (extrudedRegion_disjoint movie start height hDisjoint) hAnnulus

end ProjectedArray.PositiveArrayStage

end ContinuousRectangleTilings

end

/-! Actual late-clearance waiting lane enclosures and positive restoration. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







/-- The literal expansion bound automatically supplies native-object
clearance; it does not depend on the lane's normal length. -/
theorem HalfOpenLatticeBox.SeparatedBy.after_waiting_enclosure
    {raw outer native : HalfOpenLatticeBox 3} {reach gap : ℤ}
    (h : raw.SeparatedBy native (gap + reach))
    (hGrow : ∀ j, raw.lower j - outer.lower j ≤ reach ∧ outer.upper j - raw.upper j ≤ reach) :
    outer.SeparatedBy native gap := by
  obtain ⟨j, hs | hs⟩ := h
  · exact ⟨j, Or.inl (by have hg := hGrow j; omega)⟩
  · exact ⟨j, Or.inr (by have hg := hGrow j; omega)⟩

end ContinuousRectangleTilings

end

/-! Waiting stages constructed directly from raw stationary boxes,
exact arrays, and original one-period parked lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)}

/-- Actual slice neutrality already suffices before installing the
neutral parked lanes: one original periodic side per lane is enough. -/
theorem rawWaiting_projected_charge_zero {ι : Type} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4)
    (base physical : Finset (Site 3)) (I : Finset ι) (raw : ι → PeriodicMovieClip M movie)
    (hSub : ∀ p ∈ I, (raw p).footprint.finsetCells ⊆ base \ physical)
    (hPair : (I : Set ι).PairwiseDisjoint fun p => (raw p).footprint.finsetCells)
    (hZero : finiteRegionCharge (deleteAxisPalette P movie)
      (base \ (physical ∪ I.biUnion (fun p => (raw p).footprint.finsetCells))) = 0) :
    finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 := by
  have hProjected (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact hM Q hQ (movie.succAbove j)
  have hCharge (p : ι) (_ : p ∈ I) :
      finiteRegionCharge (deleteAxisPalette P movie) (raw p).footprint.finsetCells = 0 :=
    (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hProjected
      (raw p).footprint (raw p).ordered (raw p).normal (raw p).periodic
  have hRemove := finiteRegionCharge_sdiff_neutral_reserves (base \ physical) I
    (fun p => (raw p).footprint.finsetCells) hSub hPair hCharge
  have hRegion : (base \ physical) \ I.biUnion (fun p => (raw p).footprint.finsetCells) =
      base \ (physical ∪ I.biUnion (fun p => (raw p).footprint.finsetCells)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hRegion, hZero] at hRemove
  exact hRemove.symm



end ContinuousRectangleTilings.ProjectedArray

end

/-! Waiting stages constructed directly from raw stationary boxes,
exact arrays, and original one-period parked lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)}

/-- Neither a chart, owner map, lane enclosure, nor a positive shell
tiling is supplied. They are constructed from the actual raw geometry.
All count-dependent scales are selected before the physical locations.
The final reserved set is precisely the original physical and lane
union, and the original array boundary is retained at both ends. -/
theorem exists_uniform_periodic_rawParkedWaiting_four (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum laneMinimum : ℕ, 0 < minimum ∧ 0 < laneMinimum ∧
    ∀ nativeCount laneCount oldBound laneBound : ℕ, 0 < laneBound →
    ∃ C : ℕ, 0 < C ∧
    ∀ {ι κ : Type} (B : HalfOpenLatticeBox 3) (I : Finset ι)
      (physicalBox : ι → HalfOpenLatticeBox 3) (J : Finset κ)
      (rawLane : κ → PeriodicMovieClip M movie) (scale : ℕ) (A : ArrayBoundary P movie scale),
    let physical := I.biUnion fun p => (physicalBox p).finsetCells
    let lanes := J.biUnion fun q => (rawLane q).footprint.finsetCells
    let index := I.disjSum A.carriers
    let box := Sum.elim physicalBox (fun p => arrayFootprint movie (A.atom p) scale)
    let pad := waitingLanePad M laneMinimum C
    let reach := waitingLaneReach M laneMinimum C laneBound
    I.card + A.carriers.card ≤ nativeCount → J.card ≤ laneCount →
    (∀ j, ((oldBound + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, ((laneBound + 2 * laneMinimum + (M : ℕ) + 2 * (pad + 4 * C) + 1 : ℕ) : ℤ) ≤
      B.upper j - B.lower j) →
    (∀ p ∈ index, (box p).IsNestedIn B) →
    (∀ p ∈ index, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ index, ∀ j, (box p).lower j = B.lower j ∨ (C : ℤ) ≤ (box p).lower j - B.lower j) →
    (∀ p ∈ index, ∀ j, (box p).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (box p).upper j) →
    ((index : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q =>
      (box p).SeparatedBy (box q) (6 * (C : ℤ) + 1)) →
    (∀ q ∈ J, (rawLane q).footprint.IsNestedIn B) →
    (∀ q ∈ J, ∀ j, (laneMinimum : ℤ) ≤ (rawLane q).footprint.upper j - (rawLane q).footprint.lower j) →
    (∀ q ∈ J, ∀ j ≠ (rawLane q).normal,
      (rawLane q).footprint.upper j - (rawLane q).footprint.lower j ≤ (laneBound : ℤ)) →
    (∀ q ∈ J, ∀ j,
      let need : ℕ := if j = (rawLane q).normal then laneMinimum
        else laneMinimum + (M : ℕ) + pad + 4 * C
      ((rawLane q).footprint.lower j = B.lower j ∨ (need : ℤ) ≤ (rawLane q).footprint.lower j - B.lower j) ∧
      ((rawLane q).footprint.upper j = B.upper j ∨ (need : ℤ) ≤ B.upper j - (rawLane q).footprint.upper j)) →
    ((J : Set κ).Pairwise fun q r => (rawLane q).footprint.SeparatedBy (rawLane r).footprint
      (((6 * C + 1 + 2 * reach : ℕ) : ℤ))) →
    (∀ q ∈ J, ∀ p ∈ index, (rawLane q).footprint.SeparatedBy (box p)
      (((6 * C + 1 + reach : ℕ) : ℤ))) →
    finiteRegionCharge (deleteAxisPalette P movie) (B.finsetCells \ (physical ∪ lanes)) = 0 →
    ∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height →
      (∀ p ∈ A.carriers, A.height p ≤ height) →
      PositiveArrayStage B.finsetCells A A
        (extrudedRegion movie start height (physical ∪ lanes)) start height := by
  obtain ⟨D, hD, fill⟩ := exists_uniform_constructedMixedWaiting_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hM hDM
  obtain ⟨laneMinimum, hLaneMinimum, enclose⟩ := hP.exists_periodic_waitingLaneEnclosures_four M hM movie
  refine ⟨minimum, laneMinimum, hMinimum, hLaneMinimum, fun nativeCount laneCount oldBound laneBound hLaneBound => ?_⟩
  obtain ⟨C, hC, fill⟩ := fill nativeCount laneCount oldBound
  refine ⟨C, hC, ?_⟩
  intro ι κ B I physicalBox J rawLane scale A physical lanes index box pad reach
    hCount hJ hB hLaneRoom hNest hWidth hLower hUpper hSep hLaneNest hLaneMin hLaneWidth
    hLaneWall hLanePair hLaneClear hZero start height hPeriod hHeights
  obtain ⟨outer, hOuterNest, hOuterWidth, hOuterWall, hOuterNonspan, hOuterPair,
      hOuterGrowth, _, hAnnulus⟩ := enclose C laneBound hC hLaneBound J B rawLane
        hLaneRoom hLaneNest hLaneMin hLaneWidth hLaneWall hLanePair
  have hOuterClear (q : κ) (hq : q ∈ J) (p : ι ⊕ ArrayCarrier P) (hp : p ∈ index) :
      (outer q).footprint.SeparatedBy (box p) (6 * (C : ℤ) + 1) := by
    apply HalfOpenLatticeBox.SeparatedBy.after_waiting_enclosure
      (raw := (rawLane q).footprint) (reach := (reach : ℤ))
    · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hLaneClear q hq p hp
    · exact hOuterGrowth q hq
  have hFixed : Disjoint physical (J.biUnion fun q => (outer q).footprint.finsetCells) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
    have hi : Sum.inl p ∈ index := Finset.inl_mem_disjSum.mpr hp
    exact Finset.disjoint_left.mp ((hOuterClear q hq (Sum.inl p) hi).disjoint_finsetCells (by omega)) hy hx
  have hRawSub (q : κ) (hq : q ∈ J) : (rawLane q).footprint.finsetCells ⊆ B.finsetCells \ physical := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨(hLaneNest q hq).finsetCells_subset hx,
      fun hp => Finset.disjoint_left.mp hFixed hp (Finset.mem_biUnion.mpr
        ⟨q, hq, (hOuterNest q hq).1.finsetCells_subset hx⟩)⟩
  have hRawPair : (J : Set κ).PairwiseDisjoint fun q => (rawLane q).footprint.finsetCells := by
    intro q hq r hr hqr
    exact (hLanePair hq hr hqr).disjoint_finsetCells (by positivity)
  have hBefore := rawWaiting_projected_charge_zero hP M hM movie B.finsetCells physical J rawLane
    hRawSub hRawPair hZero
  have hStage := fill B I physicalBox J outer scale A hCount hJ hB hNest hWidth hLower hUpper hSep
    (fun q hq => (hOuterNest q hq).2) hOuterWidth hOuterNonspan
    (fun q hq j => (hOuterWall q hq j).1) (fun q hq j => (hOuterWall q hq j).2)
    hOuterPair hOuterClear hBefore start height hPeriod hHeights
  exact PositiveArrayStage.restore_foreign_annulus_union J
    (fun q => (rawLane q).footprint) (fun q => (outer q).footprint) B.finsetCells physical A A start height
    (fun q hq => (hOuterNest q hq).1)
    (fun q hq r hr hqr => (hOuterPair hq hr hqr).disjoint_finsetCells (by omega))
    hFixed hStage (hAnnulus start height hPeriod)

end ContinuousRectangleTilings.ProjectedArray

end

/-! Fill the fixed periodic bottom cap around the actual scheduled
reserves, including every base run reaching the outer face. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem TwoAxisCondition.exists_uniform_scheduledBottomCap_of_footprints_four_p2mProof_03f8aba4bee5 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ bottom : ℕ, 0 < bottom → (M : ℕ) ∣ bottom →
    ∃ g0 : ℕ, 0 < g0 ∧ bottom < g0 ∧ ∀ countBound B0 expansion : ℕ,
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
    ∀ {ι β : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
      (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
      (band : β → EventInterval) (top scale : ℕ)
      (pack : ∀ p : PhysicalRunIndex I kind,
        ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (band (assign p))),
    I.card ≤ countBound → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    (∀ p : PhysicalRunIndex I kind, A.lower movie + (bottom : ℤ) ≤ (band (assign p)).lower ∧
      (band (assign p)).upper ≤ A.upper movie - (top : ℤ)) →
    let base := projectedLatticeBox A movie
    PositiveArrayStage base.finsetCells (ArrayBoundary.empty P movie scale)
      (ArrayBoundary.empty P movie scale)
      ((I.biUnion fun p => (scheduledMovieFootprintBox pack p).finsetCells) ∩
        extrudedRegion movie (A.lower movie) bottom base.finsetCells)
      (A.lower movie) bottom := by
  classical
  obtain ⟨D, hD, waiting⟩ := exists_uniform_periodic_rawParkedWaiting_four hP movie
  refine ⟨D, hD, fun M hM hDM bottom hBottom hPeriod => ?_⟩
  obtain ⟨native, lane, hNative, _, build⟩ := waiting M hM hDM
  let g0 := max (bottom + 1) (max native lane)
  have hGt : bottom < g0 := (Nat.lt_succ_self bottom).trans_le (le_max_left _ _)
  have hNat : native ≤ g0 := (le_max_left _ _).trans (le_max_right _ _)
  have hLn : lane ≤ g0 := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨g0, (Nat.zero_le _).trans_lt hGt, hGt, ?_⟩
  intro countBound B0 expansion
  let laneBound := max 1 expansion
  have hLaneBound : 0 < laneBound := Nat.zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C, hC, fill⟩ := build countBound countBound B0 laneBound hLaneBound
  let pad := waitingLanePad M lane C
  let reach := waitingLaneReach M lane C laneBound
  let sep := 6 * C + 1 + 2 * reach
  let shortGap := lane + (M : ℕ) + pad + 4 * C
  let regularSize := B0 + 6 * C + 1
  let runSize := laneBound + 2 * lane + (M : ℕ) + 2 * (pad + 4 * C) + 1
  let G := max g0 (max (sep + 2 * expansion) (shortGap + expansion))
  let L := max bottom (max regularSize runSize)
  have hG : g0 ≤ G := le_max_left _ _
  have hSepG : sep + 2 * expansion ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  have hShortG : shortGap + expansion ≤ G := (le_max_right _ _).trans (le_max_right _ _)
  have hCL : regularSize ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hRL : runSize ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hBL : bottom ≤ L := le_max_left _ _
  refine ⟨G, L, hG, hBottom.trans_le hBL, ?_⟩
  intro ι β I A B kind assign band top scale pack hCount hLarge hGeom hSep hZero hBands base
  have hSpan : A.lower movie + (bottom : ℤ) ≤ A.upper movie := by
    have hb : (bottom : ℤ) ≤ L := Int.ofNat_le.mpr hBL
    have h := hLarge movie
    omega
  have hBottom' : (0 : ℤ) < bottom := by exact_mod_cast hBottom
  let J := physicalCapInventory I A B movie false
  let regular := J.filter (fun p => (kind p).isBaseRun = false)
  let runs := J.filter (fun p => (kind p).isBaseRun = true)
  let empty := ArrayBoundary.empty P movie scale
  obtain ⟨Q, normal, hQ, hMin, hQSep, hQZero, hRegular, hRun⟩ := exists_scheduledCapInputFootprints_of_geometry_four
    hP M hM I A B movie kind assign band g0 B0 G bottom top expansion sep shortGap pack hGeom hSep
    hZero hSepG hShortG false bottom hGt (A.lower movie)
    ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩
  have hJ : J ⊆ I := fun p hp => (mem_physicalCapInventory I A B movie false p).mp hp |>.1
  have hF (p : ι) (hp : p ∈ regular) := (Finset.mem_filter.mp hp : p ∈ J ∧ _)
  have hR (p : ι) (hp : p ∈ runs) := (Finset.mem_filter.mp hp : p ∈ J ∧ _)
  have rightPacket (p : ι) (hp : p ∈ runs) := hRun p (hR p hp).1 (hR p hp).2
  let clips (p : ι) : PeriodicMovieClip M movie := if hp : p ∈ runs then
    ⟨Q p, normal p, fun j => (hQ p (hR p hp).1 j).2.1, (rightPacket p hp).2.2.1 (normal p),
      A.lower movie, bottom⟩
    else ⟨⟨(Q p).lower, (Q p).lower⟩, normal p, fun _ => le_rfl,
      by simp, A.lower movie, bottom⟩
  have hClip (p : ι) (hp : p ∈ runs) :
      (clips p).footprint = Q p ∧ (clips p).normal = normal p := by simp [clips, hp]
  have hRegGeom (p : ι) (hp : p ∈ regular) : DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p) :=
    hGeom p (hJ (hF p hp).1)
  have hRegWall (p : ι) (hp : p ∈ regular) (j : Fin 3) :
      ((Q p).lower j = base.lower j ∨ (C : ℤ) ≤ (Q p).lower j - base.lower j) ∧
        ((Q p).upper j = base.upper j ∨ (C : ℤ) ≤ base.upper j - (Q p).upper j) := by
    have h := (hRegGeom p hp).boundary_gaps (movie.succAbove j)
    rw [(kind p).base_gap_of_not_run (hF p hp).2 g0 G j] at h
    rw [hRegular p (hF p hp).1 (hF p hp).2]
    have hCG : C ≤ G := by
      have h := hSepG
      dsimp [sep] at h
      omega
    exact ⟨h.1.imp_right ((Int.ofNat_le.mpr hCG).trans), h.2.imp_right ((Int.ofNat_le.mpr hCG).trans)⟩
  have hUn : regular.biUnion (fun p => (Q p).finsetCells) ∪
      runs.biUnion (fun p => (clips p).footprint.finsetCells) = J.biUnion (fun p => (Q p).finsetCells) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
      · exact ⟨p, (hF p hp).1, hu⟩
      · exact ⟨p, (hR p hp).1, (hClip p hp).1 ▸ hu⟩
    · rintro ⟨p, hp, hu⟩
      cases hr : (kind p).isBaseRun
      · exact Or.inl ⟨p, Finset.mem_filter.mpr ⟨hp, hr⟩, hu⟩
      · have h : p ∈ runs := Finset.mem_filter.mpr ⟨hp, hr⟩
        exact Or.inr ⟨p, h, (hClip p h).1.symm ▸ hu⟩
  have hQW (p : ι) (hp : p ∈ J) : Q p = projectedLatticeBox (scheduledMovieFootprintBox pack p) movie := by
    cases hr : (kind p).isBaseRun
    · rw [hRegular p hp hr]
      simp [scheduledMovieFootprintBox, hr]
    · have h := hRun p hp hr
      simpa only [scheduledMovieFootprintBox, dif_pos (And.intro (hJ hp) hr)] using h.1
  have hRead := scheduledMovieFootprintBox_cap_readback I A B movie kind assign band M g0 B0 G bottom top expansion
    pack hGeom hBands false bottom hGt (le_refl bottom)
  change (I.biUnion fun p => (scheduledMovieFootprintBox pack p).finsetCells) ∩
      extrudedRegion movie (A.lower movie) bottom base.finsetCells = _ at hRead
  rw [hRead, ← Finset.biUnion_congr rfl (fun p hp => congrArg HalfOpenLatticeBox.finsetCells (hQW p hp)), ← hUn]
  apply fill base regular Q runs clips scale empty
  · simpa [empty, ArrayBoundary.empty] using (Finset.card_le_card (fun p hp => hJ (hF p hp).1)).trans hCount
  · exact (Finset.card_le_card (fun p hp => hJ (hR p hp).1)).trans hCount
  · exact fun j => (Int.ofNat_le.mpr hCL).trans (hLarge (movie.succAbove j))
  · exact fun j => (Int.ofNat_le.mpr hRL).trans (hLarge (movie.succAbove j))
  · rintro (p | p) hp
    · exact hQ p (hF p (Finset.inl_mem_disjSum.mp hp)).1
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hp)
  · rintro (p | p) hp j
    · have hp := Finset.inl_mem_disjSum.mp hp
      refine ⟨(Int.ofNat_le.mpr hNat).trans (hMin p (hF p hp).1 j), ?_⟩
      change (Q p).upper j - (Q p).lower j ≤ (B0 : ℤ)
      rw [hRegular p (hF p hp).1 (hF p hp).2]
      exact (hRegGeom p hp).projected_width_bound (hF p hp).2 j
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hp)
  · rintro (p | p) hp j
    · exact (hRegWall p (Finset.inl_mem_disjSum.mp hp) j).1
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hp)
  · rintro (p | p) hp j
    · exact (hRegWall p (Finset.inl_mem_disjSum.mp hp) j).2
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hp)
  · rintro (p | p) hp (q | q) hq hn
    · exact (hQSep (hF p (Finset.inl_mem_disjSum.mp hp)).1 (hF q (Finset.inl_mem_disjSum.mp hq)).1
        (fun h => hn (congrArg Sum.inl h))).lower_gap (by dsimp [sep]; push_cast; omega)
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hq)
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hp)
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hp)
  · intro p hp
    rw [(hClip p hp).1]
    exact hQ p (hR p hp).1
  · intro p hp j
    rw [(hClip p hp).1]
    exact (Int.ofNat_le.mpr hLn).trans (hMin p (hR p hp).1 j)
  · intro p hp j hn
    rw [(hClip p hp).1]
    exact ((rightPacket p hp).2.2.2.1 j (by simpa only [(hClip p hp).2] using hn)).trans
      (Int.ofNat_le.mpr (le_max_right _ _))
  · intro p hp j
    rw [(hClip p hp).1, (hClip p hp).2]
    have h := (rightPacket p hp).2.2.2.2 j
    by_cases he : j = normal p
    · simp only [he, if_true] at h ⊢
      exact ⟨h.1.imp_right ((Int.ofNat_le.mpr hLn).trans), h.2.imp_right ((Int.ofNat_le.mpr hLn).trans)⟩
    · simpa only [he, if_false] using h
  · intro p hp q hq hn
    rw [(hClip p hp).1, (hClip q hq).1]
    exact hQSep (hR p hp).1 (hR q hq).1 hn
  · rintro p hp (q | q) hq
    · rw [(hClip p hp).1]
      have hq := Finset.inl_mem_disjSum.mp hq
      have hn : p ≠ q := by
        rintro rfl
        have h := (hR p hp).2
        rw [(hF p hq).2] at h
        contradiction
      exact (hQSep (hR p hp).1 (hF q hq).1 hn).lower_gap (by dsimp [sep]; push_cast; omega)
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hq)
  · rw [hUn]
    exact hQZero
  · exact hPeriod
  · simp [empty, ArrayBoundary.empty]



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_scheduledBottomCap_of_footprints_four_p2mProof_03f8aba4bee5 := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_scheduledBottomCap_of_footprints_four_p2mProof_03f8aba4bee5
