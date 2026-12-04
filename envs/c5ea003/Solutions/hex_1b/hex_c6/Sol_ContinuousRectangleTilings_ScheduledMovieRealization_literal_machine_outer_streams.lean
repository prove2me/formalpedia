-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.literal_machine_outer_streams
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:17:22.841516+00:00
-- url     : https://prove2.me/submissions/08011d50-a809-4602-8e9d-e80e48484e98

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
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_94.hex_ad.Def_RectangleTilingsUnaryPhaseForeignRegistry
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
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
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_8d.hex_39.Def_RectangleTilingsCollectorMachineSourceInterleave
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
import Definitions.hex_f3.hex_5d.Def_RectangleTilingsOrientedParkedArrivals
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology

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

theorem machine_channel_union {α μ : Type} [Fintype μ] {M : ℕ+} {movie : Fin 4}
    (J : Finset α) (X Y : α → StraightMovieBridge M movie) (U V : μ → StraightMovieBridge M movie) :
    ((J.disjSum Finset.univ).biUnion (Sum.elim (fun p => (X p).cells ∪ (Y p).cells)
      (fun p => (U p).cells ∪ (V p).cells))) =
    ((J.biUnion fun p => (X p).cells) ∪ (J.biUnion fun p => (Y p).cells)) ∪
      ((Finset.univ.biUnion fun p => (U p).cells) ∪ (Finset.univ.biUnion fun p => (V p).cells)) := by
  rw [← biUnion_channels J X Y, ← biUnion_channels (Finset.univ : Finset μ) U V]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p | p, hp, hu⟩
    · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, Finset.mem_union.mp hu⟩
    · exact Or.inr ⟨p, Finset.mem_union.mp hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hu⟩)
    · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, Finset.mem_union.mpr hu⟩
    · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _), Finset.mem_union.mpr hu⟩



end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Distinguish the old through lanes from the original machine source
boxes on either end slab, using the actual bridge endpoints. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge
open scoped Classical

theorem machine_outerSlab_stream_readback {ι κ σ : Type} {M : ℕ+} {movie : Fin 4}
    (base : Finset (Site 3)) (start : ℤ) (height : ℕ) (forward : Bool)
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (E : Finset σ) (other : σ → Finset (Site 4))
    (hThrough : ∀ p ∈ J, (X p).outgoing.start ≤ start ∧
      start + (height : ℤ) ≤ (X p).arrival + (X p).arrivalWidth ∧
      (X p).outgoing.footprint.finsetCells ⊆ base)
    (hSource : ∀ p ∈ K,
      (if forward then (Y p).cut = start + (height : ℤ) ∧ start ≤ (Y p).outgoing.start
      else (Y p).arrival = start ∧ (Y p).incoming.width ≤ height) ∧
      (Y p).outgoing.footprint.finsetCells ⊆ base)
    (hAbsent : ∀ p ∈ E, ∀ u ∈ other p, u movie < start ∨ start + (height : ℤ) ≤ u movie) :
    let through := J.biUnion (fun p => (X p).outgoing.footprint.finsetCells)
    let sources := K.biUnion (fun p => (if forward then (Y p).outgoing else (Y p).incoming).movieCells)
    let streams := ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells)) ∪ E.biUnion other
    streams ∩ extrudedRegion movie start height base =
      sources ∪ extrudedRegion movie start height through := by
  intro through sources streams
  have hTerminal (p : κ) (hp : p ∈ K) (u : Site 4) :
      u ∈ (Y p).cells ∧ u ∈ extrudedRegion movie start height base ↔
        u ∈ (if forward then (Y p).outgoing else (Y p).incoming).movieCells := by
    obtain ⟨hPhase, hBase⟩ := hSource p hp
    rw [mem_cells_iff_interval, mem_extrudedRegion, PeriodicMovieClip.movieCells, mem_extrudedRegion]
    have hSort := (Y p).ordered
    have hCut : (Y p).cut = (Y p).outgoing.start + (Y p).outgoing.width := rfl
    have hWidth : 0 ≤ ((Y p).arrivalWidth : ℤ) := Int.natCast_nonneg _
    cases forward
    · simp only [Bool.false_eq_true, if_false] at hPhase ⊢
      change (((Y p).outgoing.start ≤ u movie ∧ u movie < (Y p).arrival + (Y p).arrivalWidth ∧
        movie.removeNth u ∈ (Y p).outgoing.footprint.finsetCells) ∧
        (start ≤ u movie ∧ u movie < start + (height : ℤ) ∧ movie.removeNth u ∈ base)) ↔
          (Y p).arrival ≤ u movie ∧ u movie < (Y p).arrival + (Y p).arrivalWidth ∧
          movie.removeNth u ∈ (Y p).outgoing.footprint.finsetCells
      have hW : ((Y p).arrivalWidth : ℤ) ≤ height := Int.ofNat_le.mpr hPhase.2
      have hs : (Y p).outgoing.start ≤ (Y p).cut := by rw [hCut]; exact le_add_of_nonneg_right (Int.natCast_nonneg _)
      constructor
      · rintro ⟨⟨_, ht, hb⟩, hl, _, _⟩
        exact ⟨hPhase.1.symm ▸ hl, ht, hb⟩
      · rintro ⟨hl, hu, hb⟩
        exact ⟨⟨by omega, hu, hb⟩, by omega, by omega, hBase hb⟩
    · simp only [if_true] at hPhase ⊢
      have hs : (Y p).cut ≤ (Y p).arrival + (Y p).arrivalWidth := hSort.trans (le_add_of_nonneg_right hWidth)
      constructor
      · rintro ⟨⟨hl, _, hb⟩, _, hu, _⟩
        exact ⟨hl, by omega, hb⟩
      · rintro ⟨hl, hu, hb⟩
        exact ⟨⟨hl, by omega, hb⟩, by omega, by omega, hBase hb⟩
  ext u
  simp only [streams, sources, through, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨(⟨p, hp, h⟩ | ⟨p, hp, h⟩) | ⟨p, hp, h⟩, ht⟩
    · obtain ⟨hl, hu, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp ht
      exact Or.inr ((mem_extrudedRegion _ _ _ _ u).mpr
        ⟨hl, hu, Finset.mem_biUnion.mpr ⟨p, hp, ((X p).mem_cells_iff_interval u).mp h |>.2.2⟩⟩)
    · exact Or.inl ⟨p, hp, (hTerminal p hp u).mp ⟨h, ht⟩⟩
    · obtain ⟨hl, hu, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp ht
      obtain h' | h' := hAbsent p hp u h <;> omega
  · rintro (⟨p, hp, h⟩ | h)
    · obtain ⟨hs, ht⟩ := (hTerminal p hp u).mpr h
      exact ⟨Or.inl (Or.inr ⟨p, hp, hs⟩), ht⟩
    · obtain ⟨hl, hu, hb⟩ := (mem_extrudedRegion _ _ _ _ u).mp h
      obtain ⟨p, hp, hb⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨hx, hy, hBase⟩ := hThrough p hp
      exact ⟨Or.inl (Or.inl ⟨p, hp, ((X p).mem_cells_iff_interval u).mpr ⟨hx.trans hl, hu.trans_le hy, hb⟩⟩),
        (mem_extrudedRegion _ _ _ _ u).mpr ⟨hl, hu, hBase hb⟩⟩

end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Recover the exact early and late machine endpoints from the original
clips and the real collector-length unary bridge readbacks. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StraightMovieBridge
open scoped Classical

private theorem PeriodicMovieClip.time_of_cells_eq {M : ℕ+} {movie : Fin 4}
    (X Y : PeriodicMovieClip M movie) (he : X.movieCells = Y.movieCells) (u : Site 4)
    (hu : u ∈ Y.movieCells) : X.start = Y.start ∧ X.start + (X.width : ℤ) = Y.start + (Y.width : ℤ) := by
  have hy := (mem_extrudedRegion _ _ _ _ u).mp hu
  have hx := (mem_extrudedRegion _ _ _ _ u).mp (he.symm ▸ hu)
  have hTime (t : ℤ) : (X.start ≤ t ∧ t < X.start + (X.width : ℤ)) ↔
      (Y.start ≤ t ∧ t < Y.start + (Y.width : ℤ)) := by
    let v := movie.insertNth t (movie.removeNth u)
    have hv := Finset.ext_iff.mp he v
    simpa only [PeriodicMovieClip.movieCells, mem_extrudedRegion, v, Fin.insertNth_apply_same,
      Fin.removeNth_insertNth, hx.2.2, hy.2.2, and_true] using hv
  have hx0 := (hTime X.start).mp ⟨le_rfl, by omega⟩
  have hy0 := (hTime Y.start).mpr ⟨le_rfl, by omega⟩
  have hx1 := (hTime (X.start + (X.width : ℤ) - 1)).mp ⟨by omega, by omega⟩
  have hy1 := (hTime (Y.start + (Y.width : ℤ) - 1)).mpr ⟨by omega, by omega⟩
  exact ⟨by omega, by omega⟩

theorem ProjectedArray.LiteralMoviePorts.box_time_in_slab {M : ℕ+} {movie : Fin 4}
    {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count)
    (base : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hSub : U ⊆ extrudedRegion movie start height base) :
    start ≤ (S.box p).lower movie ∧ (S.box p).upper movie ≤ start + (height : ℤ) := by
  let box := S.box p
  have hPositive (j : Fin 4) : box.lower j < box.upper j := by
    by_cases h : j = S.normal p
    · subst j; exact S.normal_pos p
    · exact sub_pos.mp (S.transverse p j h).1
  have hSlice (t : ℤ) (hl : box.lower movie ≤ t) (hu : t < box.upper movie) :
      start ≤ t ∧ t < start + (height : ℤ) := by
    let u : Site 4 := movie.insertNth t (movie.removeNth box.lower)
    have hc : u ∈ box.finsetCells := by
      apply (box.mem_finsetCells_iff u).mpr
      intro j
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · simpa only [u, Fin.insertNth_apply_same] using And.intro hl hu
      · simpa only [u, Fin.insertNth_apply_succAbove, Fin.removeNth] using
          And.intro (le_refl (box.lower (movie.succAbove j))) (hPositive (movie.succAbove j))
    have hU : u ∈ U := S.cover ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hc⟩
    have hs := (mem_extrudedRegion _ _ _ _ u).mp (hSub hU)
    simpa only [u, Fin.insertNth_apply_same] using And.intro hs.1 hs.2.1
  have hLow := hSlice (box.lower movie) le_rfl (hPositive movie)
  have hHigh := hSlice (box.upper movie - 1) (by have h := hPositive movie; omega) (by omega)
  exact ⟨hLow.1, by change box.upper movie ≤ _; omega⟩

namespace ProjectedArray.MachineCollectorFace

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face left right : ℤ}
  {upper bound minWidth : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {S : LiteralMoviePorts M movie face upper bound forward U} {C : LiteralMovieChronology left right M}
  {parked : Fin S.count → PeriodicMovieClip M movie}

theorem original_time (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked) (p : Fin S.count) :
    let X := orientedSource forward (F.original p)
    X.start = (S.box p).lower movie ∧ X.start + (X.width : ℤ) = (S.box p).upper movie := by
  intro X
  let Y := S.asPeriodicMovieClip p
  have he : X.movieCells = Y.movieCells := (F.sourceCells p).trans (S.asPeriodicMovieClip_cells p).symm
  have hu : (S.box p).lower ∈ Y.movieCells := by
    rw [S.asPeriodicMovieClip_cells p]
    apply ((S.box p).mem_finsetCells_iff _).mpr
    intro j
    refine ⟨le_rfl, ?_⟩
    by_cases hj : j = S.normal p
    · subst j
      exact S.normal_pos p
    · exact sub_pos.mp (S.transverse p j hj).1
  obtain ⟨hs, ht⟩ := X.time_of_cells_eq Y he _ hu
  exact ⟨hs, ht.trans (by change (S.box p).lower movie + (S.movieWidth p : ℤ) = _; rw [S.movieWidth_cast]; ring)⟩

theorem original_footprint_subset
    (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked) (base : Finset (Site 3))
    (hSubset : ∀ u ∈ U, movie.removeNth u ∈ base) (p : Fin S.count) :
    (F.original p).outgoing.footprint.finsetCells ⊆ base := by
  let X := orientedSource forward (F.original p)
  intro v hv
  have hv' : v ∈ X.footprint.finsetCells := by cases forward <;> exact hv
  have hTime := F.original_time p
  change X.start = _ ∧ X.start + (X.width : ℤ) = _ at hTime
  have hPos := sub_pos.mp (S.transverse p movie (S.normal_ne p).symm).1
  let u : Site 4 := movie.insertNth X.start v
  have hCell : u ∈ X.movieCells := (mem_extrudedRegion _ _ _ _ u).mpr (by
    simp only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    exact ⟨le_rfl, by omega, hv'⟩)
  have hU : u ∈ U := S.cover ▸ (show u ∈ Finset.univ.biUnion (fun q => (S.box q).finsetCells) from
    Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, F.sourceCells p ▸ hCell⟩)
  simpa only [u, Fin.removeNth_insertNth] using hSubset u hU







end ProjectedArray.MachineCollectorFace

namespace ScheduledMovieRealization

theorem literal_machine_outer_streams_p2mProof_9b1abfe0ba51
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    {lw rw lb rb minimum : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    {parkedL : Fin Sₗ.count → PeriodicMovieClip M movie} {parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (hRoom : room.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo ∧
      (YL p).cut ≤ S.time.lo ∧ (YL p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hLate : ∀ p ∈ E, S.time.lo + ((H + middle + H : ℕ) : ℤ) ≤ (XR p).outgoing.start ∧
      S.time.lo + ((H + middle + H : ℕ) : ℤ) ≤ (YR p).arrival ∧
      (YR p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hNewLeft : ∀ p u, u ∈ (F.bridge p).cells → T.left.lower ≤ u movie)
    (hNewRight : ∀ p u, u ∈ (D.bridge p).cells → u movie < T.right.upper) :
    let base := (projectedLatticeBox A movie).finsetCells
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    let padL := J.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let padR := E.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    let closeTime := S.time.lo + ((H + middle : ℕ) : ℤ)
    (streams ∩ extrudedRegion movie S.time.lo H base = X.forward ∪ extrudedRegion movie S.time.lo H padL) ∧
    (streams ∩ extrudedRegion movie closeTime H base = X.backward ∪ extrudedRegion movie closeTime H padR) := by
  intro base channelL channelR streams padL padR closeTime
  let beginTime := S.time.lo
  let finishTime := S.time.lo + ((H + middle + H : ℕ) : ℤ)
  let eL := J.biUnion fun p => (XL p).cells
  let eR := E.biUnion fun p => (XR p).cells
  let yL := J.biUnion fun p => (YL p).cells
  let yR := E.biUnion fun p => (YR p).cells
  let fL := Finset.univ.biUnion fun p => (F.original p).cells
  let fR := Finset.univ.biUnion fun p => (D.original p).cells
  let bL := Finset.univ.biUnion fun p => (F.bridge p).cells
  let bR := Finset.univ.biUnion fun p => (D.bridge p).cells
  have hUnions : streams = ((eL ∪ yL) ∪ (fL ∪ bL)) ∪ ((eR ∪ yR) ∪ (fR ∪ bR)) :=
    congrArg₂ (· ∪ ·) (machine_channel_union J XL YL F.original F.bridge) (machine_channel_union E XR YR D.original D.bridge)
  have hBegin : beginTime + (H : ℤ) = T.left.lower := T.left_lower.symm
  have hClose : T.right.upper = closeTime := T.right_upper
  have hFinish : closeTime + (H : ℤ) = finishTime := by simp only [closeTime, finishTime, Nat.cast_add, add_assoc]
  have hOrder : T.left.upper ≤ T.right.lower := by
    rw [T.right_lower]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hLeftClose : T.left.lower ≤ closeTime := T.left.ordered.trans (hOrder.trans (hClose ▸ T.right.ordered))
  have hFirst : ∀ u ∈ eL, u movie < beginTime := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (((XL p).mem_cells_iff_interval u).mp hu).2.1.trans_le (hEarly p hp).1
  have hLast : ∀ u ∈ eR, finishTime ≤ u movie := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hLate p hp).1.trans (((XR p).mem_cells_iff_interval u).mp hu).1
  have hBeforeRight : ∀ u ∈ yL, u movie < closeTime := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (((YL p).mem_cells_iff_interval u).mp hu).2.1.trans_le
      ((forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).2.trans (hClose ▸ T.right.ordered))
  have hAfterLeft : ∀ u ∈ yR, T.left.lower ≤ u movie := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact T.left.ordered.trans ((backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).1.trans
      (((YR p).mem_cells_iff_interval u).mp hu).1)
  have hSourceL (p : Fin Sₗ.count) : ((F.original p).cut = beginTime + (H : ℤ) ∧ beginTime ≤ (F.original p).outgoing.start) ∧
      (F.original p).outgoing.footprint.finsetCells ⊆ base := by
    have hTime := F.original_time p
    have hEnd : (Sₗ.box p).upper movie = beginTime + (H : ℤ) := Sₗ.on_face p
    have hFit := Sₗ.box_time_in_slab p room.finsetCells beginTime H X.parts.birthStage.reserveSubset
    exact ⟨⟨hTime.2.trans hEnd, hFit.1.trans hTime.1.symm.le⟩,
      F.original_footprint_subset base (fun u hu => hRoom (((mem_extrudedRegion _ _ _ _ u).mp
        (X.parts.birthStage.reserveSubset hu)).2.2)) p⟩
  have hSourceR (p : Fin Sᵣ.count) : ((D.original p).arrival = closeTime ∧ (D.original p).incoming.width ≤ H) ∧
      (D.original p).outgoing.footprint.finsetCells ⊆ base := by
    have hTime := D.original_time p
    have hStart : (Sᵣ.box p).lower movie = closeTime := Sᵣ.on_face p
    have hFit := Sᵣ.box_time_in_slab p room.finsetCells closeTime H X.parts.deathStage.reserveSubset
    have hArrival : (D.original p).arrival = closeTime := hTime.1.trans hStart
    have hEnd : (D.original p).arrival + ((D.original p).incoming.width : ℤ) = (Sᵣ.box p).upper movie := hTime.2
    exact ⟨⟨hArrival, Int.ofNat_le.mp (by omega)⟩,
      D.original_footprint_subset base (fun u hu => hRoom (((mem_extrudedRegion _ _ _ _ u).mp
        (X.parts.deathStage.reserveSubset hu)).2.2)) p⟩
  have hThroughL (p : α) (hp : p ∈ J) : (YL p).outgoing.start ≤ beginTime ∧
      beginTime + (H : ℤ) ≤ (YL p).arrival + ((YL p).arrivalWidth : ℤ) ∧ (YL p).outgoing.footprint.finsetCells ⊆ base :=
    ⟨(show (YL p).outgoing.start ≤ (YL p).cut from le_add_of_nonneg_right (Int.natCast_nonneg _)).trans (hEarly p hp).2.1,
      (hBegin.le.trans T.left.ordered).trans ((forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).1.trans
        (le_add_of_nonneg_right (Int.natCast_nonneg _))), (hEarly p hp).2.2⟩
  have hThroughR (p : β) (hp : p ∈ E) : (YR p).outgoing.start ≤ closeTime ∧
      closeTime + (H : ℤ) ≤ (YR p).arrival + ((YR p).arrivalWidth : ℤ) ∧ (YR p).outgoing.footprint.finsetCells ⊆ base :=
    ⟨(show (YR p).outgoing.start ≤ (YR p).cut from le_add_of_nonneg_right (Int.natCast_nonneg _)).trans
        ((backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).2.trans (hClose ▸ T.right.ordered)),
      hFinish.le.trans ((hLate p hp).2.1.trans (le_add_of_nonneg_right (Int.natCast_nonneg _))), (hLate p hp).2.2⟩
  have hForward : (Finset.univ.biUnion fun p => (F.original p).outgoing.movieCells) = X.forward := by
    exact (Finset.biUnion_congr rfl (fun p _ => F.sourceCells p)).trans Sₗ.cover
  have hBackward : (Finset.univ.biUnion fun p => (D.original p).incoming.movieCells) = X.backward := by
    exact (Finset.biUnion_congr rfl (fun p _ => D.sourceCells p)).trans Sᵣ.cover
  constructor
  · let away := ((eL ∪ eR) ∪ yR) ∪ ((bL ∪ fR) ∪ bR)
    have hAway (_ : Unit) (_ : () ∈ ({()} : Finset Unit)) (u : Site 4) (hu : u ∈ away) :
        u movie < beginTime ∨ beginTime + (H : ℤ) ≤ u movie := by
      simp only [away, Finset.mem_union] at hu
      rcases hu with ((hu | hu) | hu) | ((hu | hu) | hu)
      · exact Or.inl (hFirst u hu)
      · exact Or.inr ((hBegin.le.trans hLeftClose).trans
          ((le_add_of_nonneg_right (Int.natCast_nonneg H)).trans (hFinish.symm ▸ hLast u hu)))
      · exact Or.inr (hBegin.le.trans (hAfterLeft u hu))
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        exact Or.inr (hBegin.le.trans (hNewLeft p u hu))
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        exact Or.inr ((hBegin.le.trans T.left.ordered).trans (hOrder.trans (D.originalAway p u hu)))
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        exact Or.inr ((hBegin.le.trans T.left.ordered).trans
          ((backward_bridge_bounds C hCount D.bridge p (D.terminalTime p).2.1 (D.terminalTime p).2.2).1.trans
            (((D.bridge p).mem_cells_iff_interval u).mp hu).1))
    have hRead := machine_outerSlab_stream_readback base beginTime H true J YL Finset.univ F.original
      ({()} : Finset Unit) (fun _ => away) hThroughL (fun p _ => hSourceL p) (by intro p; cases p; exact hAway ())
    simp only [Finset.singleton_biUnion, if_true, hForward] at hRead
    have hStream : streams = (yL ∪ fL) ∪ away := by rw [hUnions]; dsimp [away]; ac_rfl
    exact hStream.symm ▸ hRead
  · let away := ((eL ∪ eR) ∪ yL) ∪ ((bR ∪ fL) ∪ bL)
    have hAway (_ : Unit) (_ : () ∈ ({()} : Finset Unit)) (u : Site 4) (hu : u ∈ away) :
        u movie < closeTime ∨ closeTime + (H : ℤ) ≤ u movie := by
      simp only [away, Finset.mem_union] at hu
      rcases hu with ((hu | hu) | hu) | ((hu | hu) | hu)
      · exact Or.inl ((hFirst u hu).trans_le ((le_add_of_nonneg_right (Int.natCast_nonneg H)).trans (hBegin.le.trans hLeftClose)))
      · exact Or.inr (hFinish.le.trans (hLast u hu))
      · exact Or.inl (hBeforeRight u hu)
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        exact Or.inl ((hNewRight p u hu).trans_le hClose.le)
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        exact Or.inl ((F.originalAway p u hu).trans_le (hOrder.trans (hClose ▸ T.right.ordered)))
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        exact Or.inl ((((F.bridge p).mem_cells_iff_interval u).mp hu).2.1.trans_le
          ((forward_bridge_bounds C hCount F.bridge p (F.terminalTime p).2.1 (F.terminalTime p).2.2).2.trans
            (hClose ▸ T.right.ordered)))
    have hRead := machine_outerSlab_stream_readback base closeTime H false E YR Finset.univ D.original
      ({()} : Finset Unit) (fun _ => away) hThroughR (fun p _ => hSourceR p) (by intro p; cases p; exact hAway ())
    simp only [Finset.singleton_biUnion, Bool.false_eq_true, if_false, hBackward] at hRead
    have hStream : streams = (yR ∪ fR) ∪ away := by rw [hUnions]; dsimp [away]; ac_rfl
    exact hStream.symm ▸ hRead

end ScheduledMovieRealization
end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.literal_machine_outer_streams_p2mProof_9b1abfe0ba51 := @ContinuousRectangleTilings.ScheduledMovieRealization.literal_machine_outer_streams_p2mProof_9b1abfe0ba51
