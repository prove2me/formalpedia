-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.registered_machine_channel_pairing
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:17:40.691167+00:00
-- url     : https://prove2.me/submissions/d6acd375-da47-4891-ac2b-f7f8ff1af23a

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_8d.hex_39.Def_RectangleTilingsCollectorMachineSourceInterleave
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
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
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
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_df.hex_b8.Def_RectangleTilingsOrdinaryStationaryEnclosures
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_52.hex_2d.Def_RectangleTilingsGuardedMachineParkedFaces
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_f3.hex_5d.Def_RectangleTilingsOrientedParkedArrivals
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue

/-! Interleave original outside and machine source tags into the literal
left/right collector catalogues. Both the source-charge sum and full bridge
union are exact under this reindexing. No source is copied or dropped. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped BigOperators Classical



theorem collectorMachineShuffle_injective {α β μ ν : Type} :
    Function.Injective (collectorMachineShuffle (α := α) (β := β) (μ := μ) (ν := ν)) := by
  have hInv : Function.LeftInverse
      (collectorMachineShuffle (α := α) (β := μ) (μ := β) (ν := ν))
      (collectorMachineShuffle (α := α) (β := β) (μ := μ) (ν := ν)) := by
    rintro ((a | m) | (b | n)) <;> rfl
  exact hInv.injective

theorem collectorMachineShuffle_mem {α β μ ν : Type}
    (L : Finset α) (R : Finset β) (F : Finset μ) (B : Finset ν)
    (p : (α ⊕ μ) ⊕ (β ⊕ ν)) :
    p ∈ (L.disjSum F).disjSum (R.disjSum B) →
      collectorMachineShuffle p ∈ (L.disjSum R).disjSum (F.disjSum B) := by
  rintro hp
  rcases p with (a | m) | (b | n)
  all_goals simp only [collectorMachineShuffle, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hp ⊢
  all_goals exact hp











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







end ContinuousRectangleTilings.ScheduledMovieRealization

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



end ScheduledMovieRealization
end ContinuousRectangleTilings

end

/-! The finite key family of the final movie consists of its actual
outside channels and the two real machine channel families. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical

theorem registered_machine_channel_pairing_p2mProof_b9ef319142a7
    {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {start : ℤ} {H middle collar center : ℕ}
    (T : MachineRecodingTiming M start H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type} (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    {lw rw lb rb minimum : ℕ} { FL FR : Finset (Site 4)}
    (Sₗ : LiteralMoviePorts M movie (start + (H : ℤ)) lw lb true FL)
    (Sᵣ : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rw rb false FR)
    {parkedL : Fin Sₗ.count → PeriodicMovieClip M movie} {parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (room : Finset (Site 3))
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ start)
    (hLate : ∀ p ∈ E, start + ((H + middle + H : ℕ) : ℤ) ≤ (XR p).outgoing.start)
    (hOldL : ∀ u ∈ FL, movie.removeNth u ∈ room) (hOldR : ∀ u ∈ FR, movie.removeNth u ∈ room)
    (hRoomL : ∀ p ∈ J, Disjoint (YL p).outgoing.footprint.finsetCells room)
    (hRoomR : ∀ p ∈ E, Disjoint (YR p).outgoing.footprint.finsetCells room)
    (hParkBetween : ∀ p ∈ J, ∀ q ∈ E,
      Disjoint (YL p).outgoing.footprint.finsetCells (YR q).outgoing.footprint.finsetCells)
    (hParkMachine : ∀ p ∈ J.disjSum E, ∀ q,
      Disjoint (continuingLaneClip YL YR p).footprint.finsetCells
        (continuingLaneClip F.bridge D.bridge q).footprint.finsetCells)
    (hOutsideL : (J : Set α).PairwiseDisjoint (fun p => (XL p).cells ∪ (YL p).cells))
    (hOutsideR : (E : Set β).PairwiseDisjoint (fun p => (XR p).cells ∪ (YR p).cells))
    (hMachine : Pairwise fun p q => Disjoint
      (Sum.elim (fun i => (F.original i).cells ∪ (F.bridge i).cells) (fun i => (D.original i).cells ∪ (D.bridge i).cells) p)
      (Sum.elim (fun i => (F.original i).cells ∪ (F.bridge i).cells) (fun i => (D.original i).cells ∪ (D.bridge i).cells) q))
    (hMachineTime : ∀ p,
      (Sum.elim (fun i => (F.original i).cells ∪ (F.bridge i).cells) (fun i => (D.original i).cells ∪ (D.bridge i).cells) p) ⊆
        extrudedRegion movie start (H + middle + H) (projectedLatticeBox A movie).finsetCells) :
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let keys := (J.disjSum (Finset.univ : Finset (Fin Sₗ.count))).disjSum (E.disjSum (Finset.univ : Finset (Fin Sᵣ.count)))
    (keys : Set ((α ⊕ Fin Sₗ.count) ⊕ (β ⊕ Fin Sᵣ.count))).PairwiseDisjoint (Sum.elim channelL channelR) := by
  intro channelL channelR keys
  let outsideL (p : α) := (XL p).cells ∪ (YL p).cells
  let outsideR (p : β) := (XR p).cells ∪ (YR p).cells
  let outside := Sum.elim outsideL outsideR
  let original := Sum.elim F.original D.original
  let parked := Sum.elim F.bridge D.bridge
  let machine (p : Fin Sₗ.count ⊕ Fin Sᵣ.count) := (original p).cells ∪ (parked p).cells
  let finish := start + ((H + middle + H : ℕ) : ℤ)
  have hMachineEq (p : Fin Sₗ.count ⊕ Fin Sᵣ.count) : machine p =
      Sum.elim (fun i => (F.original i).cells ∪ (F.bridge i).cells)
        (fun i => (D.original i).cells ∪ (D.bridge i).cells) p := by cases p <;> rfl
  have hMachineTime' (p : Fin Sₗ.count ⊕ Fin Sᵣ.count) :
      machine p ⊆ extrudedRegion movie start (H + middle + H) (projectedLatticeBox A movie).finsetCells :=
    (hMachineEq p).symm ▸ hMachineTime p
  have hStart : start ≤ T.left.upper := by
    have ht := T.left.ordered
    rw [T.left_lower] at ht
    exact (le_add_of_nonneg_right (Int.natCast_nonneg H)).trans ht
  have hFinish : T.right.lower ≤ finish := by
    have h := T.right_upper
    have hh : T.right.upper ≤ finish := by rw [h]; dsimp only [finish]; push_cast; omega
    exact T.right.ordered.trans hh
  have hParkRightAfter (p : β) (hp : p ∈ E) : start ≤ (YR p).outgoing.start :=
    hStart.trans (backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).1
  have hParkLeftBefore (p : α) (hp : p ∈ J) : (YL p).arrival + ((YL p).arrivalWidth : ℤ) ≤ finish :=
    (forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).2.trans hFinish
  have hOutsideCross (p : α) (hp : p ∈ J) (q : β) (hq : q ∈ E) : Disjoint (outsideL p) (outsideR q) := by
    change Disjoint ((XL p).cells ∪ (YL p).cells) ((XR q).cells ∪ (YR q).cells)
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, (YL p).disjoint_of_lane_disjoint (YR q) (hParkBetween p hp q hq)⟩
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      have hx := (((XL p).mem_cells_iff_interval u).mp hu).2.1.trans_le (hEarly p hp)
      have hy := (hLate q hq).trans (((XR q).mem_cells_iff_interval u).mp hv).1
      dsimp [finish] at hy
      omega
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      exact (not_lt_of_ge ((hParkRightAfter q hq).trans (((YR q).mem_cells_iff_interval u).mp hv).1))
        ((((XL p).mem_cells_iff_interval u).mp hu).2.1.trans_le (hEarly p hp))
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      exact (not_lt_of_ge ((hLate q hq).trans (((XR q).mem_cells_iff_interval u).mp hv).1))
        ((((YL p).mem_cells_iff_interval u).mp hu).2.1.trans_le (hParkLeftBefore p hp))
  have hSourceRoom (p : Fin Sₗ.count ⊕ Fin Sᵣ.count) : (original p).outgoing.footprint.finsetCells ⊆ room := by
    cases p with
    | inl p => exact F.original_footprint_subset room hOldL p
    | inr p => exact D.original_footprint_subset room hOldR p
  have hOutsideMachine (p : α ⊕ β) (hp : p ∈ J.disjSum E) (q : Fin Sₗ.count ⊕ Fin Sᵣ.count) :
      Disjoint (outside p) (machine q) := by
    have hPark (Z : StraightMovieBridge M movie) (hZ : Disjoint Z.outgoing.footprint.finsetCells room)
        (hPark : Disjoint Z.outgoing.footprint.finsetCells (parked q).outgoing.footprint.finsetCells) :
        Disjoint Z.cells (machine q) :=
      Finset.disjoint_union_right.mpr ⟨Z.disjoint_of_lane_disjoint (original q) (hZ.mono_right (hSourceRoom q)),
        Z.disjoint_of_lane_disjoint (parked q) hPark⟩
    cases p with
    | inl p =>
      have hP := Finset.inl_mem_disjSum.mp hp
      change Disjoint ((XL p).cells ∪ (YL p).cells) (machine q)
      apply Finset.disjoint_union_left.mpr
      refine ⟨Finset.disjoint_left.mpr ?_, hPark (YL p) (hRoomL p hP) ?_⟩
      · intro u hu hx
        have ht := (mem_extrudedRegion _ _ _ _ u).mp (hMachineTime' q hx)
        exact (not_lt_of_ge ht.1) ((((XL p).mem_cells_iff_interval u).mp hu).2.1.trans_le (hEarly p hP))
      · rcases q with q | q
        · exact hParkMachine (.inl p) hp (.inl q)
        · exact hParkMachine (.inl p) hp (.inr q)
    | inr p =>
      have hP := Finset.inr_mem_disjSum.mp hp
      change Disjoint ((XR p).cells ∪ (YR p).cells) (machine q)
      apply Finset.disjoint_union_left.mpr
      refine ⟨Finset.disjoint_left.mpr ?_, hPark (YR p) (hRoomR p hP) ?_⟩
      · intro u hu hx
        have ht := (mem_extrudedRegion _ _ _ _ u).mp (hMachineTime' q hx)
        exact (not_lt_of_ge ((hLate p hP).trans (((XR p).mem_cells_iff_interval u).mp hu).1)) ht.2.1
      · rcases q with q | q
        · exact hParkMachine (.inr p) hp (.inl q)
        · exact hParkMachine (.inr p) hp (.inr q)
  let arranged := Sum.elim outside machine
  have hPair : ((J.disjSum E).disjSum ((Finset.univ : Finset (Fin Sₗ.count)).disjSum (Finset.univ : Finset (Fin Sᵣ.count))) :
      Set ((α ⊕ β) ⊕ (Fin Sₗ.count ⊕ Fin Sᵣ.count))).PairwiseDisjoint arranged := by
    rintro (p | p) hp (q | q) hq hn
    · have hp' := Finset.inl_mem_disjSum.mp hp
      have hq' := Finset.inl_mem_disjSum.mp hq
      cases p <;> cases q
      · exact hOutsideL (Finset.inl_mem_disjSum.mp hp') (Finset.inl_mem_disjSum.mp hq')
          (fun h => hn (congrArg (Sum.inl ∘ Sum.inl) h))
      · exact hOutsideCross _ (Finset.inl_mem_disjSum.mp hp') _ (Finset.inr_mem_disjSum.mp hq')
      · exact (hOutsideCross _ (Finset.inl_mem_disjSum.mp hq') _ (Finset.inr_mem_disjSum.mp hp')).symm
      · exact hOutsideR (Finset.inr_mem_disjSum.mp hp') (Finset.inr_mem_disjSum.mp hq')
          (fun h => hn (congrArg (Sum.inl ∘ Sum.inr) h))
    · exact hOutsideMachine p (Finset.inl_mem_disjSum.mp hp) q
    · exact (hOutsideMachine q (Finset.inl_mem_disjSum.mp hq) p).symm
    · change Disjoint (machine p) (machine q)
      rw [hMachineEq, hMachineEq]
      exact hMachine (fun h => hn (congrArg Sum.inr h))
  have hOrder (p : (α ⊕ Fin Sₗ.count) ⊕ (β ⊕ Fin Sᵣ.count)) :
      Sum.elim channelL channelR p = arranged (collectorMachineShuffle p) := by
    rcases p with ((p | p) | (p | p)) <;> rfl
  intro p hp q hq hn
  change Disjoint (Sum.elim channelL channelR p) (Sum.elim channelL channelR q)
  rw [hOrder, hOrder]
  exact hPair (collectorMachineShuffle_mem J E Finset.univ Finset.univ p hp)
    (collectorMachineShuffle_mem J E Finset.univ Finset.univ q hq) (collectorMachineShuffle_injective.ne hn)



end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.registered_machine_channel_pairing_p2mProof_b9ef319142a7 := @ContinuousRectangleTilings.ScheduledMovieRealization.registered_machine_channel_pairing_p2mProof_b9ef319142a7
