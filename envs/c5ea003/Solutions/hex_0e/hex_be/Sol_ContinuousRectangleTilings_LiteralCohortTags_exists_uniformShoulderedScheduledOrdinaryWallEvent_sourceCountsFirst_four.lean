-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedScheduledOrdinaryWallEvent_sourceCountsFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:29:06.488047+00:00
-- url     : https://prove2.me/submissions/01895aa8-66bc-4d48-b1a5-bf5ca0ad78cb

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
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_60.hex_07.Def_RectangleTilingsCohortHoldingRooms
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_2f.hex_62.Def_RectangleTilingsRegularLeadCohortCore
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_ff.hex_51.Def_RectangleTilingsProjectedCornerTubeClearance
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_a3.hex_d6.Def_RectangleTilingsStartingStreamEnclosure
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_a4.hex_6e.Def_RectangleTilingsLiteralStageLimits
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_17.hex_08.Def_RectangleTilingsNativeMixedCombRegistry
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_07.hex_50.Def_RectangleTilingsEventStationaryGuardBox
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_df.hex_48.Def_RectangleTilingsWallEventSourceOrder
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_30.hex_27.Def_RectangleTilingsShoulderedUpperPrimitives
import Definitions.hex_f8.hex_43.Def_RectangleTilingsShoulderedUniformWallActualGuardedEvent
import Definitions.hex_af.hex_d6.Def_RectangleTilingsShoulderedSelectedPreparedWallEvent
import Definitions.hex_ca.hex_ae.Def_RectangleTilingsShoulderedConstructedWallEvent
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_e8.hex_b6.Def_RectangleTilingsOrdinarySourceFarMargin
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_82.hex_bf.Def_RectangleTilingsJointNativeOwnerReceivers
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_b1.hex_d4.Def_RectangleTilingsActualEventCountBudget
import Theorems.hex_7d.hex_4d.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_uniformShoulderedConstructedWallRealizedEvent_sourceCountsFirst_four
import Theorems.hex_dd.hex_ff.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_literalOrientedEventGuards

/-!
# Open-corner absorption arenas

The two actual terminals of a hole use disjoint open arms. The
orientation can change independently on each base coordinate, allowing
literal contact at mixed upper and lower outer faces.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

















namespace OpenCornerArenas















end OpenCornerArenas









theorem openCornerArenas_recovers_footprint (F : HalfOpenLatticeBox 3) (reverse : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hf : ∀ j, F.upper j - F.lower j = (f j : ℤ)) :
    (openCornerArenas (openCornerAnchor F reverse) reverse f L).footprint = F := by
  have he : (![f 0, f 1, f 2] : Site 3) = fun j => (f j : ℤ) := by
    funext j
    fin_cases j <;> rfl
  change openCornerBox (openCornerAnchor F reverse) reverse ![0, 0, 0]
    (![f 0, f 1, f 2] : Site 3) = F
  rw [he]
  apply HalfOpenLatticeBox.ext <;> funext j
  · have h := hf j
    have hZero : (![0, 0, 0] : Site 3) j = 0 := by fin_cases j <;> rfl
    cases hr : reverse j
    · simp [openCornerBox, openCornerAnchor, hr, hZero]
    · simp [openCornerBox, openCornerAnchor, hr]
      omega
  · have h := hf j
    have hZero : (![0, 0, 0] : Site 3) j = 0 := by fin_cases j <;> rfl
    cases hr : reverse j
    · simp [openCornerBox, openCornerAnchor, hr]
      omega
    · simp [openCornerBox, openCornerAnchor, hr, hZero]













































end ContinuousRectangleTilings

end

/-! Physical input events, actual output arrays, and the literal converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray



namespace PhysicalCohortArrayPattern

variable {P : Finset (Box 4)} {M : ℕ+} {i : Fin 4}
  {input : Finset (Site 3)} {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}



theorem region_subset_room (A : PhysicalCohortArrayPattern P M i input O scale gap front bound) :
    A.region ⊆ O.finsetCells := by
  intro u hu
  obtain ⟨j, _, hJ⟩ := Finset.mem_biUnion.mp hu
  have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
  apply (O.mem_finsetCells_iff u).mpr
  intro t
  have h := ((arrayFootprint i (A.array j) scale).mem_finsetCells_iff u).mp hJ t
  have h' := A.clearance j t
  omega





end PhysicalCohortArrayPattern







end ContinuousRectangleTilings.ProjectedArray

end

/-! Uniformly fill literal event-free slabs of an actual directional problem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule





theorem DirectionalHoleKind.base_gap_of_not_run {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (hKind : kind.isBaseRun = false) (g₀ G : ℕ) (j : Fin 3) :
    kind.requiredGap g₀ G (movie.succAbove j) = G := by
  rw [DirectionalHoleKind.requiredGap.eq_def, if_neg (Fin.succAbove_ne _ _)]
  cases kind <;> first | rfl | cases hKind



end ContinuousRectangleTilings

end

/-! Literal port inventories retaining protected widths and actual row sources. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical



theorem projectedLatticeBox_reflect_movie (B : HalfOpenLatticeBox 4) (movie : Fin 4) (center : ℤ) :
    projectedLatticeBox (B.reflect movie center) movie = projectedLatticeBox B movie := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [projectedLatticeBox, Fin.removeNth, HalfOpenLatticeBox.reflect]



end ContinuousRectangleTilings.ProjectedArray

end

/-! Jointly select private far columns after fixed-width native F/G exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton







theorem horizontal_eq_normal_or_turn {i : Fin 3} (hi : i ≠ 2) {j : Fin 3} (hj : j ≠ 2) :
    j = i ∨ j = openCornerTurnAxis i := by
  fin_cases i <;> fin_cases j <;> simp_all [openCornerTurnAxis]







namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T fat minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T fat minSpan turnMargin extra F f L s axis cut)





end FixedApertureBentExit



end ContinuousRectangleTilings

end

/-! Every raw physical footprint meeting a scheduled short band is
separated in actual base space, including its admissible one-axis runs. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings











theorem physicalMovieBandInventory_projected_separation {ι : Type*}
    (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval)
    (G : ℤ) (hWidth : band.upper - band.lower ≤ G)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) G) :
    (physicalMovieBandInventory I B movie band : Set ι).Pairwise
      fun p q => (projectedLatticeBox (B p) movie).SeparatedBy (projectedLatticeBox (B q) movie) G := by
  intro p hp q hq hpq
  obtain ⟨hIp, z, hz, hzp⟩ := (mem_physicalMovieBandInventory I B movie band p).mp hp
  obtain ⟨hIq, t, ht, htq⟩ := (mem_physicalMovieBandInventory I B movie band q).mp hq
  exact (hSep hIp hIq hpq).projected_of_shortMovieBand movie band.lower band.upper z t hWidth
    ⟨hz.1, hz.2, hzp.1, hzp.2⟩ ⟨ht.1, ht.2, htq.1, htq.2⟩



end ContinuousRectangleTilings

end

/-! Widen a fixed-aperture native exit onto an exact late regular mesh. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton







theorem wideNativeGridScale_ge (T enlargement : ℕ) : T ≤ wideNativeGridScale T enlargement := by
  simpa [wideNativeGridScale] using Nat.mul_le_mul_right T (Nat.le_add_left 1 (8 * enlargement))

theorem wideNativeGridScale_period {M T : ℕ} (enlargement : ℕ) (hM : M ∣ T) :
    M ∣ wideNativeGridScale T enlargement :=
  hM.trans (dvd_mul_left T _)



/-- Each widened native cross section is exactly one coarse core
cross section, including the endpoint phases on both tangent axes. -/
theorem nativeLandingRoom_wideGrid_tangent (R : HalfOpenLatticeBox 3)
    (T enlargement : ℕ) (fine coarse : Site 3) (reflected : Bool) (cut : ℤ)
    (j : Fin 3) (hj : j ≠ 2) (hLabel : fine j = wideNativeFineLabel enlargement (coarse j)) :
    let B := nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected cut
    let C := placedGridCore (wideNativeGridScale T enlargement) coarse
    B.lower j = C.lower j ∧ B.upper j = C.upper j := by
  intro B C
  constructor <;>
    simp only [B, C, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
      placedGridCore, hLabel, wideNativeFineLabel, wideNativeGridWing, wideNativeGridScale, gridPitch,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] <;> ring









end ContinuousRectangleTilings

end

/-! Literal width and phase budgets for widened native delivery rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



/-- In either horizontal coordinate, the far room stands at the
original exit span or at that exit's actual turn endpoint. -/
theorem FixedApertureBentExit.farRoom_outward_near
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (hAxis : axis ≠ 2) (j : Fin 3) (hj : j ≠ 2) :
    let a := openCornerAnchor F s
    let R := placedGridRoom T X.far
    let z := if j = axis then (openCornerReach f L j : ℤ) + X.native.span else cut + X.turn
    if s j then R.upper j = a j - z else R.lower j = a j + z := by
  intro a R z
  rcases horizontal_eq_normal_or_turn hAxis hj with h | h
  · subst j
    have hp := X.native.profile.end_face
    have hs' := X.same axis (openCornerTurnAxis_ne axis).symm
    cases hs : s axis <;>
      simp [R, z, a, placedGridRoom, hs', openCornerGridExitLink, openCornerBox, hs] at hp ⊢ <;> omega
  · subst j
    have hp := X.turn_plane
    have hn := openCornerTurnAxis_ne axis
    cases hs : s (openCornerTurnAxis axis) <;>
      simp [R, z, a, hn, hs] at hp ⊢ <;> omega





end ContinuousRectangleTilings

end

/-! Upgrade literal native cuts to the late atlas fatness from the physical margins. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings



/-- The late raw-node spacing allowance is independent of the earlier
native aperture, and applies to every bounded subenclosure of the
actual guard family. -/
theorem nativeEnclosures_separated_of_raw_clearance {V : Type}
    (F R G : V → HalfOpenLatticeBox 3) (growth clearance margin : ℤ)
    (hRaw : Pairwise fun v u => (F v).SeparatedBy (F u) clearance)
    (hNest : ∀ v, (R v).IsNestedIn (G v))
    (hGrowth : ∀ v j, (F v).lower j - (G v).lower j ≤ growth ∧
      (G v).upper j - (F v).upper j ≤ growth)
    (hClear : margin + growth + growth ≤ clearance) :
    Pairwise fun v u => (R v).SeparatedBy (R u) margin := by
  intro v u hne
  apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions ((hRaw hne).lower_gap hClear)
  · intro j
    have h := hNest v j
    have hg := hGrowth v j
    exact ⟨by omega, by omega⟩
  · intro j
    have h := hNest u j
    have hg := hGrowth u j
    exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings

end

/-! Literal cuts and positive lattice gaps for the regular cohort atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



theorem placedGridRoom_separated_of_distinct_sites (T : ℕ) (hT : 0 < T)
    {p q : Site 3} (h : p ≠ q) :
    (placedGridRoom T p).SeparatedBy (placedGridRoom T q) (T : ℤ) := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ q j := by
    by_contra! he
    exact h (funext he)
  have hp : 0 < gridPitch T := by unfold gridPitch; positivity
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have h := mul_le_mul_of_nonneg_right (show p j + 1 ≤ q j by omega) hp.le
    rw [add_mul, one_mul] at h
    exact ⟨j, Or.inl (by change p j * gridPitch T + 3 * (T : ℤ) + T ≤ q j * gridPitch T
                         linarith [show gridPitch T = 4 * (T : ℤ) from rfl])⟩
  · have h := mul_le_mul_of_nonneg_right (show q j + 1 ≤ p j by omega) hp.le
    rw [add_mul, one_mul] at h
    exact ⟨j, Or.inr (by change q j * gridPitch T + 3 * (T : ℤ) + T ≤ p j * gridPitch T
                         linarith [show gridPitch T = 4 * (T : ℤ) from rfl])⟩



namespace LiteralCohortTags

open PrivateCohortComb

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
  (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)













end LiteralCohortTags

end ContinuousRectangleTilings

end

/-! Literal cap and lead attachments inside each actual placed cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open PrivateCohortComb RectilinearNetworkSkeleton

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
  (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)









theorem twoSidedCohortLayout_outputRoom
    (q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
    (hRead : ∀ z j, (W z).roomSite (terminal j) =
      reindexSite cohortRoutingAxes ((order z j).val.elim q array))
    (T : ℕ) (hT : 0 < T) (z : Cut S level len start top) :
    let L := twoSidedCohortLayout S level len start top W order side T hT z
    let cap := localCohortOutputRoom order z
    L.room cap = placedGridRoom T (array z) ∧ L.roomCore cap = placedGridCore T (array z) := by
  intro L cap
  let j := cohortOutputIndex S level len start top order z
  have hTag : (order z j).val = .inr z := by unfold j cohortOutputIndex; rw [Equiv.apply_symm_apply]
  have hSite := hRead z j
  rw [hTag] at hSite
  constructor
  · change (placedGridRoom T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hSite]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridRoom]
  · change (placedGridCore T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hSite]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridCore]



end ContinuousRectangleTilings.LiteralCohortTags

end

/-! The exact arrays born in one cohort can be held in its actual regular room. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {input : Finset (Site 3)}
  {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}





theorem holdingBoundary_atom (A : PhysicalCohortArrayPattern P M movie input O scale gap front bound)
    (t : Fin A.count) :
    A.holdingBoundary.atom (A.holdKey t) = A.array t := by
  cases h : A.array t with
  | mk tile anchor height =>
    have hEq := A.height t
    rw [h] at hEq
    change height = front at hEq
    simp [ArrayBoundary.atom, holdingBoundary, holdKey, h, hEq]

theorem holdingBoundary_footprintSupport (A : PhysicalCohortArrayPattern P M movie input O scale gap front bound) :
    A.holdingBoundary.footprintSupport = A.region := by
  classical
  ext x
  simp only [ArrayBoundary.footprintSupport, holdingBoundary, region, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨j, rfl⟩, hj⟩
    exact ⟨j, by simpa only [A.holdingBoundary_atom] using hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨A.holdKey j, ⟨j, rfl⟩, by simpa only [A.holdingBoundary_atom] using hj⟩



end ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

end

/-! Read the actual emitted array boundary back into its original room
catalogue.  The two atom clauses are exactly those retained by the cap
and prepared-event compilers, including each cut's own birth height.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

namespace ArrayBoundary



end ArrayBoundary

namespace PhysicalCohortArrayPattern

theorem emittedInventory_holding_readback
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale gap bound : ℕ}
    {ι : Type} [Fintype ι] (input : ι → Finset (Site 3)) (O : ι → HalfOpenLatticeBox 3)
    (front : ι → ℕ)
    (X : ∀ z, PhysicalCohortArrayPattern P M movie (input z) (O z) scale gap (front z) bound)
    (inventory : ArrayBoundary P movie scale)
    (hTo : ∀ z j, (((X z).array j).tile, ((X z).array j).anchor) ∈ inventory.carriers ∧
      inventory.atom (((X z).array j).tile, ((X z).array j).anchor) = (X z).array j)
    (hFrom : ∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = (X z).array j) :
    inventory.carriers = Finset.univ.biUnion (fun z => (X z).holdingBoundary.carriers) ∧
      (∀ z j, inventory.atom (((X z).array j).tile, ((X z).array j).anchor) = (X z).array j) ∧
      inventory.footprintSupport = Finset.univ.biUnion (fun z => (X z).region) := by
  have hCarriers : inventory.carriers = Finset.univ.biUnion (fun z => (X z).holdingBoundary.carriers) := by
    ext p
    constructor
    · intro hp
      obtain ⟨z, j, he⟩ := hFrom p hp
      have hk : p = (((X z).array j).tile, ((X z).array j).anchor) :=
        Prod.ext (congrArg Atom.tile he) (congrArg Atom.anchor he)
      apply Finset.mem_biUnion.mpr
      refine ⟨z, Finset.mem_univ _, ?_⟩
      rw [hk]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    · intro hp
      obtain ⟨z, _, hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp hp
      rw [← he]
      exact (hTo z j).1
  refine ⟨hCarriers, fun z j => (hTo z j).2, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨z, j, he⟩ := hFrom p hp
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simpa only [he] using hx⟩⟩
  · intro hx
    obtain ⟨z, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hp, he⟩ := hTo z j
    exact Finset.mem_biUnion.mpr ⟨(((X z).array j).tile, ((X z).array j).anchor), hp,
      by simpa only [he] using hx⟩

end PhysicalCohortArrayPattern



end ContinuousRectangleTilings.ProjectedArray

end

/-! A geometric stationary exclusion can extend past its positive enclosure. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

variable {d : ℕ} (B X : HalfOpenLatticeBox d)



theorem clippedGuard_nested (gap : ℕ) (hX : X.IsNestedIn B) :
    X.IsNestedIn (B.clippedGuard X gap) ∧ (B.clippedGuard X gap).IsNestedIn B := by
  constructor
  · intro j
    exact ⟨max_le (hX j).1 (by have h := Int.natCast_nonneg gap; omega),
      (hX j).2.1, le_min (hX j).2.2 (by have h := Int.natCast_nonneg gap; omega)⟩
  · intro j
    have hl : (B.clippedGuard X gap).lower j ≤ X.lower j :=
      max_le (hX j).1 (by have h := Int.natCast_nonneg gap; omega)
    have hu : X.upper j ≤ (B.clippedGuard X gap).upper j :=
      le_min (hX j).2.2 (by have h := Int.natCast_nonneg gap; omega)
    exact ⟨le_max_left _ _, hl.trans ((hX j).2.1.trans hu), min_le_left _ _⟩



theorem separatedBy_clippedGuard (gap : ℕ) {S : HalfOpenLatticeBox d} {g : ℤ}
    (h : S.SeparatedBy X (g + (gap : ℤ))) : S.SeparatedBy (B.clippedGuard X gap) g := by
  obtain ⟨j, hj | hj⟩ := h
  · have hw := (B.clippedGuard_under_expansion X gap j).1
    exact ⟨j, Or.inl (by omega)⟩
  · have hw := (B.clippedGuard_under_expansion X gap j).2
    exact ⟨j, Or.inr (by omega)⟩







end ContinuousRectangleTilings.HalfOpenLatticeBox

end

/-! Bound the real receiver registry before allocating its final lead rays. -/
set_option autoImplicit false
set_option maxHeartbeats 5300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The halo bound depends on the native transit and landing budgets.
The length of the later outer lead is entirely separate. -/
theorem nativeReceiverHalo_width_bound
    (R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (rawWidth margin M travel aperture mesh : ℕ)
    (hRaw : ∀ j, f j ≤ rawWidth) (hL : ∀ j, L j ≤ f j + margin + M)
    (hR : ∀ j, R.upper j - R.lower j ≤ (openCornerReach f L j : ℤ) +
      (travel : ℤ) + 2 * (aperture : ℤ) + 2 * (mesh : ℤ)) :
    ∀ j, (paletteHalo R 1).upper j - (paletteHalo R 1).lower j ≤
      ((2 * rawWidth + margin + M + travel + 2 * aperture + 2 * mesh + 2 : ℕ) : ℤ) := by
  intro j
  have hReach : openCornerReach f L j ≤ 2 * rawWidth + margin + M := by
    fin_cases j
    · have hf := hRaw 0
      have hl := hL 0
      change L 0 ≤ _
      omega
    · have hf := hRaw 1
      have hl := hL 1
      change L 1 + f 1 ≤ _
      omega
    · have hf := hRaw 2
      have hl := hL 2
      change L 2 ≤ _
      omega
  have ha := Int.ofNat_le.mpr hReach
  have hr := hR j
  simp only [paletteHalo, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  omega



/-- The actual tangential labels already leave ambient space for the
late comb. The original placement can pay that space by lengthening its
native reach, without changing the fine aperture or the output width. -/
theorem FixedApertureBentExit.coarseRoom_tangentInset
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (B R G : HalfOpenLatticeBox 3) (q : Site 3) (enlargement aperture : ℕ) (plane inset : ℤ)
    (hAxis : axis ≠ 2) (hF : F.IsNestedIn B) (hRG : R.IsNestedIn G)
    (hFine : ∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (q j)) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let D := placedGridRoom mesh q
    (∀ j ≠ (2 : Fin 3), R.lower j ≤ D.lower j ∧ D.upper j ≤ R.upper j) →
    (∀ j ≠ (2 : Fin 3), if s j then B.lower j + inset ≤ G.lower j else G.upper j + inset ≤ B.upper j) →
    (∀ j ≠ (2 : Fin 3), let r := (openCornerReach f L j : ℤ)
      let z := if j = axis then r + (X.native.span : ℤ) else cut + X.turn
      r + (aperture : ℤ) + wing ≤ z + T ∧ inset + mesh ≤ r + (aperture : ℤ)) →
    ∀ j ≠ (2 : Fin 3), B.lower j + inset ≤ D.lower j ∧ D.upper j + inset ≤ B.upper j := by
  intro mesh wing D hFit hAway hAmount j hj
  let a := openCornerAnchor F s
  let A := nativeLandingRoom R T wing X.far (s 2) plane
  let z := if j = axis then (openCornerReach f L j : ℤ) + X.native.span else cut + X.turn
  obtain ⟨hlo, hup⟩ := nativeLandingRoom_wideGrid_tangent R T enlargement X.far q (s 2) plane j hj (hFine j hj)
  change A.lower j = (placedGridCore mesh q).lower j at hlo
  change A.upper j = (placedGridCore mesh q).upper j at hup
  have hl : A.lower j = D.lower j + (mesh : ℤ) := by
    rw [hlo]
    rfl
  have hu : A.upper j + (mesh : ℤ) = D.upper j := by
    rw [hup]
    simp [D, placedGridCore, placedGridRoom]
    omega
  have he := X.farRoom_outward_near hAxis j hj
  change (if s j then (placedGridRoom T X.far).upper j = a j - z
    else (placedGridRoom T X.far).lower j = a j + z) at he
  have hi := hAmount j hj
  change (openCornerReach f L j : ℤ) + aperture + wing ≤ z + T ∧
    inset + mesh ≤ (openCornerReach f L j : ℤ) + aperture at hi
  have hD := hFit j hj
  have hG := hRG j
  have hFb := hF j
  have hFa := hAway j hj
  cases hs : s j
  · simp only [hs, Bool.false_eq_true, if_false] at he hFa
    have hA : A.lower j = a j + z + (T : ℤ) - (wing : ℤ) := by
      simp only [A, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore]
      change X.far j * gridPitch T = a j + z at he
      omega
    have ha : a j = F.lower j := by simp [a, openCornerAnchor, hs]
    exact ⟨by omega, by omega⟩
  · simp only [hs, if_true] at he hFa
    have hA : A.upper j = a j - z - (T : ℤ) + (wing : ℤ) := by
      simp only [A, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore]
      change X.far j * gridPitch T + 3 * (T : ℤ) = a j - z at he
      omega
    have ha : a j = F.upper j := by simp [a, openCornerAnchor, hs]
    exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings

end

/-! Select and read back the native guards of the original scheduled subband. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

/-- The original physically separated holes determine the actual
local carriers and every native exit for either orientation. The
stationary registry is included before any of their labels are chosen. -/
theorem exists_exactTopEventGuards {ι σ : Type} [DecidableEq ι] [Fintype σ]
    (M : ℕ+) (T pad fat enlargement countBound width stationaryWidth : ℕ)
    (wallReserve collarReserve landingDepth outerDepth : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) (hReserve : wallReserve < fat)
    (A : HalfOpenLatticeBox 4) (original : ι → HalfOpenLatticeBox 4) (I : Finset ι)
    (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (band : EventInterval) (reverse : Bool)
    (minimum clearance : ℕ) (stationaryBoxes : σ → HalfOpenLatticeBox 3)
    (stationaryActual : σ → Finset (Site 3)) (long : σ → Fin 3) (top : ℤ) (hTop : top = band.upper) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let extCount := Fintype.card σ * stationaryWidth
    let banBound := countBound * width + extCount
    let extra := paddedWideLandingBudget T enlargement fat (2 * countBound) banBound
    let travel := extra + 4 * T + landingDepth
    let near := fat + mesh
    let margin := max fat collarReserve
    let radius := 2 * width + margin + (M : ℕ) + travel + fat + mesh + outerDepth + near
    let growth := (radius : ℤ) + 2 * (mesh : ℤ)
    let B := projectedLatticeBox A movie
    let S := regularPhysicalMovieBandInventory I original movie kind band
    let V := ↥S
    let F (p : V) := projectedLatticeBox (original p.val) movie
    let f (p : V) (j : Fin 3) := ((F p).upper j - (F p).lower j).toNat
    let len (p : ι) := ((original p).upper movie - (original p).lower movie).toNat
    let level (p : ι) := if reverse then (band.lower + band.upper) - ((original p).lower movie + (len p : ℤ))
      else (original p).lower movie
    let slots := Slot S level len band.lower top
    let own := eventOwner S level len band.lower top
    let axis := LiteralCohortTags.axis S level len band.lower top
    let statHalo (p : σ) := paletteHalo (stationaryBoxes p) 1
    let blocked (j : Fin 3) :=
      (stationaryLeadBans (Finset.univ : Finset σ) statHalo long mesh j).image (wideNativeFineLabel enlargement)
    let banned (j : Fin 3) := blockedCohortMeshLabels (Finset.univ : Finset V) F T j ∪ blocked j
    (∀ p j, j ≠ long p → (statHalo p).upper j - (statHalo p).lower j ≤ (stationaryWidth : ℤ)) →
    I.card ≤ countBound → 14 * T + 3 * pad ≤ minimum →
    2 * (radius + 2 * mesh) + 1 ≤ clearance → radius + 4 * mesh ≤ clearance →
    band.upper - band.lower ≤ (clearance : ℤ) →
    (∀ j ≠ movie, 2 * ((radius : ℤ) + 2 * mesh) + 1 ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (original p) movie M minimum width clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (original p).SeparatedBy (original q) (clearance : ℤ)) →
    (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
    (∀ p, (stationaryBoxes p).IsNestedIn B) →
    (∀ v p, (F v).SeparatedBy (stationaryBoxes p) (growth + 1)) →
    let Certificate (L : V → Fin 3 → ℕ) (side : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3) : Prop :=
      let anchor (v : V) := openCornerAnchor (F v) (side v)
      let cut (t : slots) := ((openCornerReach (f (own t)) (L (own t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
      let carrier (v : V) := (openCornerArenas (anchor v) (side v) (f v) (L v)).carrier
      let station := Finset.univ.biUnion stationaryActual
      (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j ∧ L v j < f v j + margin + M) ∧
      (∀ v j, fat ≤ f v j ∧ f v j ≤ width) ∧
      (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn B) ∧
      (∀ v j, IsCoarseAtlasCut B 0 mesh fat j ((G v).lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j ((G v).upper j)) ∧
      (∀ v j, (openCornerAmbientLo (anchor v) (side v) (G v) j = 0 ∧ openCornerAmbientLo (anchor v) (side v) B j = 0) ∨
        openCornerAmbientLo (anchor v) (side v) (G v) j ≤ -(fat : ℤ) - (mesh : ℤ)) ∧
      (∀ v j, ((openCornerReach (f v) (L v) j + travel + fat + mesh + (if j = 2 then outerDepth else 0) : ℕ) : ℤ) ≤
        openCornerAmbientHi (anchor v) (side v) (G v) j) ∧
      (∀ v j, if side v j then B.lower j + (fat : ℤ) ≤ (G v).lower j else (G v).upper j + (fat : ℤ) ≤ B.upper j) ∧
      (∀ v j, (if side v j then (G v).upper j = B.upper j else (G v).lower j = B.lower j) →
        openCornerAmbientLo (anchor v) (side v) (G v) j = 0) ∧
      (∀ v j, (F v).lower j - (G v).lower j ≤ growth ∧ (G v).upper j - (F v).upper j ≤ growth) ∧
      (Pairwise fun v w => (G v).SeparatedBy (G w) 1) ∧
      (∀ v p, (G v).SeparatedBy (stationaryBoxes p) 1) ∧
      (∀ v, (carrier v).IsNestedIn (G v)) ∧
      (Pairwise fun v w => Disjoint (carrier v).finsetCells (carrier w).finsetCells) ∧
      (∀ v, (carrier v).finsetCells ⊆ B.finsetCells ∧ Disjoint (carrier v).finsetCells station) ∧
      station ⊆ B.finsetCells ∧
      (∀ t, (wallReserve : ℤ) < cut t) ∧
      let J := Fin ((banBound + Fintype.card slots + 1) * (8 * enlargement + 1) + Fintype.card slots)
      ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
          (F (own t)) (f (own t)) (L (own t)) (side (own t)) (axis t) (cut t))
        (coarse : slots → Site 3),
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧
          (X t).far j ∉ banned j ∧ coarse t j ∉ stationaryLeadBans (Finset.univ : Finset σ) statHalo long mesh j) ∧
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
        (∀ t, let j := openCornerTurnAxis (axis t)
          (openCornerReach (f (own t)) (L (own t)) j : ℤ) + (fat : ℤ) ≤ cut t ∧
          cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤ (openCornerReach (f (own t)) (L (own t)) j : ℤ) + extra) ∧
        ∀ t j, j ≠ (2 : Fin 3) → let r := (openCornerReach (f (own t)) (L (own t)) j : ℤ)
          let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
          r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + fat ≤ r + extra
    ∃ (Lall : ι → Fin 3 → ℕ) (sideAll : ι → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
      Certificate (fun v => Lall v.val) (fun v => sideAll v.val) G := by
  subst top
  intro mesh wing extCount banBound extra travel near margin radius growth B S V F f len level slots own axis statHalo blocked banned
    hStatWidth hCount hOpening hGap hWall hBand hAmbient hGeom hSep hActual hStationIn hStationPair Certificate
  obtain ⟨L, side, G, hG⟩ :=
    exists_literalOrientedEventGuards M T pad fat enlargement countBound width stationaryWidth
      wallReserve collarReserve landingDepth outerDepth hFat hFT hPad hReserve A original I movie kind band
      reverse minimum clearance stationaryBoxes stationaryActual long hStatWidth hCount hOpening hGap hWall hBand
      hAmbient hGeom hSep hActual hStationIn hStationPair
  let Lall (p : ι) := if hp : p ∈ S then L ⟨p, hp⟩ else 0
  let sideAll (p : ι) := if hp : p ∈ S then side ⟨p, hp⟩ else fun _ => false
  have hL : (fun v : V => Lall v.val) = L := funext fun v => dif_pos v.property
  have hSide : (fun v : V => sideAll v.val) = side := funext fun v => dif_pos v.property
  refine ⟨Lall, sideAll, G, ?_⟩
  rw [hL, hSide]
  exact hG

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Read the true array rooms from the selected, disjoint cohort combs. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton PrivateCohortComb

theorem twoSidedCohortArrayRooms_separated
    {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
    (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
    (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
      ↥(cohortCombMembers S level len start top z))
    (q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
    (hLabels : ∀ z j, (W z).roomSite (terminal j) =
      reindexSite cohortRoutingAxes ((order z j).val.elim q array))
    (mesh : ℕ) (hMesh : 0 < mesh)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena) :
    Pairwise fun z u => (placedGridCore mesh (array z)).SeparatedBy (placedGridCore mesh (array u)) (mesh : ℤ) := by
  have hInside (z : Cut S level len start top) :
      (placedGridRoom mesh (reindexSite cohortRoutingAxes (array z))).finsetCells ⊆
        ((W z).physical mesh hMesh).arena := by
    let j := cohortOutputIndex S level len start top order z
    have hTag : (order z j).val = .inr z := by
      unfold j cohortOutputIndex
      rw [Equiv.apply_symm_apply]
    have hSite := hLabels z j
    rw [hTag] at hSite
    intro x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨Sum.inl (terminal j), Finset.mem_univ _, ?_⟩
    change x ∈ (placedGridRoom mesh ((W z).roomSite (terminal j))).finsetCells
    rwa [hSite]
  have hArray : Function.Injective array := by
    intro z u hLabel
    by_contra hne
    let R := placedGridRoom mesh (reindexSite cohortRoutingAxes (array z))
    have hInsideR : R.lower ∈ R.finsetCells := by
      apply (R.mem_finsetCells_iff _).mpr
      intro j
      have hm := Int.natCast_pos.mpr hMesh
      change R.lower j ≤ R.lower j ∧ R.lower j < R.lower j + 3 * (mesh : ℤ)
      omega
    have hLeft := hInside z hInsideR
    have hRight := hInside u (show R.lower ∈ (placedGridRoom mesh (reindexSite cohortRoutingAxes (array u))).finsetCells by
      rw [← hLabel]
      exact hInsideR)
    exact Finset.disjoint_left.mp (hPair hne) hLeft hRight
  intro z u hne
  have h := placedGridRoom_separated_of_distinct_sites mesh hMesh (fun he => hne (hArray he))
  have hNest (p : Site 3) (j : Fin 3) :
      (placedGridRoom mesh p).lower j ≤ (placedGridCore mesh p).lower j ∧
      (placedGridCore mesh p).upper j ≤ (placedGridRoom mesh p).upper j := by
    have hm := Int.natCast_nonneg mesh
    simp only [placedGridRoom, placedGridCore]
    omega
  obtain ⟨j, hj | hj⟩ := h
  · have hz := (hNest (array z) j).2
    have hu := (hNest (array u) j).1
    exact ⟨j, Or.inl (by omega)⟩
  · have hz := (hNest (array z) j).1
    have hu := (hNest (array u) j).2
    exact ⟨j, Or.inr (by omega)⟩

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Combine literal held rooms with positive enclosures of stationary rods. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem ProjectedArray.PhysicalCohortArrayPattern.holdingBoundary_chart_data
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {input : Finset (Site 3)}
    {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}
    (A : PhysicalCohortArrayPattern P M movie input O scale gap front bound) :
    A.holdingBoundary.carriers.card ≤ bound ∧
      (∀ p ∈ A.holdingBoundary.carriers, ∀ j,
        O.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.holdingBoundary.atom p) scale).lower j ∧
        (arrayFootprint movie (A.holdingBoundary.atom p) scale).upper j + (gap : ℤ) ≤ O.upper j) ∧
      ((A.holdingBoundary.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (A.holdingBoundary.atom p) scale).SeparatedBy
          (arrayFootprint movie (A.holdingBoundary.atom q) scale) (gap : ℤ)) := by
  refine ⟨Finset.card_image_le.trans (by simpa using A.count_le), ?_, ?_⟩
  · intro p hp j
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    rw [A.holdingBoundary_atom]
    exact A.clearance t j
  · intro p hp q hq hpq
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hq
    rw [A.holdingBoundary_atom, A.holdingBoundary_atom]
    exact A.separated t u (fun h => hpq (congrArg _ h))

namespace LiteralCohortTags



namespace OrdinaryStationaryAtlas

variable {σ τ : Type} {Q : Finset (Box 3)} {B : HalfOpenLatticeBox 3}
  {phase : Site 3} {mesh fat width : ℕ}
  {xs : σ → Finset (Site 3)} {ys : τ → Finset (Site 3)}
  {xLong : σ → Fin 3} {yLong : τ → Fin 3}





end OrdinaryStationaryAtlas
end LiteralCohortTags
end ContinuousRectangleTilings

end

/-! Fill a literal scheduled ordinary event with its actual native exits and rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton PrivateCohortComb





/-- The literal scheduled band determines the native guards, exit paths,
regular cohort combs, source streams and grouped array rooms. The same
construction works in either time orientation. -/
theorem exists_uniformShoulderedScheduledOrdinaryWallEvent_sourceCountsFirst_four_p2mProof_c83819ed487b {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : scheduledWallStatement P movie true := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedConstructedWallRealizedEvent_sourceCountsFirst_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, sourceRadius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve guard hg
  refine ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, sourceRadius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq, c, d, period, hCD, hc, hd, hMP, hPeriod,
    fun reserve hR hr scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear, hNativeFat, hNativeClear,
    periodicFat, K, receiverAperture, receiverClear, hRAp, hRClear, solve⟩ := solve reserve hR hr scaleFloor
  refine ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear,
    hNativeFat, hNativeClear, periodicFat, K, receiverAperture, receiverClear, hRAp, hRClear, fun baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPT, hMT, hOpening, hOpenFit, enlarge, solve⟩ := solve baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening,
    hOpenFit, enlarge, fun maxPorts => ?_⟩
  obtain ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, solve⟩ := solve maxPorts
  refine ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, fun stationaryBound => ?_⟩
  obtain ⟨qFat, qClear, hQFat, hQClear, solve⟩ := solve stationaryBound
  refine ⟨qFat, qClear, hQFat, hQClear, ?_⟩
  intro packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgRec hdRec hgN hgR hDep
  let bound := sourceBound nativeGap nativeDepth
  have solve := @solve packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgRec hdRec hgN hgR hDep
  intro ι σ κ _ _ ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hSeparated hGlobal
    held clipIndex clips stationaryBoxes stationaryActual long clear collarMargin arrayGap stationaryGuard
    S V B start height top center len level Fbox lanes stationary T D slots physical
    hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hHeight hClear hClearStation
    enlargement nodeAperture collarReserve slack landingDepth margin stationaryWidth minimumLead roomMargin compartment
    mesh extCount banBound extra travel carrierMargin rawWidth nSlots nCuts size nObs deck spine combReserve inset
    outerDepth radius growth required statHalo
    hNodeAp hNodePad hReserveAp hWallFat hPhysicalMin hOpeningMin hCollarBudget
    hSlackCollar hSlackNative hGuardAp hGuardSlack hRequiredMargin hRequiredChart hLandRec hLandMargin hMarginMesh hLandBudget
    hLateMargin hMarginCollar hInsetCollar hGap hGapWall hPhysInset hPhysPair hPhysGuard hBand hAmbientGrowth
    hActual hStatIn hStationRaw hStationWidth hCutPad hLeadMin hMinInset hComb hComp hCompWidth
    hMeshFat hAmbient hSCut hSP hSNonspan hSS hDepth hCoreWide hWidthR hFatR hCollarR
    hWindow hRegularMesh hArrayGap hPackWidth hShoulderMesh hFarMesh hInterior
  let f (p : ι) (j : Fin 3) := ((Fbox p).upper j - (Fbox p).lower j).toNat
  let wing := wideNativeGridWing fineT enlargement
  have hTop : sub.lower + (sub.width : ℤ) = sub.upper := by rw [sub.width_cast]; omega
  have hAP : 0 < nodeAperture := by omega
  have hAT : nodeAperture ≤ fineT := hNodePad.trans hPadT
  have hMesh : 0 < mesh := (hAP.trans_le hAT).trans_le (wideNativeGridScale_ge fineT enlargement)
  let foreign (p : σ) := B.clippedGuard (stationaryBoxes p) stationaryGuard
  have hForeignBoxes (p : σ) : (stationaryBoxes p).IsNestedIn (foreign p) ∧ (foreign p).IsNestedIn B :=
    B.clippedGuard_nested (stationaryBoxes p) stationaryGuard (hStatIn p)
  have hForeignActual (p : σ) : stationaryActual p ⊆ (foreign p).finsetCells :=
    (hActual p).trans (hForeignBoxes p).1.finsetCells_subset
  have hForeignRaw (v : V) (p : σ) : (Fbox v.val).SeparatedBy (foreign p) (growth + 1) :=
    B.separatedBy_clippedGuard (stationaryBoxes p) stationaryGuard (hStationRaw v p)
  obtain ⟨Lall, sideAll, G, hL, hRawWidth, hFG, hCuts, hNear, hFar, hAway, hCopy, hGrow, hPair, hGS,
    hCar, hCarPair, hCarFit, hStat, hTurnCut, native, coarse, hCoarse, hInj, hBend, hWindowLocal⟩ :=
    exists_exactTopEventGuards M fineT pad nodeAperture enlargement maxPorts maxWidth stationaryWidth
      reserve collarReserve landingDepth outerDepth hAP hAT hNodePad hReserveAp ambient original I movie kind sub reverse
      physicalMinimum physicalClearance foreign stationaryActual long top hTop hStationWidth hMax hOpeningMin
      hGap hGapWall hBand hAmbientGrowth hGeom hSeparated hForeignActual (fun p => (hForeignBoxes p).2) hForeignRaw
  let L (v : V) := Lall v.val
  let side (v : V) := sideAll v.val
  let a (p : ι) := openCornerAnchor (Fbox p) (sideAll p)
  let A (p : ι) := openCornerArenas (a p) (sideAll p) (f p) (Lall p)
  let F (p : ι) := (A p).footprint.finsetCells
  let carrier (p : ι) := (A p).carrier.finsetCells
  let own := eventOwner S level len start top
  have hCarrier v : carrier v.val = (openCornerArenas (openCornerAnchor (Fbox v.val) (side v))
      (side v) (f v.val) (L v)).carrier.finsetCells := rfl
  have hCarrierPair : (S : Set ι).PairwiseDisjoint carrier := by
    intro p hp q hq hne
    change Disjoint (carrier p) (carrier q)
    rw [hCarrier (⟨p, hp⟩ : V), hCarrier (⟨q, hq⟩ : V)]
    exact hCarPair (show (⟨p, hp⟩ : V) ≠ ⟨q, hq⟩ from fun h => hne (congrArg Subtype.val h))
  have hCarrierFit (p : ι) (hp : p ∈ S) :
      carrier p ⊆ B.finsetCells ∧ Disjoint (carrier p) stationary := by
    let v : V := ⟨p, hp⟩
    rw [show p = v.val by rfl, hCarrier v]
    exact hCarFit v
  have hPer (p : ι) (hp : p ∈ S) (j : Fin 3) : f p j ≤ Lall p j ∧ (M : ℕ) ∣ Lall p j := by
    let v : V := ⟨p, hp⟩
    exact ⟨(Nat.le_add_right _ _).trans (hL v j).2.1, (hL v j).1⟩
  have hMem (v : V) := (mem_regularPhysicalMovieBandInventory I original movie kind sub v.val).mp v.property
  have hSize (v : V) (j : Fin 3) : (f v.val j : ℤ) = (Fbox v.val).upper j - (Fbox v.val).lower j :=
    Int.toNat_of_nonneg (sub_nonneg.mpr ((hGeom v.val (hMem v).1.1).nested (movie.succAbove j)).2.1)
  have hPhysicalWidths (v : V) (j : Fin 3) : physicalMinimum ≤ f v.val j := by
    apply Int.ofNat_le.mp
    rw [hSize]
    exact (hGeom v.val (hMem v).1.1).minimum_width (movie.succAbove j)
  have hFoot (v : V) : F v.val = (Fbox v.val).finsetCells := by
    apply congrArg HalfOpenLatticeBox.finsetCells
    exact openCornerArenas_recovers_footprint (Fbox v.val) (sideAll v.val) (f v.val) (Lall v.val) (fun j => (hSize v j).symm)
  have hHistory' : held.footprintSupport ∪ lanes ⊆
      B.finsetCells \ ((parkedBandPorts S start height level len).biUnion F ∪ realized.eventRunStationary C₀) := by
    have he : (parkedBandPorts S start height level len).biUnion F =
        (parkedBandPorts S start height level len).biUnion (fun p => (Fbox p).finsetCells) := by
      apply Finset.biUnion_congr rfl
      intro p hp
      have hp' : p ∈ S := (Finset.mem_filter.mp hp).1
      exact hFoot ⟨p,hp'⟩
    rwa [he]
  have hMargins (p : ι) (hp : p ∈ S) (hl : 0 < len p) (hs : start < level p) (ht : level p < top) :
      minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p := by
    let t : slots := ⟨(p, false), mem_tags.mpr ⟨hp, hl, hs, ht⟩⟩
    let z := slotCut S level len start top t
    have h := (hCutPad z).1
    change start + ((max lower minimum : ℕ) : ℤ) ≤ level p at h
    have hMinPhysical : minimum ≤ physicalMinimum := by omega
    refine ⟨hMinPhysical.trans (hPhysicalWidths ⟨p, hp⟩ 0), ?_⟩
    have hm : (minimum : ℤ) ≤ ((max lower minimum : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_right lower minimum)
    omega
  have hRawDis : (I : Set ι).PairwiseDisjoint fun p => (original p).finsetCells :=
    fun p hp q hq hne => (hSeparated hp hq hne).disjoint_finsetCells (Int.natCast_nonneg physicalClearance)
  let nativeLabels := Fin ((banBound + Fintype.card slots + 1) * (8 * enlargement + 1) + Fintype.card slots)
  have hNativeApplication := solve (J := nativeLabels) ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hRawDis hGlobal
    held clipIndex clips sideAll Lall stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
  have applyNative := hNativeApplication hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory'
    hCarrierPair (fun p hp => (hCarrierFit p hp).1) hStat (fun p hp => (hCarrierFit p hp).2)
    hPer hMargins hHeight hClear hClearStation (Nat.zero_lt_of_lt hReserveAp |>.trans_le
      (hNodePad.trans (hPadT.trans (by omega))))
  have hFar' (v : V) (j : Fin 3) :
      (openCornerReach (f v.val) (L v) j : ℤ) + (travel : ℤ) + (nodeAperture : ℤ) + mesh +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤
        openCornerAmbientHi (openCornerAnchor (Fbox v.val) (side v)) (side v) (G v) j := by
    have h : ((openCornerReach (f v.val) (L v) j + travel + nodeAperture + mesh +
        (if j = 2 then outerDepth else 0) : ℕ) : ℤ) ≤ _ := hFar v j
    by_cases hj : j = 2
    · simp only [if_pos hj, Nat.cast_add] at h ⊢
      exact h
    · simp only [if_neg hj, Nat.cast_add, Nat.cast_zero] at h ⊢
      exact h
  let cut (t : slots) := ((openCornerReach (f (own t).val) (L (own t)) (openCornerTurnAxis (axis S level len start top t)) +
    nodeAperture + wing : ℕ) : ℤ)
  let banned (j : Fin 3) := blockedCohortMeshLabels (Finset.univ : Finset V) (fun v => Fbox v.val) fineT j ∪
    (stationaryLeadBans (Finset.univ : Finset σ) statHalo long mesh j).image (wideNativeFineLabel enlargement)
  have hsWin (t : slots) (j : Fin 3) (hj : j ≠ 2) := (hCoarse t j hj)
  obtain ⟨C, N, hFit, hGrowN, hAtlas, finish⟩ :=
    applyNative G enlargement outerDepth nodeAperture slack landingDepth margin growth coarse
      banned (wing + nodeAperture) nodeAperture extra cut native hNodeAp hAT hNodePad
      (by omega) hAP (fun v j => ⟨(hRawWidth v j).1, (hL v j).2.1⟩)
      (fun t => (Nat.le_add_left _ _).trans (native t).native.span_min) hBend hWindowLocal
      (fun t j hj => ⟨(hsWin t j hj).1, (hsWin t j hj).2.1⟩) hInj
      (fun _ => Finset.subset_union_left) hRequiredMargin hRequiredChart hLandRec hLandMargin hMarginMesh
      (by
        intro v j _
        apply Int.ofNat_le.mpr
        have h := (hL v j).2.2.1
        have hL : L v j ≤ openCornerReach (f v.val) (L v) j := by fin_cases j <;> simp [openCornerReach]
        exact hMarginCollar.trans ((Nat.le_add_left _ _).trans (h.trans hL)))
      hNear hFar'
      (fun i j => (le_max_right _ _).trans (hPhysicalMin.trans (hPhysicalWidths (own i.val) j)))
      (fun i j => by
        simpa only [Nat.add_assoc] using
          (Nat.add_le_add_left (hCollarBudget j) _).trans (hL (own i.val) j).2.2.1)
      (fun i j => (le_max_left _ _).trans (hPhysicalMin.trans (hPhysicalWidths (own i.val) j)))
      hSlackCollar hSlackNative hGuardAp hGuardSlack (Nat.le_add_right _ _) hWallFat hWallFat hTurnCut hLandBudget
      hLateMargin (by
        have hM : 0 ≤ gridPitch mesh := by simp [gridPitch]
        change growth + ((chartFat : ℤ) + gridPitch mesh) ≤ (physicalClearance : ℤ) at hPhysInset
        omega) (fun v => (hFG v).1) (fun v => (hFG v).2) hCuts hAway hCopy hGrow
  let R (v : V) := (N v).box
  have hHalo (v : V) (j : Fin 3) :
      (paletteHalo (R v) (stationaryGuard + 1)).upper j -
        (paletteHalo (R v) (stationaryGuard + 1)).lower j ≤ (rawWidth : ℤ) := by
    have h := nativeReceiverHalo_width_bound (R v) (f v.val) (L v) maxWidth carrierMargin M travel nodeAperture mesh
      (fun j => (hRawWidth v j).2) (fun j => (hL v j).2.2.2.le) (hGrowN v) j
    dsimp only [paletteHalo, rawWidth] at h ⊢
    push_cast at h ⊢
    omega
  have hAwayLarge (v : V) (j : Fin 3) : if side v j then B.lower j + inset ≤ (G v).lower j
      else (G v).upper j + inset ≤ B.upper j := by
    have hm := (hGeom v.val (hMem v).1.1).boundary_gaps (movie.succAbove j)
    rw [(kind v.val).base_gap_of_not_run (hMem v).2 physicalMinimum physicalClearance j] at hm
    have hLow : (Fbox v.val).lower j = B.lower j ∨ (physicalClearance : ℤ) ≤ (Fbox v.val).lower j - B.lower j := hm.1
    have hHi : (Fbox v.val).upper j = B.upper j ∨ (physicalClearance : ℤ) ≤ B.upper j - (Fbox v.val).upper j := hm.2
    have hG : (Fbox v.val).IsNestedIn (G v) := (hFG v).1
    obtain ⟨hNL, _, hNU⟩ := hG j
    have hW : if side v j then B.lower j + (nodeAperture : ℤ) ≤ (G v).lower j
        else (G v).upper j + (nodeAperture : ℤ) ≤ B.upper j := hAway v j
    have hp := Int.ofNat_lt.mpr hAP
    have he : (Fbox v.val).lower j - (G v).lower j ≤ growth ∧
        (G v).upper j - (Fbox v.val).upper j ≤ growth := hGrow v j
    cases hs : side v j
    · simp only [hs, Bool.false_eq_true, if_false] at hW ⊢
      rcases hHi with hh | hh <;> omega
    · simp only [hs, if_true] at hW ⊢
      rcases hLow with hh | hh <;> omega
  have hOld (t : slots) (j : Fin 3) (hj : j ≠ 2) :
      B.lower j + inset ≤ (placedGridRoom mesh (coarse t)).lower j ∧
      (placedGridRoom mesh (coarse t)).upper j + inset ≤ B.upper j := by
    apply (native t).coarseRoom_tangentInset B (R (own t)) (G (own t)) (coarse t) enlargement nodeAperture
      (N (own t)).cut inset (axis_ne_vertical S level len start top t)
      (fun j => (hGeom (own t).val (hMem (own t)).1.1).nested (movie.succAbove j)) (N (own t)).nested
      (fun j hj => (hsWin t j hj).1) (hFit t) (fun j _ => hAwayLarge (own t) j) ?_ j hj
    intro k hk
    refine ⟨(hWindowLocal t k hk).1, ?_⟩
    have hLk : L (own t) k ≤ openCornerReach (f (own t).val) (L (own t)) k := by
      fin_cases k <;> simp [openCornerReach]
    have hf : (collarReserve : ℤ) ≤ openCornerReach (f (own t).val) (L (own t)) k :=
      Int.ofNat_le.mpr (((Nat.le_add_left _ _).trans (hL (own t) k).2.2.1).trans hLk)
    have hn := Int.natCast_nonneg nodeAperture
    change inset + (mesh : ℤ) ≤ (openCornerReach (f (own t).val) (L (own t)) k : ℤ) + nodeAperture
    omega
  have hRawPair : Pairwise (fun v w : V => (Fbox v.val).SeparatedBy (Fbox w.val) (physicalClearance : ℤ)) := by
    intro v w hne
    exact physicalMovieBandInventory_projected_separation I original movie sub physicalClearance hBand hSeparated
      ((mem_physicalMovieBandInventory I original movie sub v.val).mpr (hMem v).1)
      ((mem_physicalMovieBandInventory I original movie sub w.val).mpr (hMem w).1)
      (fun h => hne (Subtype.ext h))
  have hPairBig := nativeEnclosures_separated_of_raw_clearance (fun v : V => Fbox v.val) R G growth physicalClearance
    (2 * ((scale * M + packetGap : ℕ) : ℤ)) hRawPair (fun v => (N v).nested) hGrow hPhysPair
  have hGuardPair := nativeEnclosures_separated_of_raw_clearance (fun v : V => Fbox v.val) G G growth physicalClearance
    (max 1 (stationaryGuard : ℤ)) hRawPair (fun v j => ⟨le_rfl, ((hFG v).2 j).2.1, le_rfl⟩) hGrow hPhysGuard
  have hRS (v : V) (p : σ) : (R v).SeparatedBy (foreign p) 1 := by
    exact (hGS v p).mono_endpoints (fun j => ⟨((N v).nested j).1, ((N v).nested j).2.2⟩)
  have hCutStage (z : T) : start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top := by
    obtain ⟨hl, hu⟩ := hCutPad z
    have hm : (lower : ℤ) ≤ ((max lower minimum : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_left lower minimum)
    exact ⟨by omega, hu⟩
  have hLateRoom : OrdinaryFarRoom B M reserve stationaryGuard mesh S Lall := by
    have hReserveMesh : reserve ≤ mesh := by omega
    have hFar : ((max reserve stationaryGuard : ℕ) : ℤ) ≤ (mesh : ℤ) :=
      Int.ofNat_le.mpr (max_le hReserveMesh hFarMesh)
    have hRadius : ((maxWidth + carrierMargin + (M : ℕ) : ℕ) : ℤ) ≤ (radius : ℤ) := by
      change ((maxWidth + carrierMargin + (M : ℕ) : ℕ) : ℤ) ≤
        ((2 * maxWidth + carrierMargin + (M : ℕ) + travel + nodeAperture + mesh + outerDepth +
          (nodeAperture + mesh) : ℕ) : ℤ)
      omega
    have hSpan (j : Fin 3) : 2 * ((radius : ℤ) + 2 * (mesh : ℤ)) + 1 ≤ B.upper j - B.lower j :=
      hAmbientGrowth _ (Fin.succAbove_ne _ _)
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hs := hSpan j
      omega
    · intro j
      have hs := hSpan j
      omega
    · intro p hp j
      let v : V := ⟨p, hp⟩
      have hLbound : (Lall p j : ℤ) < ((maxWidth + carrierMargin + (M : ℕ) : ℕ) : ℤ) := by
        have hl := (hL v j).2.2.2
        have hf := (hRawWidth v j).2
        change Lall p j < f p j + carrierMargin + (M : ℕ) at hl
        change f p j ≤ maxWidth at hf
        omega
      have hs := hSpan j
      omega
  obtain ⟨q, array, W, order, hPairLayout, hQSame, hLabels, hArrayFit,
    X, H, ports, inventory, streams, hCount, hACount, hWidth, hApart, hTo, hFrom,
    hOrigins, hProtect, hSource, hForeign, hForeignGap, hOwnGap, hCrossArray, hClearPhysical, hStage⟩ :=
    finish long minimumLead rawWidth stationaryWidth roomMargin compartment hMesh hHalo hStationWidth
      (fun t j hj => (hsWin t j hj).2.2) le_rfl hLeadMin hMinInset (fun t => hAwayLarge (own t) 2) hOld hComb hComp hCompWidth
      hCutStage hMeshFat hAmbient hSCut hStatIn hSP hSNonspan hGuardPair hSS hRS hPairBig hDepth hCoreWide
      (wideNativeGridScale_period enlargement hMT) hWidthR hFatR hCollarR hWindow hRegularMesh hArrayGap hPackWidth hShoulderMesh hLateRoom
      hActual hInterior
  let arrivalSide (t : slots) := side (own t) 2
  let localLayout := twoSidedCohortLayout S level len start top W order arrivalSide mesh hMesh
  let room (z : T) := (localLayout z).roomCore (localCohortOutputRoom order z)
  let arrays (z : T) := (X z).holdingBoundary
  have hRooms (z : T) : room z = placedGridCore mesh (array z) :=
    (twoSidedCohortLayout_outputRoom W order arrivalSide q array hLabels mesh hMesh z).2
  have hSMax : S.card ≤ maxPorts := (regularPhysicalMovieBandInventory_card_le I original movie kind sub).trans hMax
  have hCutsCount : nCuts ≤ 2 * maxPorts := (cohort_room_link_budgets S level len start top maxPorts hSMax).2.2.2
  obtain ⟨hKeys, hAtoms, hSupp⟩ := PhysicalCohortArrayPattern.emittedInventory_holding_readback _ room _ X inventory hTo hFrom
  have hArrayGapRead (t : Fin streams.count) : ∃ owner : Option T, ∀ z, ∀ p ∈ (arrays z).carriers,
      (streams.footprint t).SeparatedBy (arrayFootprint movie ((arrays z).atom p) scale)
        (ordinaryArrayPortGap owner z stationaryGuard mesh arrayGap) := by
    obtain ⟨owner, hOwner⟩ := hCrossArray t
    refine ⟨owner, fun z p hp => ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    rw [(X z).holdingBoundary_atom j]
    exact hOwner z j
  refine ⟨room, arrays, ports, inventory, streams, hTop, hCutsCount, hCount, hACount, hKeys, ?_, ?_, ?_, ?_, ?_,
    hWidth, hApart, hProtect, fun z => (X z).holdingBoundary_chart_data, hForeign, hForeignGap, hOwnGap, hArrayGapRead, ?_, ?_⟩
  · simpa only [arrays, PhysicalCohortArrayPattern.holdingBoundary_footprintSupport] using hSupp
  · intro z p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hAtoms z j).trans ((X z).holdingBoundary_atom j).symm, rfl⟩
  · intro z
    refine ⟨?_, by simpa only [arrays, PhysicalCohortArrayPattern.holdingBoundary_footprintSupport] using (X z).region_subset_room⟩
    rw [hRooms z]
    intro j
    have h : (compartment z).lower j + (roomMargin : ℤ) ≤ (placedGridRoom mesh (array z)).lower j ∧
        (placedGridRoom mesh (array z)).upper j + (roomMargin : ℤ) ≤ (compartment z).upper j := hArrayFit z j
    have hm := Int.natCast_nonneg mesh
    have hr := Int.natCast_nonneg roomMargin
    simp only [placedGridRoom, placedGridCore] at h ⊢
    omega
  · intro z j
    rw [hRooms z]
    exact ⟨by simp only [placedGridCore]; ring, placedGridCore_meshEndpoints mesh (array z) j⟩
  · simpa only [hRooms] using twoSidedCohortArrayRooms_separated W order q array hLabels mesh hMesh hPairLayout
  · cases hReverse : reverse
    · simpa only [hReverse, Bool.false_eq_true, if_false] using hClearPhysical
    · have h := hClearPhysical
      simp only [hReverse, if_true] at h ⊢
      change Disjoint ports (reflectRegion movie center physical) at h
      simpa only [reflectRegion_involutive] using reflectRegion_disjoint movie center h
  · cases hReverse : reverse
    · simpa only [hReverse, Bool.false_eq_true, if_false] using hStage
    · have hh := hStage
      simp only [hReverse, if_true] at hh ⊢
      refine ⟨hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1, ?_, ?_, ?_, ?_, hh.2.2.2.2.2.2.2⟩
      · intro t p
        change Disjoint (projectedLatticeBox ((streams.box t).reflect movie center) movie).finsetCells
          (stationaryBoxes p).finsetCells
        rw [projectedLatticeBox_reflect_movie]
        exact hForeign t p
      · intro t p
        change (projectedLatticeBox ((streams.box t).reflect movie center) movie).SeparatedBy
          (stationaryBoxes p) (stationaryGuard : ℤ)
        rw [projectedLatticeBox_reflect_movie]
        exact hForeignGap t p
      · intro t p hp
        change (projectedLatticeBox ((streams.box t).reflect movie center) movie).SeparatedBy
          (Fbox p) (stationaryGuard : ℤ)
        rw [projectedLatticeBox_reflect_movie]
        exact hOwnGap t p hp
      · intro t
        change ∃ owner : Option T, ∀ z, ∀ p ∈ (arrays z).carriers,
          (projectedLatticeBox ((streams.box t).reflect movie center) movie).SeparatedBy
            (arrayFootprint movie ((arrays z).atom p) scale) (ordinaryArrayPortGap owner z stationaryGuard mesh arrayGap)
        simp only [projectedLatticeBox_reflect_movie]
        exact hArrayGapRead t



end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedScheduledOrdinaryWallEvent_sourceCountsFirst_four_p2mProof_c83819ed487b := @ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedScheduledOrdinaryWallEvent_sourceCountsFirst_four_p2mProof_c83819ed487b
