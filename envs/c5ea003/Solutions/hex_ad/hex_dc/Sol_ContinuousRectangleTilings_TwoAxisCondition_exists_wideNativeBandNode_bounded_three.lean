-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_wideNativeBandNode_bounded_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:50:46.515234+00:00
-- url     : https://prove2.me/submissions/06eeaab3-5662-42da-9964-a44e252c0034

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_40.hex_b0.Def_RectangleTilingsCohortPhysicalPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_62.hex_c0.Def_RectangleTilingsNetworkOpenCornerExterior
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Theorems.hex_33.hex_6a.Thm_ContinuousRectangleTilings_FixedApertureBentExit_track_subset_guard
import Theorems.hex_28.hex_6c.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveRestoredNativeLanding_three
import Theorems.hex_2d.hex_81.Thm_ContinuousRectangleTilings_OpenCornerExteriorMode_nativeObstacle_eq_terminals_union_arms
import Theorems.hex_64.hex_50.Thm_ContinuousRectangleTilings_nativeLanding_restored_eq_sdiff
import Theorems.hex_a8.hex_bf.Thm_ContinuousRectangleTilings_StackedPhysicalExit_exists_bentTrack_detourEnvelope
import Theorems.hex_1f.hex_8c.Thm_ContinuousRectangleTilings_nativePathCore_pairwiseDisjoint
import Theorems.hex_f7.hex_4f.Thm_ContinuousRectangleTilings_exists_boundedAlignedNativeLandingEnclosure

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













theorem openCornerArenas_hull_cover (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) :
    let A := openCornerArenas anchor reverse f L
    let H := openCornerHull anchor reverse (openCornerReach f L)
    A.carrier.finsetCells ⊆ H.finsetCells ∧ A.fArena.finsetCells ⊆ H.finsetCells ∧ A.gArena ⊆ H.finsetCells := by
  have hy : (f 1 : ℤ) ≤ L 1 := Int.ofNat_le.mpr (hL 1)
  have hz : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
  have hx : (f 0 : ℤ) ≤ L 0 := Int.ofNat_le.mpr (hL 0)
  have hy0 : (0 : ℤ) ≤ f 1 := Int.natCast_nonneg _
  have he : openCornerHull anchor reverse (openCornerReach f L) =
      openCornerRect anchor reverse 0 (L 0) 0 ((L 1 : ℤ) + f 1) 0 (L 2) := by
    unfold openCornerHull openCornerRect
    congr 1
    · funext j
      fin_cases j <;> rfl
    · funext j
      fin_cases j <;> simp [openCornerReach]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [he]
    simp [openCornerArenas, mem_openCornerRect] at hu ⊢
    omega
  · intro u hu
    rw [he]
    simp [openCornerArenas, mem_openCornerRect] at hu ⊢
    omega
  · intro u hu
    rw [he]
    simp [OpenCornerArenas.gArena, openCornerArenas, mem_openCornerRect] at hu ⊢
    omega









































end ContinuousRectangleTilings

end

/-! Private terminal columns for bounded vertically stacked F/G neighborhoods. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton
open ProjectedArray





theorem mem_blockedCohortMeshLabels_of_interval {ι : Type*} {S : Finset ι}
    {B : ι → HalfOpenLatticeBox 3} {T : ℕ} {axis : Fin 3} {t : ι} (ht : t ∈ S)
    {x : ℤ} (hx : (B t).lower axis ≤ x ∧ x < (B t).upper axis) :
    x / gridPitch T ∈ blockedCohortMeshLabels S B T axis :=
  Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨x, Finset.mem_Ico.mpr hx, rfl⟩⟩

theorem gridRoom_interval_ediv (T : ℕ) (hT : 0 < T) (p : Site 3) (j : Fin 3) (x : ℤ)
    (hx : (placedGridRoom T p).lower j ≤ x ∧ x < (placedGridRoom T p).upper j) :
    x / gridPitch T = p j := by
  have hT' : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
  have hp : 0 < gridPitch T := by dsimp only [gridPitch]; omega
  have hlo : p j ≤ x / gridPitch T := (Int.le_ediv_iff_mul_le hp).mpr hx.1
  have hhi : x / gridPitch T < p j + 1 := (Int.ediv_lt_iff_lt_mul hp).mpr (by
    rw [add_mul, one_mul]
    have hh := hx.2
    change x < p j * gridPitch T + 3 * (T : ℤ) at hh
    dsimp only [gridPitch] at *
    omega)
  omega



namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)



end PrivateCohortComb









namespace StackedPhysicalExit

variable {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {reverse : Fin 3 → Bool} {axis : Fin 3}



















end StackedPhysicalExit











end ContinuousRectangleTilings

end

/-! Exceptional local exterior charts with zero, one or two actual native exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings



namespace OpenCornerExteriorMode





private theorem empty_hull_cells (a : Site 3) (s : Fin 3 → Bool) :
    (openCornerHull a s 0).finsetCells = ∅ := by
  ext u
  simp only [openCornerHull, mem_openCornerBox, Finset.notMem_empty, iff_false]
  intro h
  have h0 := h 0
  simp at h0
  omega

theorem nativeObstacle_parked (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    parked.nativeObstacle a s f L = (openCornerArenas a s f L).footprint.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

theorem nativeObstacle_ending (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    ending.nativeObstacle a s f L = (openCornerArenas a s f L).fArena.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

private theorem nativeObstacle_starting_eq_carrier_arm (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    startingParked.nativeObstacle a s f L = (openCornerArenas a s f L).carrier.finsetCells ∪
      (openCornerArenas a s f L).gArm.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

theorem nativeObstacle_startingParked (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) :
    startingParked.nativeObstacle a s f L = (openCornerArenas a s f L).footprint.finsetCells ∪
      (openCornerArenas a s f L).gArena := by
  let A := openCornerArenas a s f L
  have h := openCornerArenas_partitions a s f L hL
  have he : startingParked.nativeObstacle a s f L = A.carrier.finsetCells ∪ A.gArm.finsetCells :=
    nativeObstacle_starting_eq_carrier_arm a s f L
  rw [he, ← h.gArena_split, h.gTerminal_eq]
  ext u
  have hF : u ∈ A.footprint.finsetCells → u ∈ A.carrier.finsetCells := fun hu => h.footprint_inCarrier hu
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem nativeObstacle_both (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    (startAndEnd.nativeObstacle a s f L : Set (Site 3)) = openCornerNode a s f L := by
  ext u
  simp [nativeObstacle, obstacleBoxes, openCornerNode, OpenCornerArenas.gArena, Fin.exists_fin_succ]









theorem nativeObstacle_subset_full (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) :
    (mode.nativeObstacle a s f L : Set (Site 3)) ⊆ openCornerNode a s f L := by
  let A := openCornerArenas a s f L
  have hSplit := (openCornerArenas_partitions a s f L hL).fArena_split
  have hFoot : A.footprint.finsetCells ⊆ A.fArena.finsetCells := by
    rw [← hSplit]
    exact Finset.subset_union_left
  have hF : (A.fArena.finsetCells : Set (Site 3)) ⊆ openCornerNode a s f L :=
    fun _ hu => Finset.mem_union_left _ hu
  cases mode
  · rw [nativeObstacle_parked]
    exact fun _ hu => hF (hFoot hu)
  · rw [nativeObstacle_ending]
    exact hF
  · rw [nativeObstacle_startingParked _ _ _ _ hL]
    intro u hu
    exact (Finset.mem_union.mp hu).elim (fun h => hF (hFoot h)) (Finset.mem_union_right _)
  · rw [nativeObstacle_both]







end OpenCornerExteriorMode

















































end ContinuousRectangleTilings

end

/-! Jointly select private far columns after fixed-width native F/G exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton





theorem openCornerTurnAxis_ne_vertical (i : Fin 3) : openCornerTurnAxis i ≠ 2 := by
  fin_cases i <;> decide

theorem horizontal_eq_normal_or_turn {i : Fin 3} (hi : i ≠ 2) {j : Fin 3} (hj : j ≠ 2) :
    j = i ∨ j = openCornerTurnAxis i := by
  fin_cases i <;> fin_cases j <;> simp_all [openCornerTurnAxis]

theorem StackedPhysicalExit.native_tangent_interval {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) (j : Fin 3) (hj : j ≠ axis)
    (hWidth : F.upper j - F.lower j = (f j : ℤ)) {u : Site 3} (hu : u ∈ E.outerLink.finsetCells) :
    F.lower j ≤ u j ∧ u j < F.upper j := by
  have hv := (mem_openCornerBox _ _ _ _ _).mp hu j
  have hq : (0 : ℤ) ≤ E.offset j := Int.natCast_nonneg _
  have hT : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
  have hf : (E.offset j : ℤ) + 3 * (T : ℤ) ≤ (f j : ℤ) := by
    exact_mod_cast E.transverse j hj
  cases hs : s j <;>
    simp [openCornerCoordinate, openCornerAnchor, hs, hj, hT] at hv <;> omega





namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T fat minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T fat minSpan turnMargin extra F f L s axis cut)



/-- If a foreign column has both labels safe and its normal label
differs from this track's final one, it cannot meet the physical track. -/
theorem foreignColumn_avoids_track (hT : 0 < T) (hAxis : axis ≠ 2)
    (label : Site 3)
    (hNative : ∀ u ∈ X.native.outerLink.finsetCells,
      u (openCornerTurnAxis axis) / gridPitch T ∈ banned (openCornerTurnAxis axis))
    (hSafe : label (openCornerTurnAxis axis) ∉ banned (openCornerTurnAxis axis))
    (hNormal : label axis ≠ X.far axis) :
    ∀ u ∈ X.native.bentTrackCells X.far (openCornerTurnAxis axis),
      ¬ (∀ j ≠ (2 : Fin 3), u j / gridPitch T = label j) := by
  intro u hu hColumn
  let j := openCornerTurnAxis axis
  have hJ : j ≠ axis := openCornerTurnAxis_ne _
  have hV : j ≠ 2 := openCornerTurnAxis_ne_vertical _
  simp only [StackedPhysicalExit.bentTrackCells, Finset.mem_union] at hu
  rcases hu with ((hLink | hRoom) | hBend) | hFar
  · exact hSafe (hColumn j hV ▸ hNative u hLink)
  · have h := gridRoom_interval_ediv T hT X.native.site axis (u axis)
      (((placedGridRoom T X.native.site).mem_finsetCells_iff u).mp hRoom axis)
    exact hNormal ((hColumn axis hAxis).symm.trans (h.trans (X.same axis hJ.symm).symm))
  · have hBox := ((placedGridBend T X.native.site X.far j (s j) false).mem_finsetCells_iff u).mp hBend axis
    have ha : (placedGridRoom T X.native.site).lower axis ≤ u axis ∧
        u axis < (placedGridRoom T X.native.site).upper axis := by
      simpa [placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hJ.symm] using hBox
    have h := gridRoom_interval_ediv T hT X.native.site axis (u axis) ha
    exact hNormal ((hColumn axis hAxis).symm.trans (h.trans (X.same axis hJ.symm).symm))
  · have h := gridRoom_interval_ediv T hT X.far axis (u axis)
      (((placedGridRoom T X.far).mem_finsetCells_iff u).mp hFar axis)
    exact hNormal ((hColumn axis hAxis).symm.trans h)

end FixedApertureBentExit



end ContinuousRectangleTilings

end

/-! Exact rectangular envelopes for the literal staggered exit tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton



/-- The literal entrance plane separates a track envelope from the
entire original mixed node, including the parked part. -/
theorem bentTrackEnvelope_disjoint_native
    (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (axis : Fin 3) (B : HalfOpenLatticeBox 3)
    (hFace : (if s axis then B.upper axis else B.lower axis) =
      physicalChartCut a s axis (openCornerReach f L axis)) :
    Disjoint B.cells (mode.nativeObstacle a s f L : Set (Site 3)) := by
  apply Set.disjoint_left.mpr
  intro x hx hn
  obtain ⟨_, hF, hG⟩ := openCornerArenas_hull_cover a s f L hL
  have h := mode.nativeObstacle_subset_full a s f L hL hn
  have hm : x ∈ (openCornerHull a s (openCornerReach f L)).finsetCells :=
    (Finset.mem_union.mp h).elim (fun hy => hF hy) (fun hy => hG hy)
  have hi := (mem_openCornerBox a s 0 (fun j => (openCornerReach f L j : ℤ)) x).mp hm axis
  have hxA := hx axis
  cases hs : s axis <;> simp [openCornerCoordinate, physicalChartCut, hs] at hi hFace <;> omega





end ContinuousRectangleTilings

end

/-! The exact finite grid of an exceptional native node and its staggered tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton











theorem nativeBentChart_remove_exact {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t)) (far : I → Site 3)
    (A : HalfOpenLatticeBox 3) :
    (cohortCommonExterior A Finset.univ (nativeBentChartBoxes mode F f L s axis E far) : Set (Site 3)) =
      A.cells \ ((mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t))}) := by
  classical
  ext x
  simp only [cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
    true_and, HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | inl v =>
      exact Or.inl (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
        ((mode.obstacleBoxes (openCornerAnchor F s) s f L v).mem_finsetCells_iff x).mpr hp⟩)
    | inr p =>
      refine Or.inr ⟨p.1, ?_⟩
      rw [← (E p.1).trackBox_cover]
      exact Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _,
        ((E p.1).trackBox (far p.1) (openCornerTurnAxis (axis p.1)) p.2 |>.mem_finsetCells_iff x).mpr hp⟩
  · rintro (hn | ⟨t, ht⟩)
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hn
      exact ⟨Sum.inl v, ((mode.obstacleBoxes (openCornerAnchor F s) s f L v).mem_finsetCells_iff x).mp hv⟩
    · rw [← (E t).trackBox_cover] at ht
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ht
      exact ⟨Sum.inr (t, v), ((E t).trackBox (far t) (openCornerTurnAxis (axis t)) v |>.mem_finsetCells_iff x).mp hv⟩





end ContinuousRectangleTilings

end

/-! Literal upright core deliveries attached to the selected far rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton





















theorem StackedPhysicalExit.track_in_farRoom_height {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (p : Site 3) (j : Fin 3) (hAxis : (2 : Fin 3) ≠ axis) (hJ : (2 : Fin 3) ≠ j)
    (hp : p 2 = E.site 2) {x : Site 3} (hx : x ∈ E.bentTrackCells p j) :
    (placedGridRoom T p).lower 2 ≤ x 2 ∧ x 2 < (placedGridRoom T p).upper 2 := by
  have hEnds := E.profile.transverse 2 hAxis
  change (placedGridRoom T E.site).lower 2 = E.outerLink.lower 2 ∧
    (placedGridRoom T E.site).upper 2 = E.outerLink.upper 2 ∧ _ at hEnds
  have hR : (placedGridRoom T p).lower 2 = (placedGridRoom T E.site).lower 2 ∧
      (placedGridRoom T p).upper 2 = (placedGridRoom T E.site).upper 2 := by simp [placedGridRoom, hp]
  simp only [StackedPhysicalExit.bentTrackCells, Finset.mem_union] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · simpa only [hR.1, hR.2, hEnds.1, hEnds.2.1] using (E.outerLink.mem_finsetCells_iff x).mp hx 2
  · simpa only [hR.1, hR.2] using ((placedGridRoom T E.site).mem_finsetCells_iff x).mp hx 2
  · have hh := ((placedGridBend T E.site p j (s j) false).mem_finsetCells_iff x).mp hx 2
    simpa [placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hJ, hR.1, hR.2] using hh
  · exact ((placedGridRoom T p).mem_finsetCells_iff x).mp hx 2

theorem FixedApertureBentExit.deliveryCollar_disjoint_nativeObstacle
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (A : HalfOpenLatticeBox 3) (mode : OpenCornerExteriorMode) (reflected : Bool)
    (hL : ∀ j, f j ≤ L j) (hTurn : (openCornerReach f L (openCornerTurnAxis axis) : ℤ) ≤ cut) :
    Disjoint (nativeDeliveryCollar A T X.far reflected).cells
      (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) := by
  apply Set.disjoint_left.mpr
  intro x hx hn
  let j := openCornerTurnAxis axis
  let a := openCornerAnchor F s
  have hj : j ≠ 2 := openCornerTurnAxis_ne_vertical _
  have hBox : (placedGridRoom T X.far).lower j ≤ x j ∧ x j < (placedGridRoom T X.far).upper j := by
    simpa [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hx j
  obtain ⟨_, hF, hG⟩ := openCornerArenas_hull_cover a s f L hL
  have hN := mode.nativeObstacle_subset_full a s f L hL hn
  change x ∈ (openCornerArenas a s f L).fArena.finsetCells ∪ (openCornerArenas a s f L).gArena at hN
  have hInside : x ∈ (openCornerHull a s (openCornerReach f L)).finsetCells :=
    (Finset.mem_union.mp hN).elim (fun hp => hF hp) (fun hp => hG hp)
  rw [openCornerHull, mem_openCornerBox] at hInside
  have hNear := (hInside j).2
  have hFar := X.turn_plane
  change (if s j then (placedGridRoom T X.far).upper j = a j - cut - X.turn
    else (placedGridRoom T X.far).lower j = a j + cut + X.turn) at hFar
  have hc : (openCornerReach f L j : ℤ) ≤ cut := hTurn
  have hTurnNonneg : (0 : ℤ) ≤ X.turn := Int.natCast_nonneg _
  cases hs : s j
  · have hNear' : x j - a j < (openCornerReach f L j : ℤ) := by
      simpa only [openCornerCoordinate, hs, Bool.false_eq_true, if_false] using hNear
    simp only [hs, Bool.false_eq_true, if_false] at hFar
    omega
  · have hNear' : a j - 1 - x j < (openCornerReach f L j : ℤ) := by
      simpa only [openCornerCoordinate, hs, if_true] using hNear
    simp only [hs, if_true] at hFar
    omega



end ContinuousRectangleTilings

end

/-! The actual periodic core inside each native F or G arm. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings



theorem nativeExitArm_zero (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    nativeExitArm a s f L 0 = (openCornerArenas a s f L).fArm := by
  apply HalfOpenLatticeBox.ext
  all_goals
    funext j
    fin_cases j <;> simp [nativeExitArm, openCornerArenas, openCornerRect, openCornerReach, openCornerBox]

theorem nativeExitArm_one (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    nativeExitArm a s f L 1 = (openCornerArenas a s f L).gArm := by
  apply HalfOpenLatticeBox.ext
  all_goals
    funext j
    fin_cases j <;> simp [nativeExitArm, openCornerArenas, openCornerRect, openCornerReach, openCornerBox]











end ContinuousRectangleTilings

end

/-! Widen a fixed-aperture native exit onto an exact late regular mesh. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton







theorem wideNativeGridScale_ge (T enlargement : ℕ) : T ≤ wideNativeGridScale T enlargement := by
  simpa [wideNativeGridScale] using Nat.mul_le_mul_right T (Nat.le_add_left 1 (8 * enlargement))



theorem wideNativeGridWing_period {M T : ℕ} (enlargement : ℕ) (hM : M ∣ T) :
    M ∣ wideNativeGridWing T enlargement :=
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

/-! The actual periodic throat through a late coarse room's near wall. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton











/-- Two different late coarse labels give a literal gap of three
late widths between the widened cores, independent of the fine pitch. -/
theorem nativeLandingRoom_wideGrid_separated
    (R S : HalfOpenLatticeBox 3) (T enlargement : ℕ) (fine fine' coarse coarse' : Site 3)
    (reflected reflected' : Bool) (cut cut' : ℤ)
    (j : Fin 3) (hj : j ≠ 2) (hd : coarse j ≠ coarse' j)
    (h : fine j = wideNativeFineLabel enlargement (coarse j))
    (h' : fine' j = wideNativeFineLabel enlargement (coarse' j)) :
    (nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected cut).SeparatedBy
      (nativeLandingRoom S T (wideNativeGridWing T enlargement) fine' reflected' cut')
      (3 * (wideNativeGridScale T enlargement : ℤ)) := by
  let scale := wideNativeGridScale T enlargement
  obtain ⟨hl, hu⟩ := nativeLandingRoom_wideGrid_tangent R T enlargement fine coarse reflected cut j hj h
  obtain ⟨hl', hu'⟩ := nativeLandingRoom_wideGrid_tangent S T enlargement fine' coarse' reflected' cut' j hj h'
  refine ⟨j, ?_⟩
  rw [hl, hu, hl', hu']
  have hPitch : 0 ≤ gridPitch scale := by unfold gridPitch; positivity
  rcases lt_or_gt_of_ne hd with hlt | hlt
  · left
    have hs : coarse j + 1 ≤ coarse' j := by omega
    have hp := mul_le_mul_of_nonneg_right hs hPitch
    rw [add_mul, one_mul] at hp
    change (placedGridCore scale coarse).upper j + 3 * (scale : ℤ) ≤ (placedGridCore scale coarse').lower j
    simp only [placedGridCore, gridPitch] at hp ⊢
    omega
  · right
    have hs : coarse' j + 1 ≤ coarse j := by omega
    have hp := mul_le_mul_of_nonneg_right hs hPitch
    rw [add_mul, one_mul] at hp
    change (placedGridCore scale coarse').upper j + 3 * (scale : ℤ) ≤ (placedGridCore scale coarse).lower j
    simp only [placedGridCore, gridPitch] at hp ⊢
    omega



end ContinuousRectangleTilings

end

/-! Exact exterior chart of widened native handoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



theorem nativeLandingChart_remove_exact {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (cut : ℤ) :
    let before := nativeBeforeLanding A (s 2) cut
    let old := (cohortCommonExterior A Finset.univ (nativeBentChartBoxes mode F f L s axis E far) : Set (Site 3))
    (cohortCommonExterior A Finset.univ (nativeLandingChartBoxes mode F A f L s axis E far wing cut) : Set (Site 3)) =
      old \ {x | ∃ t, x ∈ (nativeLandingRoom A T wing (far t) (s 2) cut).cells ∨
        x ∈ (nativeDeliveryColumn before T (far t) (s 2)).cells} := by
  classical
  intro before old
  ext x
  simp only [old, cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
    true_and, HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨⟨hx, fun ⟨t, ht⟩ => h ⟨Sum.inl t, ht⟩⟩, ?_⟩
    rintro ⟨t, ht | ht⟩
    · exact h ⟨Sum.inr (t, true), ht⟩
    · exact h ⟨Sum.inr (t, false), ht⟩
  · rintro ⟨⟨hx, h₁⟩, h₂⟩
    refine ⟨hx, ?_⟩
    rintro ⟨t, ht⟩
    cases t with
    | inl t => exact h₁ ⟨t, ht⟩
    | inr t =>
      rcases t with ⟨t, b⟩
      cases b
      · exact h₂ ⟨t, Or.inr ht⟩
      · exact h₂ ⟨t, Or.inl ht⟩









end ContinuousRectangleTilings

end

/-! An explicit widening budget for the marked native delivery room. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem straightTrackBox_pos {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (hT : 0 < T) (hSpan : 0 < X.native.span) (hTurn : 0 < turnMargin) (k : Fin 4) (j : Fin 3) :
    let B := X.native.trackBox X.far (openCornerTurnAxis axis) k
    B.lower j < B.upper j := by
  have hT' : (0 : ℤ) < (T : ℤ) := Int.natCast_pos.mpr hT
  fin_cases k
  · change X.native.outerLink.lower j < X.native.outerLink.upper j
    rw [← sub_pos]
    have hSpan' : (0 : ℤ) < (X.native.span : ℤ) := Int.natCast_pos.mpr hSpan
    by_cases hj : j = axis <;>
      simp [StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox_width, hj] <;> omega
  · change (placedGridRoom T X.native.site).lower j < (placedGridRoom T X.native.site).upper j
    simp [placedGridRoom]
    omega
  · let B := placedGridBend T X.native.site X.far (openCornerTurnAxis axis) (s (openCornerTurnAxis axis)) false
    change B.lower j < B.upper j
    by_cases hj : j = openCornerTurnAxis axis
    · rw [hj]
      have h := X.turn_width
      have h' : (0 : ℤ) < (turnMargin : ℤ) := Int.natCast_pos.mpr hTurn
      change (turnMargin : ℤ) ≤ B.upper _ - B.lower _ at h
      omega
    · simp [B, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom]
      omega
  · change (placedGridRoom T X.far).lower j < (placedGridRoom T X.far).upper j
    simp [placedGridRoom]
    omega

private theorem nativeObstacleBox_nested_hull (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (extra : ℕ) (k : Fin 3) :
    (mode.obstacleBoxes a s f L k).IsNestedIn (openCornerHull a s (openCornerPaddedReach f L extra)) := by
  intro j
  have h0 : (f 0 : ℤ) ≤ L 0 := Int.ofNat_le.mpr (hL 0)
  have h1 : (f 1 : ℤ) ≤ L 1 := Int.ofNat_le.mpr (hL 1)
  have h2 : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
  have hE : (0 : ℤ) ≤ extra := Int.natCast_nonneg _
  cases mode <;> fin_cases k <;> fin_cases j <;>
    simp [OpenCornerExteriorMode.obstacleBoxes, openCornerRect, openCornerArenas,
      openCornerHull, openCornerPaddedReach, openCornerReach, openCornerBox] <;>
    split <;> omega

/-- Each actual native obstacle or horizontal track piece lies inside
the padded native hull, including the empty placeholders. -/
theorem nativeBentChartBoxes_nested_paddedHull {I J : Type} [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (hT : 0 < T) (hTurnMargin : 0 < turnMargin)
    (hAxis : ∀ t, axis t ≠ 2) (hL : ∀ j, f j ≤ L j)
    (hSpan : ∀ t, 0 < (X t).native.span) (hCut : ∀ t, 0 ≤ cut t)
    (hTurnFit : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra)
    (b : Fin 3 ⊕ (I × Fin 4)) :
    (nativeBentChartBoxes mode F f L s axis (fun t => (X t).native) (fun t => (X t).far) b).IsNestedIn
      (openCornerHull (openCornerAnchor F s) s (openCornerPaddedReach f L extra)) := by
  let a := openCornerAnchor F s
  let H := openCornerHull a s (openCornerPaddedReach f L extra)
  have hF (j : Fin 3) : f j ≤ openCornerReach f L j := by
    have h := hL j
    fin_cases j <;> simp [openCornerReach] at h ⊢
    all_goals omega
  have hOld (b : Fin 3 ⊕ (I × Fin 4)) :
      (nativeBentChartBoxes mode F f L s axis (fun t => (X t).native) (fun t => (X t).far) b).IsNestedIn H := by
    cases b with
    | inl k => exact nativeObstacleBox_nested_hull mode a s f L hL extra k
    | inr b =>
      let Z := (X b.1).native.trackBox (X b.1).far (openCornerTurnAxis (axis b.1)) b.2
      have hp := straightTrackBox_pos (X b.1) hT (hSpan b.1) hTurnMargin b.2
      have ht := (X b.1).track_subset_guard hT (hAxis b.1) hF (hCut b.1) (hTurnFit b.1)
      have hs : Z.finsetCells ⊆ H.finsetCells := by
        intro x hx
        apply ht
        rw [← (X b.1).native.trackBox_cover (X b.1).far (openCornerTurnAxis (axis b.1))]
        exact Finset.mem_biUnion.mpr ⟨b.2, Finset.mem_univ _, hx⟩
      exact fun j => ⟨(HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hp hs j).1, (hp j).le,
        (HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hp hs j).2⟩
  exact hOld b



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

/-- A late span and turn budget gives actual outward windows for both
cuts of each broad room. Widening does not change the native aperture. -/
theorem FixedApertureBentExit.landingWindow_of_outward_budget
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (hAxis : axis ≠ 2) (A : HalfOpenLatticeBox 3) (hi : Site 3) (wing fat : ℕ) (plane : ℤ)
    (j : Fin 3) (hj : j ≠ 2) :
    let a := openCornerAnchor F s
    let z := if j = axis then (openCornerReach f L j : ℤ) + X.native.span else cut + X.turn
    let B := nativeLandingRoom A T wing X.far (s 2) plane
    let orient (x : ℤ) := if s j then a j - x else x - a j
    (openCornerReach f L j : ℤ) + (fat : ℤ) + (wing : ℤ) ≤ z + (T : ℤ) →
    z + 2 * (T : ℤ) + (wing : ℤ) + (fat : ℤ) ≤ hi j →
    nativeMeshWindow hi f L fat j (orient (B.lower j)) ∧
      nativeMeshWindow hi f L fat j (orient (B.upper j)) := by
  intro a z B orient hNear hFar
  have hp := X.farRoom_outward_near hAxis j hj
  change (if s j then (placedGridRoom T X.far).upper j = a j - z
    else (placedGridRoom T X.far).lower j = a j + z) at hp
  have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg _
  have hWing : (0 : ℤ) ≤ wing := Int.natCast_nonneg _
  refine ⟨Or.inr ?_, Or.inr ?_⟩
  all_goals
    cases hs : s j <;>
      simp [B, orient, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
        placedGridRoom, placedGridCore, hs] at hp ⊢ <;> omega

/-- The old node and horizontal tracks lie strictly before the
rounded delivery cut, leaving a literal unit collar for removing the
new broad rooms. -/
theorem nativeLanding_old_band_of_paddedReach {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (hT : 0 < T) (hTurnMargin : 0 < turnMargin)
    (hAxis : ∀ t, axis t ≠ 2) (hL : ∀ j, f j ≤ L j) (hSpan : ∀ t, 0 < (X t).native.span)
    (hCut : ∀ t, 0 ≤ cut t)
    (hTurnFit : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra)
    (z : ℤ) (hz : (openCornerPaddedReach f L extra 2 : ℤ) + 1 ≤ z) :
    let a := openCornerAnchor F s
    let p := physicalChartCut a s 2 z
    let N := (mode.nativeObstacle a s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    ∀ x ∈ N, if s 2 then p + 1 ≤ x 2 else x 2 + 1 < p := by
  intro a p N x hx
  let H := openCornerHull a s (openCornerPaddedReach f L extra)
  have hOld := nativeBentChartBoxes_nested_paddedHull banned mode F f L s axis cut X hT hTurnMargin
    hAxis hL hSpan hCut hTurnFit
  have hh : x ∈ H.finsetCells := by
    rcases hx with hn | ⟨t, ht⟩
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn
      exact (hOld (Sum.inl k)).finsetCells_subset hk
    · rw [← (X t).native.trackBox_cover] at ht
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp ht
      exact (hOld (Sum.inr (t, k))).finsetCells_subset hk
  have h := (H.mem_finsetCells_iff x).mp hh 2
  cases hs : s 2 <;> simp [H, p, openCornerHull, openCornerBox, physicalChartCut, hs] at h ⊢ <;> omega

end ContinuousRectangleTilings

end

/-! A literal native window sitting in the lower transverse corner of the far face. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings



/-- Before the far plane, the original obstacles and narrow deliveries
end at the landing cut. On the far plane, the wide landings stay away
from the chosen corner in coordinate zero. -/
theorem nativeFreeCornerWindow_geometry {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (cut width : ℤ)
    (hW : 0 < width) (hR : ∀ j ≠ (2 : Fin 3), R.lower j + width ≤ R.upper j)
    (hCutL : R.lower 2 < cut) (hCutU : cut < R.upper 2)
    (hBand : ∀ x ∈ (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t))},
      if s 2 then cut + 1 ≤ x 2 else x 2 + 1 < cut)
    (hClear : ∀ t, R.lower 0 + width ≤ (nativeLandingRoom R T wing (far t) (s 2) cut).lower 0) :
    let W := nativeFreeCornerWindow R (s 2) width
    let U := cohortCommonExterior R Finset.univ (nativeLandingChartBoxes mode F R f L s axis E far wing cut)
    W.IsNestedIn R ∧ (∀ j, W.lower j < W.upper j) ∧
      (if s 2 then W.lower 2 = R.lower 2 else W.upper 2 = R.upper 2) ∧
      (∀ j ≠ (2 : Fin 3), W.lower j = R.lower j ∧ W.upper j = R.lower j + width) ∧
      W.finsetCells ⊆ U := by
  intro W U
  have hTang (j : Fin 3) (hj : j ≠ 2) : W.lower j = R.lower j ∧ W.upper j = R.lower j + width := by
    simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  have hNest (j : Fin 3) : R.lower j ≤ W.lower j ∧ W.lower j ≤ W.upper j ∧ W.upper j ≤ R.upper j := by
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, hs] <;> omega
    · obtain ⟨hlo, hhi⟩ := hTang j hj
      rw [hlo, hhi]
      exact ⟨le_rfl, by omega, hR j hj⟩
  have hPos (j : Fin 3) : W.lower j < W.upper j := by
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, hs]
    · obtain ⟨hl, hu⟩ := hTang j hj
      rw [hl, hu]
      omega
  refine ⟨hNest, hPos, ?_, hTang, ?_⟩
  · cases hs : s 2 <;> simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, hs]
  · intro x hx
    have hxW := (W.mem_finsetCells_iff x).mp hx
    have hxR : x ∈ R.cells := fun j => ⟨(hNest j).1.trans (hxW j).1,
      (hxW j).2.trans_le (hNest j).2.2⟩
    have hxZ : if s 2 then x 2 = R.lower 2 else x 2 + 1 = R.upper 2 := by
      have h := hxW 2
      cases hs : s 2 <;> simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, hs] at h ⊢ <;> omega
    change x ∈ (U : Set (Site 3))
    rw [show (U : Set (Site 3)) = _ from nativeLandingChart_remove_exact mode F R f L s axis E far wing cut,
      nativeBentChart_remove_exact]
    refine ⟨⟨hxR, fun hxN => ?_⟩, ?_⟩
    · have h := hBand x hxN
      cases hs : s 2 <;> simp [hs] at h hxZ <;> omega
    · rintro ⟨t, h | h⟩
      · have hx0 := (hxW 0).2
        rw [(hTang 0 (by decide)).2] at hx0
        exact (not_le_of_gt (lt_of_lt_of_le hx0 (hClear t))) (h 0).1
      · have hc := h 2
        cases hs : s 2 <;> simp [nativeDeliveryColumn, nativeDeliveryEnd, nativeBeforeLanding,
          HalfOpenLatticeBox.axisSlab, hs] at hc hxZ <;> omega

end ContinuousRectangleTilings

end

/-! Literal complement left by the complete native path and terminals. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem nativeExitArm_disjoint_terminals (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j)
    (axis : Fin 3) (hAxis : axis ≠ 2) :
    Disjoint (nativeExitArm a s f L axis).finsetCells (mode.nativeTerminals a s f L) := by
  let A := openCornerArenas a s f L
  have p := openCornerArenas_partitions a s f L hL
  have hKind : axis = 0 ∨ axis = 1 := by fin_cases axis <;> simp_all
  have hFoot : A.footprint.finsetCells ⊆ A.fArena.finsetCells := p.fArena_split ▸ Finset.subset_union_left
  have hF : A.fArm.finsetCells ⊆ A.fArena.finsetCells := p.fArena_split ▸ Finset.subset_union_right
  have hG : A.gArm.finsetCells ⊆ A.gArena := p.gArena_split ▸ Finset.subset_union_right
  have hGT : A.gTerminal ⊆ A.gArena := p.gArena_split ▸ Finset.subset_union_left
  have hTerm : mode.nativeTerminals a s f L ⊆ A.footprint.finsetCells ∪ A.gTerminal := by
    cases mode <;> first | exact Finset.subset_union_left | exact Finset.Subset.refl _
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hY := Finset.mem_union.mp (hTerm hy)
  rcases hKind with h | h
  · rw [h, nativeExitArm_zero] at hx
    exact hY.elim (fun hy => Finset.disjoint_left.mp p.fSplit_disjoint hy hx)
      (fun hy => Finset.disjoint_left.mp p.arenas_disjoint (hF hx) (hGT hy))
  · rw [h, nativeExitArm_one] at hx
    exact hY.elim (fun hy => Finset.disjoint_left.mp p.arenas_disjoint (hFoot hy) (hG hx))
      (fun hy => Finset.disjoint_left.mp p.gSplit_disjoint hy hx)



end ContinuousRectangleTilings

end

/-! Exact separation of the original native terminal from its continuation. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton





/-- Every continuation uses its literal arm/core, horizontal track,
upright column and landing. None overlaps either literal terminal
present in the mode. The physical stage clearance is the same as
the clearance already used for the exterior construction. -/
theorem nativePathCore_disjoint_nativeTerminals {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (wing : ℕ) (plane : ℤ) (fat : ℕ)
    (hTpos : 0 < T) (hT : fat ≤ T) (hPad : fat ≤ pad)
    (hF : fat ≤ f 1) (hFL : f 0 + fat ≤ L 0) (hL : ∀ j, f j ≤ L j)
    (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    let a := openCornerAnchor F s
    let before := nativeBeforeLanding R (s 2) plane
    (∀ t, Disjoint (nativeDeliveryCollar before T (X t).far (s 2)).cells
      (mode.nativeObstacle a s f L : Set (Site 3))) →
    (∀ x ∈ mode.nativeObstacle a s f L, if s 2 then plane ≤ x 2 else x 2 < plane) →
    ∀ t, Disjoint (mode.nativeTerminals a s f L) ((X t).nativePathCore R wing plane) := by
  intro a before hSafe hPlane t
  let B := (X t).native
  let Q := B.bentTrackCells (X t).far (openCornerTurnAxis (axis t))
  let U := nativeDeliveryColumn before T (X t).far (s 2)
  let V := nativeLandingRoom R T wing (X t).far (s 2) plane
  have hActive : axis t ≠ 2 :=
    OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
  have hSource : mode.nativeTerminals a s f L ⊆ mode.nativeObstacle a s f L := by
    rw [mode.nativeObstacle_eq_terminals_union_arms a s f L hL axis hTag]
    exact Finset.subset_union_left
  have hArm : Disjoint B.literalArmCore.finsetCells (mode.nativeTerminals a s f L) :=
    (nativeExitArm_disjoint_terminals mode a s f L hL (axis t) hActive).mono_left
      (((X t).literalArmShell fat hActive hT hPad hF hFL).nested (Int.natCast_nonneg fat)).finsetCells_subset
  have hTrack : Disjoint (Q : Set (Site 3)) (mode.nativeObstacle a s f L : Set (Site 3)) := by
    obtain ⟨E, _, hFace, _, _, hNest, _, _, _⟩ :=
      B.exists_bentTrack_detourEnvelope (X t).far (openCornerTurnAxis (axis t))
        (openCornerTurnAxis_ne_vertical _).symm hActive.symm (openCornerTurnAxis_ne _)
        (X t).same hTpos
    exact (bentTrackEnvelope_disjoint_native mode a s f L hL (axis t) E hFace).mono_left hNest
  have hU : (U.finsetCells : Set (Site 3)) ⊆ (nativeDeliveryCollar before T (X t).far (s 2)).cells := by
    intro x hx j
    have hh := (U.mem_finsetCells_iff x).mp hx j
    by_cases hj : j = 2
    · subst j
      simpa [U, nativeDeliveryColumn, nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab] using hh
    · have ht := Int.natCast_nonneg T
      simp only [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom]
      simp only [U, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore] at hh
      omega
  apply Finset.disjoint_left.mpr
  intro x hx h
  have hn := hSource hx
  change x ∈ (B.literalArmCore.finsetCells ∪ Q) ∪ U.finsetCells ∪ V.finsetCells at h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp hArm h hx
      · exact Set.disjoint_left.mp hTrack h hn
    · exact Set.disjoint_left.mp (hSafe t) (hU h) hn
  · have hh := (V.mem_finsetCells_iff x).mp h 2
    have hp := hPlane x hn
    cases hs : s 2 <;> simp [V, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at hh hp <;> omega

end ContinuousRectangleTilings

end

/-! Exact landing and delivery facts after the native enclosure is chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The free collar of each literal upright delivery avoids its own
track by height and avoids all other tracks by the two private labels.
It also avoids the entire original F/G obstacle. -/
theorem nativeDeliveryCollars_clear_of_private_labels
    {I J : Type} [Fintype I] [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ}
    (R F : HalfOpenLatticeBox 3) (mode : OpenCornerExteriorMode) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (hT : 0 < T) (hL : ∀ j, f j ≤ L j) (hAxis : ∀ t, axis t ≠ 2)
    (hTurn : ∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t)
    (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hBanned : ∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j)
    (hSafe : ∀ t j, j ≠ (2 : Fin 3) → (X t).far j ∉ banned j)
    (hPrivate : ∀ j ≠ (2 : Fin 3), Function.Injective fun t => (X t).far j) :
    let N := (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    ∀ t, Disjoint (nativeDeliveryCollar R T (X t).far (s 2)).cells N := by
  intro N t
  apply Set.disjoint_left.mpr
  rintro x hCollar (hOld | ⟨u, hTrack⟩)
  · exact Set.disjoint_left.mp ((X t).deliveryCollar_disjoint_nativeObstacle R mode (s 2) hL (hTurn t)) hCollar hOld
  · by_cases he : t = u
    · subst u
      have hTrackZ := (X t).native.track_in_farRoom_height (X t).far (openCornerTurnAxis (axis t)) (hAxis t).symm
        (openCornerTurnAxis_ne_vertical _).symm ((X t).same 2 (openCornerTurnAxis_ne_vertical _).symm) hTrack
      have hCollarZ := hCollar 2
      cases hs : s 2 <;>
        simp [nativeDeliveryCollar, nativeDeliveryEnd, HalfOpenLatticeBox.axisSlab, hs] at hCollarZ <;> omega
    · let k := openCornerTurnAxis (axis u)
      have hNative : ∀ y ∈ (X u).native.outerLink.finsetCells,
          y k / gridPitch T ∈ banned k := by
        intro y hy
        apply hBanned
        apply mem_blockedCohortMeshLabels_of_interval (B := fun _ : Unit => F) (t := ()) (Finset.mem_univ _)
        exact (X u).native.native_tangent_interval _ (openCornerTurnAxis_ne _) (hSize _) hy
      apply (X u).foreignColumn_avoids_track hT (hAxis u) (X t).far hNative
        (hSafe t _ (openCornerTurnAxis_ne_vertical _)) (fun h => he (hPrivate _ (hAxis u) h)) x hTrack
      intro j hj
      apply gridRoom_interval_ediv T hT (X t).far j
      simpa only [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hCollar j

/-- A fine-grid delivery plane beyond the actual old hull keeps the
already constructed terminal rooms on the old side and yields the
required full literal normal spans. -/
theorem nativeBeforeLanding_deliveries_of_paddedReach
    {I J : Type} [Fintype I] [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (z : ℤ) (hT : 0 < T) (hFat : 0 < turnMargin)
    (hAxis : ∀ t, axis t ≠ 2) (hL : ∀ j, f j ≤ L j)
    (hSpan : ∀ t, 0 < (X t).native.span) (hCut : ∀ t, 0 ≤ cut t)
    (hTurnFit : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra)
    (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, j ≠ (2 : Fin 3) → (openCornerPaddedReach f L extra j : ℤ) ≤ hi j)
    (hRoom : (openCornerPaddedReach f L extra 2 : ℤ) + (T : ℤ) + 1 ≤ z) :
    let a := openCornerAnchor F s
    let R := openCornerBox a s lo hi
    let p := physicalChartCut a s 2 z
    let before := nativeBeforeLanding R (s 2) p
    (∀ t, (placedGridRoom T (X t).far).IsNestedIn before) ∧
    ∀ t, (T : ℤ) ≤ (nativeDeliveryEnd before T (X t).far (s 2)).2 -
      (nativeDeliveryEnd before T (X t).far (s 2)).1 := by
  intro a R p before
  let H := openCornerHull a s (openCornerPaddedReach f L extra)
  have hOld := nativeBentChartBoxes_nested_paddedHull banned mode F f L s axis cut X hT hFat hAxis hL hSpan hCut hTurnFit
  have each (t : I) : (placedGridRoom T (X t).far).IsNestedIn H := hOld (.inr (t, 3))
  have hHull : H.IsNestedIn before := by
    intro j
    have hl := hLo j
    have hr := Int.natCast_nonneg (openCornerPaddedReach f L extra j)
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simp [H, before, R, p, nativeBeforeLanding, openCornerHull,
        HalfOpenLatticeBox.axisSlab, openCornerBox, physicalChartCut, hs] <;> omega
    · have hh := hHi j hj
      cases hs : s j <;> simp [H, before, R, nativeBeforeLanding, openCornerHull,
        HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, openCornerBox, hs] <;> omega
  refine ⟨fun t j => ⟨(hHull j).1.trans (each t j).1, (each t j).2.1,
    (each t j).2.2.trans (hHull j).2.2⟩, ?_⟩
  intro t
  have h := each t 2
  cases hs : s 2 <;> simp [H, before, p, nativeBeforeLanding, openCornerHull, openCornerBox,
    nativeDeliveryEnd, HalfOpenLatticeBox.axisSlab, physicalChartCut, hs] at h ⊢ <;> omega

end ContinuousRectangleTilings

end

/-! Both literal tangent margins of the widened native landing. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The padded path and the late enclosure margin give actual room at
both tangent endpoints, including when the physical native direction
is reflected. This room provides the free lower/lower outlet window
and keeps the full outer lead tangent rectangle inside the enclosure. -/
theorem FixedApertureBentExit.wideLanding_tangentMargins
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (lo hi : Site 3) (wing fat margin : ℕ) (plane : ℤ) (hAxis : axis ≠ 2)
    (hLo : ∀ j, lo j ≤ 0) (j : Fin 3) (hj : j ≠ 2)
    (hNear : (margin : ℤ) ≤ (openCornerReach f L j : ℤ) + fat)
    (hFar : (openCornerReach f L j : ℤ) + extra + margin ≤ hi j) :
    let r := (openCornerReach f L j : ℤ)
    let z := if j = axis then r + (X.native.span : ℤ) else cut + (X.turn : ℤ)
    let R := openCornerBox (openCornerAnchor F s) s lo hi
    let land := nativeLandingRoom R T wing X.far (s 2) plane
    r + (fat : ℤ) + wing ≤ z + (T : ℤ) → z + 2 * (T : ℤ) + wing + fat ≤ r + extra →
    R.lower j + (margin : ℤ) ≤ land.lower j ∧ land.upper j + (margin : ℤ) ≤ R.upper j := by
  intro r z R land hStart hEnd
  have hRoom := X.farRoom_outward_near hAxis j hj
  have hl := hLo j
  have hf := Int.natCast_nonneg fat
  cases hs : s j <;>
    simp [R, land, openCornerBox, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, placedGridCore,
      placedGridRoom, Function.update_of_ne hj, hs] at hRoom ⊢ <;> omega

/-- The actual coarse outer lead needs one additional coarse width
on either side of the known centered core window. -/
theorem nativeWideGridOuterRoom_tangentFit (R : HalfOpenLatticeBox 3) (T enlargement : ℕ)
    (fine coarse : Site 3) (side : Bool) (plane : ℤ)
    (hLabel : ∀ j ≠ (2 : Fin 3), fine j = wideNativeFineLabel enlargement (coarse j))
    (hMargin : ∀ j ≠ (2 : Fin 3), let scale := wideNativeGridScale T enlargement
      let land := nativeLandingRoom R T (wideNativeGridWing T enlargement) fine side plane
      R.lower j + (scale : ℤ) ≤ land.lower j ∧ land.upper j + (scale : ℤ) ≤ R.upper j) :
    ∀ j ≠ (2 : Fin 3), let scale := wideNativeGridScale T enlargement
      R.lower j ≤ (placedGridRoom scale coarse).lower j ∧ (placedGridRoom scale coarse).upper j ≤ R.upper j := by
  intro j hj scale
  have ⟨hL, hU⟩ := nativeLandingRoom_wideGrid_tangent R T enlargement fine coarse side plane j hj (hLabel j hj)
  have hm := hMargin j hj
  dsimp only at hm
  rw [hL, hU] at hm
  dsimp only [scale]
  simp only [placedGridRoom, placedGridCore] at hm ⊢
  exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings

end

/-! The last native cut interval retains the full requested depth. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Every non-boundary height lies behind the wide landing plane.
This is the literal `room` condition used by the positive receiver
construction. No upper auxiliary or global count is used here. -/
theorem nativeLandingLevels_farDepth {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (p : ℤ) (depth : ℕ)
    (hCutL : R.lower 2 ≤ p) (hCutU : p ≤ R.upper 2)
    (hDepth : (depth : ℤ) ≤ if s 2 then p - R.lower 2 else R.upper 2 - p) :
    let before := nativeBeforeLanding R (s 2) p
    let old := nativeBentChartBoxes mode F f L s axis E far
    let all := nativeLandingChartBoxes mode F R f L s axis E far wing p
    (∀ t, (old t).IsNestedIn before) →
    (∀ t, (placedGridRoom T (far t)).IsNestedIn before) →
    ∀ x ∈ bentTrackChartLevels R all 2,
      if s 2 then R.lower 2 < x → (depth : ℤ) ≤ x - R.lower 2
      else x < R.upper 2 → (depth : ℤ) ≤ R.upper 2 - x := by
  intro before old all hOld hRoom x hx
  have hLocal : (if s 2 then p ≤ x else x ≤ p) ∨ x = (if s 2 then R.lower 2 else R.upper 2) := by
    simp only [bentTrackChartLevels, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | ⟨t, ht⟩
    · cases s 2 <;> simp [hCutL]
    · cases s 2 <;> simp [hCutU]
    · rcases t with t | ⟨t, b⟩
      · left
        change x = (old t).lower 2 ∨ x = (old t).upper 2 at ht
        have hb := hOld t 2
        cases hs : s 2 <;> simp [before, nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, hs] at hb ⊢ <;>
          (rcases ht with h | h) <;> omega
      · cases b
        · left
          have hb := hRoom t 2
          cases hs : s 2 <;> simp [all, before, nativeLandingChartBoxes, nativeDeliveryColumn, nativeDeliveryEnd,
            nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, hs] at hb ht ⊢ <;> (rcases ht with h | h) <;> omega
        · cases hs : s 2 <;>
            simp [all, nativeLandingChartBoxes, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at ht ⊢ <;>
            (rcases ht with h | h) <;> omega
  cases hs : s 2 <;> simp [hs] at hLocal hDepth ⊢ <;> omega

end ContinuousRectangleTilings

end

/-! The last native chart cut intervals are read directly from the actual landing. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- None of the old path pieces, upright columns, or widened rooms
uses the exterior x wall of its native enclosure. -/
theorem nativeLandingChart_strict_outward_x
    {I : Type} {T minSpan extra : ℕ} (mode : OpenCornerExteriorMode)
    (F R H : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (p : ℤ)
    (hHull : if s 0 then R.lower 0 < H.lower 0 else H.upper 0 < R.upper 0)
    (hOld : ∀ t, (nativeBentChartBoxes mode F f L s axis E far t).IsNestedIn H)
    (hLand : ∀ t, let land := nativeLandingRoom R T wing (far t) (s 2) p
      R.lower 0 < land.lower 0 ∧ land.upper 0 < R.upper 0) :
    ∀ t, let B := nativeLandingChartBoxes mode F R f L s axis E far wing p t
      if s 0 then R.lower 0 < B.lower 0 else B.upper 0 < R.upper 0 := by
  rintro (t | ⟨t, b⟩) B
  · have hb := hOld t 0
    change H.lower 0 ≤ B.lower 0 ∧ B.lower 0 ≤ B.upper 0 ∧ B.upper 0 ≤ H.upper 0 at hb
    cases hs : s 0 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hHull ⊢ <;> omega
  · cases b
    · have hRoom := hOld (.inr (t, 3)) 0
      change H.lower 0 ≤ (placedGridRoom T (far t)).lower 0 ∧ _ ∧
        (placedGridRoom T (far t)).upper 0 ≤ H.upper 0 at hRoom
      have hT := Int.natCast_nonneg T
      cases hs : s 0 <;> simp [B, nativeLandingChartBoxes, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab,
        show (0 : Fin 3) ≠ 2 by decide, placedGridRoom, placedGridCore, hs] at hHull hRoom ⊢ <;> omega
    · have hl := hLand t
      cases s 0 <;> simp [B, nativeLandingChartBoxes] <;> first | exact hl.1 | exact hl.2

/-- For distinct actual wide-grid labels one unit of strict landing
separation is available. The fine labels remain private as well. -/
theorem wideLandingFamily_private {I : Type} (R : HalfOpenLatticeBox 3) (T enlargement : ℕ)
    (fine coarse : I → Site 3) (side : Bool) (p : ℤ)
    (hT : 0 < T) (hLabel : ∀ t j, j ≠ (2 : Fin 3) → fine t j = wideNativeFineLabel enlargement (coarse t j))
    (hInj : ∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) :
    (∀ j ≠ (2 : Fin 3), Function.Injective fun t => fine t j) ∧
    (Pairwise fun t u => (nativeLandingRoom R T (wideNativeGridWing T enlargement) (fine t) side p).SeparatedBy
      (nativeLandingRoom R T (wideNativeGridWing T enlargement) (fine u) side p) 1) := by
  constructor
  · intro j hj t u he
    change fine t j = fine u j at he
    rw [hLabel t j hj, hLabel u j hj] at he
    apply hInj j hj
    unfold wideNativeFineLabel at he
    have hp : (8 * (enlargement : ℤ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hp (add_right_cancel he)
  · intro t u hne
    have hWide := nativeLandingRoom_wideGrid_separated R R T enlargement (fine t) (fine u)
      (coarse t) (coarse u) side side p p 0 (by decide)
      (fun h => hne (hInj 0 (by decide) h)) (hLabel t 0 (by decide)) (hLabel u 0 (by decide))
    have h₀ : 0 < wideNativeGridScale T enlargement := hT.trans_le (wideNativeGridScale_ge T enlargement)
    exact hWide.lower_gap (by have h := Int.natCast_pos.mpr h₀; omega)

end ContinuousRectangleTilings

end

/-! Read both positive path certificates directly from the prepared native geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The actual entry cores lie in the same old obstacle-and-track set
whose clear delivery collar was used for the projected exterior. -/
theorem nativePath_enter_subset_old {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (fat : ℕ) (hT : fat ≤ T) (hPad : fat ≤ pad) (hf : fat ≤ f 1) (hFL : f 0 + fat ≤ L 0)
    (hL : ∀ j, f j ≤ L j) (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    let a := openCornerAnchor F s
    let old := (mode.nativeObstacle a s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    ∀ t, (↑((X t).native.literalArmCore.finsetCells ∪
      (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))) : Set (Site 3)) ⊆ old := by
  intro a old t x hx
  rcases Finset.mem_union.mp hx with h | h
  · left
    have ht : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
    have hs := (((X t).literalArmShell fat ht hT hPad hf hFL).nested
      (Int.natCast_nonneg fat)).finsetCells_subset h
    change x ∈ mode.nativeObstacle a s f L
    rw [mode.nativeObstacle_eq_terminals_union_arms a s f L hL axis hTag]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hs⟩)
  · exact Or.inr ⟨t, h⟩



end ContinuousRectangleTilings

end

/-! Literal enclosure bounds of the prepared path and delivery rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem nativeOldBand_subset_paddedHull {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (hT : 0 < T) (hTurn : 0 < turnMargin) (hAxis : ∀ t, axis t ≠ 2)
    (hL : ∀ j, f j ≤ L j) (hSpan : ∀ t, 0 < (X t).native.span)
    (hCut : ∀ t, 0 ≤ cut t)
    (hTurnFit : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra) :
    let a := openCornerAnchor F s
    let H := openCornerHull a s (openCornerPaddedReach f L extra)
    let old := (mode.nativeObstacle a s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    old ⊆ H.cells := by
  intro a H old x hx
  have hOld := nativeBentChartBoxes_nested_paddedHull banned mode F f L s axis cut X
    hT hTurn hAxis hL hSpan hCut hTurnFit
  apply (H.mem_finsetCells_iff x).mp
  rcases hx with hx | ⟨t, ht⟩
  · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
    exact (hOld (Sum.inl k)).finsetCells_subset hk
  · rw [← (X t).native.trackBox_cover] at ht
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp ht
    exact (hOld (Sum.inr (t, k))).finsetCells_subset hk

theorem nativeBeforeLanding_nested (R : HalfOpenLatticeBox 3)
    (side : Bool) (plane : ℤ) (hPos : ∀ j, R.lower j ≤ R.upper j)
    (hLo : R.lower 2 ≤ plane) (hHi : plane ≤ R.upper 2) :
    (nativeBeforeLanding R side plane).IsNestedIn R := by
  intro j
  by_cases hj : j = 2
  · subst j
    cases side <;> simp [nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, hLo, hHi]
  · simp [nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, hPos]

theorem nativeLandingRoom_nested (R : HalfOpenLatticeBox 3)
    (T wing : ℕ) (p : Site 3) (side : Bool) (plane : ℤ)
    (hLo : R.lower 2 ≤ plane) (hHi : plane ≤ R.upper 2)
    (hTangent : ∀ j ≠ (2 : Fin 3), R.lower j ≤ (nativeLandingRoom R T wing p side plane).lower j ∧
      (nativeLandingRoom R T wing p side plane).upper j ≤ R.upper j) :
    (nativeLandingRoom R T wing p side plane).IsNestedIn R := by
  intro j
  by_cases hj : j = 2
  · subst j
    cases side <;> simp [nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hLo, hHi]
  · exact ⟨(hTangent j hj).1, sub_nonneg.mp (by
      rw [nativeLandingRoom_tangent_width _ _ _ _ _ _ j hj]
      positivity), (hTangent j hj).2⟩

theorem nativeDeliveryColumn_subset_of_nestedRoom (R : HalfOpenLatticeBox 3)
    (T : ℕ) (p : Site 3) (side : Bool)
    (hRoom : (placedGridRoom T p).IsNestedIn R) :
    (nativeDeliveryColumn R T p side).finsetCells ⊆ R.finsetCells := by
  intro x hx
  have hp := ((nativeDeliveryColumn R T p side).mem_finsetCells_iff x).mp hx
  apply (R.mem_finsetCells_iff x).mpr
  intro j
  have hr := hRoom j
  have ht := Int.natCast_nonneg T
  have hh := hp j
  by_cases hj : j = 2
  · subst j
    cases side <;> simp [nativeDeliveryColumn, nativeDeliveryEnd, HalfOpenLatticeBox.axisSlab] at hh <;> omega
  · simp only [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore] at hh
    simp only [placedGridRoom] at hr
    omega

/-- The original protected arm, literal bent track, upright core, and
wide landing are all contained in the same enclosure. -/
theorem FixedApertureBentExit.nativePathCore_subset_enclosure
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) :
    let before := nativeBeforeLanding R (s 2) plane
    let entry := X.native.literalArmCore.finsetCells ∪ X.native.bentTrackCells X.far (openCornerTurnAxis axis)
    entry ⊆ R.finsetCells → before.IsNestedIn R → (placedGridRoom T X.far).IsNestedIn before →
    (nativeLandingRoom R T wing X.far (s 2) plane).IsNestedIn R →
    X.nativePathCore R wing plane ⊆ R.finsetCells := by
  intro before entry hEntry hBefore hRoom hLand
  exact Finset.union_subset (Finset.union_subset hEntry
    ((nativeDeliveryColumn_subset_of_nestedRoom before T X.far (s 2) hRoom).trans hBefore.finsetCells_subset))
      hLand.finsetCells_subset

end ContinuousRectangleTilings

end

/-! Build the rounded literal native node and its positive projected receiver. -/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Choose the physical enclosure and internal delivery plane from a
single padded budget. Its local positive complement can emit into
the actual coarse neighboring cell once that cell has been located.
The positive solver uses the unchanged original native arms and
wide periodic continuations. -/
theorem TwoAxisCondition.exists_wideNativeBandNode_bounded_three_p2mProof_5632f34f3adf
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K aperture clearance : ℕ, 2 ≤ aperture ∧ 0 < clearance ∧
      ∀ gap capDepth : ℕ, clearance ≤ gap → a * M + gap ≤ capDepth →
      ∀ {I J : Type} [Fintype I] [Fintype J] {banned : Fin 3 → Finset ℤ}
        {T pad minSpan turnMargin extra : ℕ} (mode : OpenCornerExteriorMode)
        (F G : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
        (axis : I → Fin 3) (cut : I → ℤ)
        (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
        (coarse : I → Site 3) (enlargement landingDepth outerDepth margin : ℕ),
      let anchor := openCornerAnchor F s
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      Fintype.card I ≤ 2 → aperture ≤ T → aperture ≤ pad → 0 < minSpan → 0 < turnMargin →
      (∀ j, aperture ≤ f j ∧ f j + aperture ≤ L j) → (∀ j, F.upper j - F.lower j = (f j : ℤ)) →
      (∀ j, mode.hasExit j ↔ ∃ t, axis t = j) → Function.Injective axis →
      (∀ t, aperture ≤ (X t).native.span) →
      (∀ t, let r := (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ)
        r + (aperture : ℤ) ≤ cut t ∧ cut t + (X t).turn + 3 * (T : ℤ) ≤ r + extra) →
      (∀ t j, j ≠ (2 : Fin 3) → let r := (openCornerReach f L j : ℤ)
        let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
        r + (aperture : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) →
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j) →
      0 < margin → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach f L j : ℤ) + aperture) →
      (∀ j, openCornerAmbientLo anchor s G j = 0 ∨
        openCornerAmbientLo anchor s G j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ j, (openCornerReach f L j : ℤ) + travel + (aperture : ℤ) + (mesh : ℤ) +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor s G j) →
      ∃ lo hi : Site 3, ∃ z : ℤ,
        let R := openCornerBox anchor s lo hi
        let plane := physicalChartCut anchor s 2 z
        let land (t : I) := nativeLandingRoom R T wing (X t).far (s 2) plane
        let boxes := nativeLandingChartBoxes mode F R f L s axis (fun t => (X t).native)
          (fun t => (X t).far) wing plane
        let U := cohortCommonExterior R Finset.univ boxes
        let sleeves := Finset.univ.biUnion fun t =>
          (nativeExitArm anchor s f L (axis t)).finsetCells \ (X t).native.literalArmCore.finsetCells
        let free := nativeFreeCornerWindow R (s 2) (margin : ℤ)
        let before := nativeBeforeLanding R (s 2) plane
        let old : Set (Site 3) := (mode.nativeObstacle anchor s f L : Set (Site 3)) ∪
          {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
        R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
        (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor s j (hi j)) ∧
        (∀ j, lo j = openCornerAmbientLo anchor s G j ∨ (mesh : ℤ) ∣ physicalChartCut anchor s j (lo j)) ∧
        (∀ t j, j ≠ (2 : Fin 3) → R.lower j ≤ (placedGridRoom mesh (coarse t)).lower j ∧
          (placedGridRoom mesh (coarse t)).upper j ≤ R.upper j) ∧
        (∀ t j, j ≠ (2 : Fin 3) → R.lower j + (margin : ℤ) ≤ (land t).lower j ∧
          (land t).upper j + (margin : ℤ) ≤ R.upper j) ∧
        (T : ℤ) ∣ plane ∧ R.lower 2 < plane ∧ plane < R.upper 2 ∧
        (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach f L j : ℤ) + aperture ≤ hi j) ∧
        (∀ j, (lo j = 0 ∧ openCornerAmbientLo anchor s G j = 0) ∨ lo j + (aperture : ℤ) ≤ 0) ∧
        (∀ j, R.upper j - R.lower j ≤ (openCornerReach f L j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
        (landingDepth : ℤ) + T ≤ (if s 2 then plane - R.lower 2 else R.upper 2 - plane) ∧
        (∀ x ∈ old, if s 2 then plane + 1 ≤ x 2 else x 2 + 1 < plane) ∧
        (∀ t, (placedGridRoom T (X t).far).IsNestedIn before) ∧
        (∀ t, (T : ℤ) ≤ (nativeDeliveryEnd before T (X t).far (s 2)).2 -
          (nativeDeliveryEnd before T (X t).far (s 2)).1) ∧
        (∀ t, Disjoint (nativeDeliveryCollar before T (X t).far (s 2)).cells old) ∧
        (∀ t, (land t).IsNestedIn R) ∧
        (∀ t, (X t).nativePathCore R wing plane ⊆ R.finsetCells) ∧
        Pairwise (fun t u => Disjoint ((X t).nativePathCore R wing plane) ((X u).nativePathCore R wing plane)) ∧
        (∀ t, Disjoint (mode.nativeTerminals anchor s f L) ((X t).nativePathCore R wing plane)) ∧
        mode.nativeTerminals anchor s f L ⊆ R.finsetCells ∧
        (∀ j ≠ (2 : Fin 3), free.lower j = R.lower j ∧ free.upper j = R.lower j + (margin : ℤ)) ∧
        U ∪ sleeves = R.finsetCells \ (mode.nativeTerminals anchor s f L ∪
          Finset.univ.biUnion (fun t => (X t).nativePathCore R wing plane)) ∧
        ∀ receiver : HalfOpenLatticeBox 3,
        (∀ j ≠ (2 : Fin 3), (((((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
          min (free.upper j) (receiver.upper j) - max (free.lower j) (receiver.lower j)) →
        ∃ Y : ExteriorReceiver Q M a K gap R,
          Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = capDepth ∧
          (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
            Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
          FiniteRegionTiling Q ((U ∪ sleeves) ∪ Y.output) ∧ finiteRegionCharge Q Y.output = -finiteRegionCharge Q (U ∪ sleeves) := by
  obtain ⟨D, hD, solve⟩ := hQ.exists_positiveRestoredNativeLanding_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, hMin, fun a ha haP => ?_⟩
  obtain ⟨K, aperture, clearance, hA, hClear, solve⟩ := solve a ha haP
  refine ⟨K, aperture, clearance, hA, hClear, ?_⟩
  intro gap capDepth hGap hCap I J _ _ banned T pad minSpan turnMargin extra mode F G f L s axis cut X
    coarse enlargement landingDepth outerDepth margin anchor wing mesh travel hCount hT hPad hSpanPos hTurnPos hFL hSize
    hTag hAxisInj hSpan hTurn hLocal hLabel hInj hBlocked hMargin hLandingDepth hMarginDepth hMeshMargin hRes hLo hHi
  have hApos : 0 < aperture := by omega
  have hTpos := hApos.trans_le hT
  have hMeshpos := hTpos.trans_le (wideNativeGridScale_ge T enlargement)
  have hAxis (t : I) : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
  have hFL' (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hFL j).2
  have hCut (t : I) : (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t := by
    have h := (hTurn t).1
    have hN := Int.natCast_nonneg aperture
    omega
  have hCut0 (t : I) : 0 ≤ cut t := (Int.natCast_nonneg _).trans (hCut t)
  have hSpan0 (t : I) : 0 < (X t).native.span := hApos.trans_le (hSpan t)
  obtain ⟨lo, hi, z, hNest, hOut, hActualNear, hhi, hRWidth, hHiPhase, hLoPhase, hPlane, hWindow, hFar, hPL, hPU, hDepth⟩ :=
    exists_boundedAlignedNativeLandingEnclosure anchor s G f L T mesh aperture extra landingDepth outerDepth
      hTpos hMeshpos hApos hT hLo hHi
  let R := openCornerBox anchor s lo hi
  let p := physicalChartCut anchor s 2 z
  let H := openCornerHull anchor s (openCornerPaddedReach f L extra)
  let before := nativeBeforeLanding R (s 2) p
  let land (t : I) := nativeLandingRoom R T wing (X t).far (s 2) p
  have hlo (j : Fin 3) : lo j = 0 ∨ lo j + (aperture : ℤ) ≤ 0 := (hActualNear j).imp_left And.left
  have hlo' (j : Fin 3) : lo j ≤ 0 := by have h := hlo j; omega
  have hHi' (j : Fin 3) : (openCornerReach f L j : ℤ) + (aperture : ℤ) ≤ hi j := by
    have h := hhi j
    have hn := Int.natCast_nonneg travel
    omega
  have hFarBudget (j : Fin 3) : (openCornerReach f L j : ℤ) + extra + 4 * (T : ℤ) + landingDepth + aperture ≤ hi j := by
    have h := hhi j
    push_cast at h
    omega
  have hSpanFit (t : I) : (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + aperture ≤ hi (axis t) := by
    have h := (hLocal t (axis t) (hAxis t)).2
    rw [if_pos rfl] at h
    have h' := hFarBudget (axis t)
    have hw := Int.natCast_nonneg wing
    omega
  have hTurnLo (t : I) : (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) + aperture ≤ cut t + (X t).turn := by
    have h := (hTurn t).1
    have ht := Int.natCast_nonneg (X t).turn
    omega
  have hTurnHi (t : I) : cut t + (X t).turn + 3 * (T : ℤ) + aperture ≤ hi (openCornerTurnAxis (axis t)) := by
    have h := (hTurn t).2
    have hi := hFarBudget (openCornerTurnAxis (axis t))
    omega
  have hz : (f 2 : ℤ) < z := by
    have hL := Int.ofNat_le.mpr (hFL' 2)
    have h : (openCornerPaddedReach f L extra 2 : ℤ) = L 2 := by simp [openCornerPaddedReach, openCornerReach]
    omega
  have hSide (t : I) (j : Fin 3) (hj : j ≠ 2) :
      R.lower j + (margin : ℤ) ≤ (land t).lower j ∧ (land t).upper j + (margin : ℤ) ≤ R.upper j := by
    have hm := Int.ofNat_le.mpr hMarginDepth
    have h := hFarBudget j
    exact (X t).wideLanding_tangentMargins lo hi wing aperture margin p (hAxis t) hlo' j hj
      (hRes j hj) (by omega) (hLocal t j hj).1 (hLocal t j hj).2
  have hLandWin (t : I) (j : Fin 3) (hj : j ≠ 2) :
      let orient (x : ℤ) := if s j then anchor j - x else x - anchor j
      nativeMeshWindow hi f L aperture j (orient ((land t).lower j)) ∧
        nativeMeshWindow hi f L aperture j (orient ((land t).upper j)) :=
    (X t).landingWindow_of_outward_budget (hAxis t) R hi wing aperture p j hj (hLocal t j hj).1
      ((hLocal t j hj).2.trans (by have h := hFarBudget j; omega))
  have hLabel' (t : I) (j : Fin 3) (hj : j ≠ 2) := (hLabel t j hj).1
  have hOuter (t : I) := nativeWideGridOuterRoom_tangentFit R T enlargement (X t).far (coarse t) (s 2) p
    (hLabel' t) (fun j hj => by
      have h := hSide t j hj
      have hm : (wideNativeGridScale T enlargement : ℤ) ≤ margin := Int.ofNat_le.mpr hMeshMargin
      change _ ≤ (land t).lower j ∧ (land t).upper j + _ ≤ _
      exact ⟨by omega, by omega⟩)
  have hOld := nativeBentChartBoxes_nested_paddedHull banned mode F f L s axis cut X hTpos hTurnPos
    hAxis hFL' hSpan0 hCut0 (fun t => (hTurn t).2)
  have hPadded (j : Fin 3) (hj : j ≠ 2) : (openCornerPaddedReach f L extra j : ℤ) ≤ hi j := by
    simp only [openCornerPaddedReach, if_neg hj, Nat.cast_add]
    have h := hFarBudget j
    omega
  obtain ⟨hRoom, hNormalDepth⟩ := nativeBeforeLanding_deliveries_of_paddedReach mode F f L s axis cut X lo hi z
    hTpos hTurnPos hAxis hFL' hSpan0 hCut0 (fun t => (hTurn t).2) hlo' hPadded hFar
  have hHull : H.IsNestedIn before := by
    intro j
    have h := hlo' j
    have hr := Int.natCast_nonneg (openCornerPaddedReach f L extra j)
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simp [H, before, R, p, nativeBeforeLanding, openCornerHull,
        HalfOpenLatticeBox.axisSlab, openCornerBox, physicalChartCut, hs] <;> omega
    · have hh := hPadded j hj
      cases hs : s j <;> simp [H, before, R, nativeBeforeLanding, openCornerHull,
        HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, openCornerBox, hs] <;> omega
  have hLast := nativeLandingLevels_farDepth mode F R f L s axis (fun t => (X t).native) (fun t => (X t).far)
    wing p (a * M + gap) hPL.le hPU.le (by
      have h := Int.ofNat_le.mpr hLandingDepth
      have hn := Int.natCast_nonneg T
      change (landingDepth : ℤ) + T ≤ if s 2 then p - R.lower 2 else R.upper 2 - p at hDepth
      omega) (fun t j => ⟨(hHull j).1.trans (hOld t j).1, (hOld t j).2.1,
        (hOld t j).2.2.trans (hHull j).2.2⟩) hRoom
  have hBand := nativeLanding_old_band_of_paddedReach banned mode F f L s axis cut X
    hTpos hTurnPos hAxis hFL' hSpan0 hCut0 (fun t => (hTurn t).2) z
    (by have hn := Int.natCast_nonneg T; omega)
  have hSide' (t : I) (j : Fin 3) (hj : j ≠ 2) : R.lower j < (land t).lower j ∧ (land t).upper j < R.upper j := by
    have h := hSide t j hj
    have hm := Int.natCast_pos.mpr hMargin
    omega
  have hStrict := nativeLandingChart_strict_outward_x mode F R H f L s axis (fun t => (X t).native)
    (fun t => (X t).far) wing p (by
      have h := hFarBudget 0
      cases hs : s 0 <;> simp [H, R, openCornerHull, openCornerBox, openCornerPaddedReach, hs] <;> omega)
    hOld (fun t => hSide' t 0 (by decide))
  obtain ⟨hPrivate, hLandSep⟩ := wideLandingFamily_private R T enlargement (fun t => (X t).far) coarse (s 2) p
    hTpos hLabel' hInj
  have hSafe := nativeDeliveryCollars_clear_of_private_labels before F mode f L s axis cut X
    hTpos hFL' hAxis hCut hSize hBlocked (fun t j hj => (hLabel t j hj).2) hPrivate
  have hFreeW (j : Fin 3) (hj : j ≠ 2) : R.lower j + (margin : ℤ) ≤ R.upper j := by
    have h := hFarBudget j
    have h' := hlo' j
    have hm := Int.ofNat_le.mpr hMarginDepth
    have hn := Int.natCast_nonneg (openCornerReach f L j)
    have he : R.upper j - R.lower j = hi j - lo j := openCornerBox_width anchor s lo hi j
    omega
  obtain ⟨hFreeNest, hFreePos, hFreeFace, hFreeCorners, hFree⟩ := nativeFreeCornerWindow_geometry mode F R f L s axis
    (fun t => (X t).native) (fun t => (X t).far) wing p margin (Int.natCast_pos.mpr hMargin) hFreeW hPL hPU hBand
    (fun t => (hSide t 0 (by decide)).1)
  have hExact := nativeLanding_restored_eq_sdiff banned mode F f L s axis cut X lo hi wing z aperture
    hTpos hT hPad (hFL 1).1 (hFL 0).2 hFL' hlo'
    (fun j => (le_add_of_nonneg_right (Int.natCast_nonneg aperture)).trans (hHi' j)) hz.le hAxisInj hTag
    (fun t => (hSafe t).mono_right Set.subset_union_left)
  let old : Set (Site 3) := (mode.nativeObstacle anchor s f L : Set (Site 3)) ∪
    {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
  have hOldFit : old ⊆ H.cells :=
    nativeOldBand_subset_paddedHull banned mode F f L s axis cut X
      hTpos hTurnPos hAxis hFL' hSpan0 hCut0 (fun t => (hTurn t).2)
  have hPos (j : Fin 3) : R.lower j ≤ R.upper j := (hNest j).2.1
  have hBefore : before.IsNestedIn R := nativeBeforeLanding_nested R (s 2) p hPos hPL.le hPU.le
  have hBeforeFit (x : Site 3) (hx : x ∈ old) : x ∈ R.cells := by
    have hh := hOldFit hx
    intro j
    have hb := hHull j
    have hR := hBefore j
    exact ⟨(hR.1.trans hb.1).trans (hh j).1, (hh j).2.trans_le (hb.2.2.trans hR.2.2)⟩
  have hLandFit (t : I) : (land t).IsNestedIn R := nativeLandingRoom_nested R T wing (X t).far (s 2) p
    hPL.le hPU.le (fun j hj => ⟨(hSide' t j hj).1.le, (hSide' t j hj).2.le⟩)
  have hPairs := nativePathCore_pairwiseDisjoint banned mode F R f L s axis cut X wing p aperture
    hTpos (hA.trans hPad) hT hPad (hFL 1).1 (hFL 0).2 hFL' hAxisInj hTag
    (fun x hx => by
      have h := hBand x hx
      change (if s 2 then p + 1 ≤ x 2 else x 2 + 1 < p) at h
      cases hs : s 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega)
    hSafe (fun _ _ hn => ⟨0, by decide, fun he => hn (hPrivate 0 (by decide) he)⟩) hLandSep
  have hSeparate := nativePathCore_disjoint_nativeTerminals banned mode F R f L s axis cut X wing p aperture
    hTpos hT hPad (hFL 1).1 (hFL 0).2 hFL' hTag
    (fun t => (hSafe t).mono_right Set.subset_union_left)
    (fun x hx => by
      have h := hBand x (Or.inl hx)
      change (if s 2 then p + 1 ≤ x 2 else x 2 + 1 < p) at h
      cases hs : s 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega)
  have hCoreFits (t : I) : (X t).nativePathCore R wing p ⊆ R.finsetCells := by
    apply (X t).nativePathCore_subset_enclosure R wing p _ hBefore (hRoom t) (hLandFit t)
    intro x hx
    have h := nativePath_enter_subset_old banned mode F f L s axis cut X aperture hT hPad
      (hFL 1).1 (hFL 0).2 hFL' hTag t hx
    exact (R.mem_finsetCells_iff x).mpr (hBeforeFit x h)
  have hTermFits : mode.nativeTerminals anchor s f L ⊆ R.finsetCells := by
    intro x hx
    have ht : x ∈ mode.nativeObstacle anchor s f L := by
      rw [mode.nativeObstacle_eq_terminals_union_arms anchor s f L hFL' axis hTag]
      exact Finset.mem_union_left _ hx
    exact (R.mem_finsetCells_iff x).mpr (hBeforeFit x (Or.inl ht))
  refine ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hOuter, hSide, hPlane, hPL, hPU,
    hlo', hHi', hActualNear, hRWidth, hDepth, hBand, hRoom, hNormalDepth, hSafe, hLandFit, hCoreFits, hPairs,
    hSeparate, hTermFits, hFreeCorners, hExact, ?_⟩
  intro receiver hOverlap
  refine solve gap capDepth hGap hCap banned T pad minSpan turnMargin extra mode F f L s axis cut X lo hi wing z
    hCount hT hPad hSpanPos hTag hAxisInj hlo (fun j => (hFL j).1) (fun j => (hFL j).2) hHi'
    hSpan hSpanFit hTurnLo hTurnHi hCut hz (wideNativeGridWing_period enlargement (dvd_refl T))
    hPlane hWindow hLandWin ?_ hStrict hBand hPL hPU hSide' hLandSep hRoom hNormalDepth hSafe
    (fun _ _ hn => ⟨0, by decide, fun h => hn (hPrivate 0 (by decide) h)⟩)
    (nativeFreeCornerWindow R (s 2) margin) receiver hFreeNest hFreePos hFreeFace (fun x hx _ => hFree hx) hOverlap
  intro j x hx
  by_cases hj : j = 2
  · subst j
    simpa only [if_true] using hLast x hx
  · simp only [if_neg hj, Nat.cast_zero]
    split <;> omega



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_wideNativeBandNode_bounded_three_p2mProof_5632f34f3adf := @ContinuousRectangleTilings.TwoAxisCondition.exists_wideNativeBandNode_bounded_three_p2mProof_5632f34f3adf
