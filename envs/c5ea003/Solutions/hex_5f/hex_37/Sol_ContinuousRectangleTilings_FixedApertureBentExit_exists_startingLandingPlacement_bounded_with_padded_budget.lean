-- Prove2me | solution 1 for ContinuousRectangleTilings.FixedApertureBentExit.exists_startingLandingPlacement_bounded_with_padded_budget
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:12:08.939687+00:00
-- url     : https://prove2.me/submissions/4761cfbb-bb81-4f8e-a138-e97698b1465e

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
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
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Theorems.hex_33.hex_6a.Thm_ContinuousRectangleTilings_FixedApertureBentExit_track_subset_guard
import Theorems.hex_f7.hex_63.Thm_ContinuousRectangleTilings_bentTrackChartLevels_extended_withRaw_gap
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

/-! Exact exterior chart of widened native handoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton









/-- A widened room adds only mesh cuts in the reserved outward
windows. Its shared physical cut is never rounded again. -/
theorem nativeLandingChartLevels_withRaw_gap {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (wing fat : ℕ) (z : ℤ)
    (hT : 0 < T) (hg : fat ≤ T) (hPad : fat ≤ pad)
    (hAxis : ∀ t, axis t ≠ 2)
    (hLo : ∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : ∀ j, fat ≤ f j) (hL : ∀ j, f j + fat ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hSpan : ∀ t, fat ≤ (X t).native.span)
    (hSpanFit : ∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t))
    (hTurnLo : ∀ t, let j := openCornerTurnAxis (axis t)
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn)
    (hTurnHi : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) + fat ≤ hi j)
    (hWing : T ∣ wing) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let p := physicalChartCut a s 2 z
    let boxes := nativeLandingChartBoxes mode F A f L s axis (fun t => (X t).native) (fun t => (X t).far) wing p
    let levels := bentTrackChartLevels A boxes
    ((T : ℤ) ∣ p) → nativeMeshWindow hi f L fat 2 z →
    (∀ t j, j ≠ (2 : Fin 3) →
      let B := nativeLandingRoom A T wing (X t).far (s 2) p
      let oriented (x : ℤ) := if s j then a j - x else x - a j
      nativeMeshWindow hi f L fat j (oriented (B.lower j)) ∧
      nativeMeshWindow hi f L fat j (oriented (B.upper j))) →
    ∀ j x y, x ∈ levels j ∪ nativeRawPhysicalLevels a s f L j →
      y ∈ levels j ∪ nativeRawPhysicalLevels a s f L j → x < y → (fat : ℤ) ≤ y - x := by
  intro a A p boxes levels hMesh hZ hLanding
  let B (k : I × Bool) := if k.2 then nativeLandingRoom A T wing (X k.1).far (s 2) p
    else nativeDeliveryColumn (nativeBeforeLanding A (s 2) p) T (X k.1).far (s 2)
  apply bentTrackChartLevels_extended_withRaw_gap banned T pad minSpan turnMargin extra mode F f L s axis cut X
    B lo hi fat hT hg hPad hLo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi
  rintro ⟨t, b⟩ j x hx
  have hVertical :
      ((T : ℤ) ∣ p) ∧ ∃ q : ℤ, p = physicalChartCut a s 2 q ∧ nativeMeshWindow hi f L fat 2 q :=
    ⟨hMesh, z, rfl, hZ⟩
  cases b <;> by_cases hj : j = 2
  · subst j
    cases hs : s 2 <;>
      simp only [B, hs, nativeBeforeLanding, nativeDeliveryColumn, nativeDeliveryEnd, Bool.false_eq_true,
        if_false, if_true, HalfOpenLatticeBox.axisSlab, Function.update_self] at hx
    · rcases hx with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨t, hAxis t, Or.inr rfl⟩))
      · exact Or.inr (Or.inr (Or.inr hVertical))
    · rcases hx with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr hVertical))
      · exact Or.inr (Or.inr (Or.inl ⟨t, hAxis t, Or.inl rfl⟩))
  · refine Or.inr (Or.inr (Or.inl ⟨t, hAxis t, ?_⟩))
    simpa only [B, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
      Bool.false_eq_true, if_false, if_neg hj] using hx
  · subst j
    cases hs : s 2 <;>
      simp only [B, hs, nativeLandingRoom, Bool.false_eq_true, if_false, if_true,
        HalfOpenLatticeBox.axisSlab, Function.update_self] at hx
    · rcases hx with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr hVertical))
      · exact Or.inr (Or.inl rfl)
    · rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr hVertical))
  · have hR : ((T : ℤ) ∣ ((X t).far j) * gridPitch T) := by
      refine ⟨4 * (X t).far j, ?_⟩
      simp only [gridPitch]
      ring
    have hD : ((T : ℤ) ∣ x) := by
      simp only [B, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
        placedGridCore, if_true] at hx
      rcases hx with rfl | rfl
      · exact dvd_sub (dvd_add hR (dvd_refl _)) (Int.natCast_dvd_natCast.mpr hWing)
      · exact dvd_add (dvd_add hR (dvd_mul_left _ _)) (Int.natCast_dvd_natCast.mpr hWing)
    have hW : nativeMeshWindow hi f L fat j (if s j then a j - x else x - a j) := by
      change x = (B (t, true)).lower j ∨ x = (B (t, true)).upper j at hx
      rcases hx with rfl | rfl
      · exact (hLanding t j hj).1
      · exact (hLanding t j hj).2
    refine Or.inr (Or.inr (Or.inr ⟨hD, (if s j then a j - x else x - a j), ?_, hW⟩))
    cases hs : s j <;> simp [a, physicalChartCut, hs]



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



end ContinuousRectangleTilings

end

/-! Strict enclosure margins of the two literal native track rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem placedRoom_strict_of_orientedEndpoints
    (a : Site 3) (s : Fin 3 → Bool) (lo hi : Site 3) (T : ℕ) (p : Site 3) (j : Fin 3) (x : ℤ)
    (hLo : lo j + 1 ≤ x) (hHi : x + 3 * (T : ℤ) + 1 ≤ hi j)
    (hFace : if s j then (placedGridRoom T p).upper j = a j - x
      else (placedGridRoom T p).lower j = a j + x) :
    let R := openCornerBox a s lo hi
    R.lower j + 1 ≤ (placedGridRoom T p).lower j ∧
      (placedGridRoom T p).upper j + 1 ≤ R.upper j := by
  have hw : (placedGridRoom T p).upper j - (placedGridRoom T p).lower j = 3 * (T : ℤ) := by
    simp [placedGridRoom]
  intro R
  cases hs : s j <;> simp [R, openCornerBox, hs] at hFace ⊢ <;> omega

/-- Both the native turn and its widened landing seed room lie strictly
between the actual enclosure walls, including along a retained near wall. -/
theorem FixedApertureBentExit.strict_seedRoomMargins
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (lo hi : Site 3) (hPad : 0 < pad) (hSpan : 0 < X.native.span)
    (hLo : ∀ j, lo j ≤ 0)
    (hF : ∀ j, (f j : ℤ) ≤ hi j)
    (hSpanFit : (openCornerReach f L axis : ℤ) + X.native.span + 3 * (T : ℤ) + 1 ≤ hi axis)
    (hCut : 0 ≤ cut)
    (hTurn : 0 < X.turn)
    (hTurnFit : cut + X.turn + 3 * (T : ℤ) + 1 ≤ hi (openCornerTurnAxis axis)) :
    let R := openCornerBox (openCornerAnchor F s) s lo hi
    (∀ j, R.lower j + 1 ≤ (placedGridRoom T X.native.site).lower j ∧
      (placedGridRoom T X.native.site).upper j + 1 ≤ R.upper j) ∧
    (∀ j, R.lower j + 1 ≤ (placedGridRoom T X.far).lower j ∧
      (placedGridRoom T X.far).upper j + 1 ≤ R.upper j) := by
  intro R
  let a := openCornerAnchor F s
  have hNative (j : Fin 3) : R.lower j + 1 ≤ (placedGridRoom T X.native.site).lower j ∧
      (placedGridRoom T X.native.site).upper j + 1 ≤ R.upper j := by
    by_cases hj : j = axis
    · subst j
      have hFace := X.native.profile.end_face
      refine placedRoom_strict_of_orientedEndpoints a s lo hi T X.native.site axis
        ((openCornerReach f L axis : ℤ) + X.native.span) ?_ hSpanFit ?_
      · have hp := Int.natCast_pos.mpr hSpan
        have hn := Int.natCast_nonneg (openCornerReach f L axis)
        have hl := hLo axis
        omega
      · cases hs : s axis <;> simp [a, openCornerGridExitLink, openCornerBox, hs, sub_add_eq_sub_sub] at hFace ⊢
        · exact hFace.symm
        · exact hFace
    · have hFace := X.native.profile.transverse j hj
      have hlo := (X.transverse j hj).1
      have hhi := (X.transverse j hj).2.2
      have hf := hF j
      have hl := hLo j
      have hUsed : 0 < X.native.offset j := by
        simp only [openCornerNativeOffset] at hlo
        omega
      apply placedRoom_strict_of_orientedEndpoints a s lo hi T X.native.site j (X.native.offset j)
      · have h := Int.natCast_pos.mpr hUsed
        omega
      · have h : (X.native.offset j : ℤ) + 3 * (T : ℤ) + pad ≤ f j := by exact_mod_cast hhi
        omega
      · cases hs : s j
        · simpa [a, openCornerGridExitLink, openCornerBox, hs, hj] using hFace.1
        · simpa [a, openCornerGridExitLink, openCornerBox, hs, hj] using hFace.2.1
  refine ⟨hNative, fun j => ?_⟩
  by_cases hj : j = openCornerTurnAxis axis
  · subst j
    refine placedRoom_strict_of_orientedEndpoints a s lo hi T X.far _ (cut + X.turn) ?_ hTurnFit ?_
    · have hl := hLo (openCornerTurnAxis axis)
      have ht := Int.natCast_pos.mpr hTurn
      omega
    · simpa [a, sub_add_eq_sub_sub, add_assoc] using X.turn_plane
  · simpa only [placedGridRoom, X.same j hj] using hNative j

end ContinuousRectangleTilings

end

/-! Jointly prepared wide landing for a literal starting column. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The same rounded physical enclosure and landing plane used by the
ordinary receiver supply all pre-collar geometry of a starting receiver. -/
theorem FixedApertureBentExit.exists_startingLandingPlacement_bounded_with_padded_budget_p2mProof_2173d053d951
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (G : HalfOpenLatticeBox 3) (coarse : Site 3) (enlargement fat landingDepth outerDepth margin : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) (hTurnPos : 0 < turnMargin)
    (hFL : ∀ j, fat ≤ f j ∧ f j + fat ≤ L j) (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hSpan : fat ≤ X.native.span)
    (hTurn : (openCornerReach f L 0 : ℤ) + (fat : ℤ) ≤ cut ∧
      cut + X.turn + 3 * (T : ℤ) ≤ (openCornerReach f L 0 : ℤ) + extra)
    (hLabel : ∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j) ∧ X.far j ∉ banned j)
    (hBlocked : ∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j)
    (hMargin : 0 < margin) (hMarginDepth : margin ≤ landingDepth)
    (hMeshMargin : wideNativeGridScale T enlargement ≤ margin)
    (hRes : ∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach f L j : ℤ) + fat) :
    let anchor := openCornerAnchor F s
    let wing := wideNativeGridWing T enlargement
    let mesh := wideNativeGridScale T enlargement
    let travel := extra + 4 * T + landingDepth
    (∀ j ≠ (2 : Fin 3), let r := (openCornerReach f L j : ℤ)
      let x := if j = (1 : Fin 3) then r + (X.native.span : ℤ) else cut + (X.turn : ℤ)
      r + (fat : ℤ) + wing ≤ x + (T : ℤ) ∧ x + 2 * (T : ℤ) + wing + fat ≤ r + extra) →
    (∀ j, openCornerAmbientLo anchor s G j = 0 ∨
      openCornerAmbientLo anchor s G j ≤ -(fat : ℤ) - (mesh : ℤ)) →
    (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) + (mesh : ℤ) +
      (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor s G j) →
    ∃ lo hi : Site 3, ∃ z : ℤ,
      let R := openCornerBox anchor s lo hi
      let p := physicalChartCut anchor s 2 z
      let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
        (fun _ => X.native) (fun _ => X.far) wing p
      let oldLevels (j : Fin 3) := bentTrackChartLevels R plain j ∪ nativeRawPhysicalLevels anchor s f L j
      let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) ∪
        (X.native.bentTrackCells X.far 0 : Set (Site 3))
      let before := nativeBeforeLanding R (s 2) p
      let land := nativeLandingRoom R T wing X.far (s 2) p
      R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
      (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo anchor s G j ∨ (mesh : ℤ) ∣ physicalChartCut anchor s j (lo j)) ∧
      (∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom mesh coarse).lower j ∧
        (placedGridRoom mesh coarse).upper j ≤ R.upper j) ∧
      (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ land.lower j ∧
        land.upper j + (margin : ℤ) ≤ R.upper j) ∧
      (∀ j, (lo j = 0 ∧ openCornerAmbientLo anchor s G j = 0) ∨ lo j + (fat : ℤ) ≤ 0) ∧
      (∀ j, R.upper j - R.lower j ≤ (openCornerReach f L j : ℤ) + travel + 2 * (fat : ℤ) + 2 * mesh) ∧
      (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) ≤ hi j) ∧
      (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) ∧
      (L 2 : ℤ) + 1 ≤ z ∧ z + (landingDepth : ℤ) ≤ hi 2 ∧
      (T : ℤ) ∣ p ∧ R.lower 2 < p ∧ p < R.upper 2 ∧
      (∀ j, R.lower j + 1 ≤ (placedGridRoom T X.native.site).lower j ∧
        (placedGridRoom T X.native.site).upper j + 1 ≤ R.upper j) ∧
      (∀ j, R.lower j + 1 ≤ (placedGridRoom T X.far).lower j ∧
        (placedGridRoom T X.far).upper j + 1 ≤ R.upper j) ∧
      (∀ x ∈ old, if s 2 then p + 1 ≤ x 2 else x 2 + 1 < p) ∧
      (placedGridRoom T X.far).IsNestedIn before ∧
      (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 ∧
      Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old ∧
      (∀ j x y, x ∈ oldLevels j → y ∈ oldLevels j → x < y → (fat : ℤ) ≤ y - x) ∧
      (∀ x ∈ bentTrackChartLevels R plain 2, if s 2 then R.lower 2 < x →
          (landingDepth : ℤ) ≤ x - R.lower 2
        else x < R.upper 2 → (landingDepth : ℤ) ≤ R.upper 2 - x) ∧
      (∀ k, if s 0 then R.lower 0 < (plain k).lower 0 else (plain k).upper 0 < R.upper 0) ∧
      (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ R.upper j) := by
  intro anchor wing mesh travel hLocal hNear hHigh
  let mode := OpenCornerExteriorMode.startingParked
  let axis : Unit → Fin 3 := fun _ => 1
  let Y : ∀ t : Unit, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) cut :=
    fun _ => X
  have hT := hFat.trans_le hFT
  have hMesh := hT.trans_le (wideNativeGridScale_ge T enlargement)
  have hSpanPos := hFat.trans_le hSpan
  have hL (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hFL j).2
  have hAxis (t : Unit) : axis t ≠ 2 := by decide
  have hCut : (openCornerReach f L 0 : ℤ) ≤ cut := by have h := hTurn.1; omega
  have hCut0 := (Int.natCast_nonneg _).trans hCut
  have hTurnFit (t : Unit) : let j := openCornerTurnAxis (axis t)
      cut + (Y t).turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra := hTurn.2
  obtain ⟨lo, hi, z, hNest, hOut, hNearExact, hHi, hRWidth, hHiPhase, hLoPhase, hPlane, hWindow, hFar, hPL, hPU, hDepth⟩ :=
    exists_boundedAlignedNativeLandingEnclosure anchor s G f L T mesh fat extra landingDepth outerDepth
      hT hMesh hFat hFT hNear hHigh
  let R := openCornerBox anchor s lo hi
  let p := physicalChartCut anchor s 2 z
  let H := openCornerHull anchor s (openCornerPaddedReach f L extra)
  let before := nativeBeforeLanding R (s 2) p
  let land := nativeLandingRoom R T wing X.far (s 2) p
  have hLo (j : Fin 3) : lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0 :=
    (hNearExact j).imp_left And.left
  have hlo (j : Fin 3) : lo j ≤ 0 := by rcases hLo j with h | h <;> omega
  have hFarBudget (j : Fin 3) : (openCornerReach f L j : ℤ) + extra + 4 * (T : ℤ) + landingDepth + fat ≤ hi j := by
    have h := hHi j
    push_cast at h
    omega
  have hHi' (j : Fin 3) : (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j := by
    have h := hFarBudget j
    omega
  have hSpanFit : (openCornerReach f L 1 : ℤ) + X.native.span + 3 * (T : ℤ) + fat ≤ hi 1 := by
    have h := (hLocal 1 (by decide)).2
    rw [if_pos rfl] at h
    have h' := hFarBudget 1
    have hw := Int.natCast_nonneg wing
    omega
  have hTurnHi : cut + X.turn + 3 * (T : ℤ) + fat ≤ hi 0 := by
    have h := hTurn.2
    have hi := hFarBudget 0
    omega
  have hReachF (j : Fin 3) : f j ≤ openCornerReach f L j := by
    fin_cases j
    · exact hL 0
    · simp [openCornerReach]
    · exact hL 2
  have hFHi (j : Fin 3) : (f j : ℤ) ≤ hi j := (Int.ofNat_le.mpr (hReachF j)).trans (by have h := hHi' j; omega)
  obtain ⟨hNearSite, hFarSite⟩ := X.strict_seedRoomMargins lo hi (hFat.trans_le hPad) hSpanPos hlo hFHi
    (by omega) hCut0 (hTurnPos.trans_le X.turn_min) (by
      change cut + X.turn + 3 * (T : ℤ) + 1 ≤ hi 0
      omega)
  have hSide (j : Fin 3) (hj : j ≠ 2) :
      R.lower j + (margin : ℤ) ≤ land.lower j ∧ land.upper j + (margin : ℤ) ≤ R.upper j := by
    have hm := Int.ofNat_le.mpr hMarginDepth
    have h := hFarBudget j
    exact X.wideLanding_tangentMargins lo hi wing fat margin p (by decide) hlo j hj
      (hRes j hj) (by omega) (hLocal j hj).1 (hLocal j hj).2
  have hLandWin (t : Unit) (j : Fin 3) (hj : j ≠ 2) :
      let orient (x : ℤ) := if s j then anchor j - x else x - anchor j
      nativeMeshWindow hi f L fat j (orient (land.lower j)) ∧ nativeMeshWindow hi f L fat j (orient (land.upper j)) :=
    X.landingWindow_of_outward_budget (by decide) R hi wing fat p j hj (hLocal j hj).1
      ((hLocal j hj).2.trans (by have h := hFarBudget j; omega))
  have hOuter := nativeWideGridOuterRoom_tangentFit R T enlargement X.far coarse (s 2) p
    (fun j hj => (hLabel j hj).1) (fun j hj => by
      have h := hSide j hj
      have hm : (wideNativeGridScale T enlargement : ℤ) ≤ margin := Int.ofNat_le.mpr hMeshMargin
      change _ ≤ land.lower j ∧ land.upper j + _ ≤ _
      exact ⟨by omega, by omega⟩)
  have hOld := nativeBentChartBoxes_nested_paddedHull banned mode F f L s axis (fun _ => cut) Y
    hT hTurnPos hAxis hL (fun _ => hSpanPos) (fun _ => hCut0) hTurnFit
  have hPadded (j : Fin 3) (hj : j ≠ 2) : (openCornerPaddedReach f L extra j : ℤ) ≤ hi j := by
    simp only [openCornerPaddedReach, if_neg hj, Nat.cast_add]
    have h := hFarBudget j
    omega
  obtain ⟨hRoom, hNormalDepth⟩ := nativeBeforeLanding_deliveries_of_paddedReach mode F f L s axis (fun _ => cut) Y
    lo hi z hT hTurnPos hAxis hL (fun _ => hSpanPos) (fun _ => hCut0) hTurnFit hlo hPadded hFar
  have hHull : H.IsNestedIn before := by
    intro j
    have hl := hlo j
    have hr := Int.natCast_nonneg (openCornerPaddedReach f L extra j)
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simp [H, before, R, p, nativeBeforeLanding, openCornerHull,
        HalfOpenLatticeBox.axisSlab, openCornerBox, physicalChartCut, hs] <;> omega
    · have h := hPadded j hj
      cases hs : s j <;> simp [H, before, R, nativeBeforeLanding, openCornerHull,
        HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, openCornerBox, hs] <;> omega
  have hLast := nativeLandingLevels_farDepth mode F R f L s axis (fun t => (Y t).native) (fun t => (Y t).far)
    wing p landingDepth hPL.le hPU.le (by
      change (landingDepth : ℤ) + T ≤ if s 2 then p - R.lower 2 else R.upper 2 - p at hDepth
      omega) (fun t j => ⟨(hHull j).1.trans (hOld t j).1, (hOld t j).2.1, (hOld t j).2.2.trans (hHull j).2.2⟩) hRoom
  have hStrict := nativeLandingChart_strict_outward_x mode F R H f L s axis (fun t => (Y t).native)
    (fun t => (Y t).far) wing p (by
      have h := hFarBudget 0
      have hf := Int.natCast_pos.mpr hFat
      cases hs : s 0 <;> simp [H, R, openCornerHull, openCornerBox, openCornerPaddedReach, hs] <;> omega)
    hOld (fun _ => by
      change R.lower 0 < land.lower 0 ∧ land.upper 0 < R.upper 0
      have h := hSide 0 (by decide)
      have hm := Int.natCast_pos.mpr hMargin
      exact ⟨by omega, by omega⟩)
  have hBand := nativeLanding_old_band_of_paddedReach banned mode F f L s axis (fun _ => cut) Y
    hT hTurnPos hAxis hL (fun _ => hSpanPos) (fun _ => hCut0) hTurnFit z (by have hn := Int.natCast_nonneg T; omega)
  have hSafe := nativeDeliveryCollars_clear_of_private_labels before F mode f L s axis (fun _ => cut) Y
    hT hL hAxis (fun _ => hCut) hSize hBlocked (fun _ j hj => (hLabel j hj).2) (fun _ _ _ _ _ => Subsingleton.elim _ _)
  have hGrid := nativeLandingChartLevels_withRaw_gap banned T pad minSpan turnMargin extra mode F f L s axis (fun _ => cut) Y
    lo hi wing fat z hT hFT hPad hAxis hLo (fun j => (hFL j).1) (fun j => (hFL j).2) hHi'
    (fun _ => hSpan) (fun _ => hSpanFit) (fun _ => by
      change (openCornerReach f L 0 : ℤ) + fat ≤ cut + X.turn
      have h := hTurn.1
      have hn := Int.natCast_nonneg X.turn
      omega)
    (fun _ => hTurnHi) (wideNativeGridWing_period enlargement (dvd_refl T)) hPlane hWindow hLandWin
  have hHeight : (L 2 : ℤ) + 1 ≤ z := by
    have h : (openCornerPaddedReach f L extra 2 : ℤ) = L 2 := by simp [openCornerPaddedReach, openCornerReach]
    omega
  have hEnd : z + (landingDepth : ℤ) ≤ hi 2 := by
    cases hs : s 2 <;> simp [openCornerBox, physicalChartCut, hs] at hDepth <;> omega
  have hWidth (j : Fin 3) (_hj : j ≠ 2) : R.lower j + (margin : ℤ) ≤ R.upper j := by
    have h := hFarBudget j
    have hl := hlo j
    have hm := Int.ofNat_le.mpr hMarginDepth
    have hn := Int.natCast_nonneg (openCornerReach f L j)
    have he : R.upper j - R.lower j = hi j - lo j := openCornerBox_width anchor s lo hi j
    omega
  refine ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hOuter, hSide, hNearExact, hRWidth, fun j => (by have h := hFarBudget j; omega), hlo,
    fun j => by have h := hHi' j; omega, hHeight, hEnd, hPlane, hPL, hPU, hNearSite, hFarSite, ?_,
    hRoom (), hNormalDepth (), ?_, hGrid, hLast, hStrict, hWidth⟩
  · rintro x (hx | hx)
    · exact hBand x (Or.inl hx)
    · exact hBand x (Or.inr ⟨(), hx⟩)
  · exact (hSafe ()).mono_right (by rintro x (hx | hx); exact Or.inl hx; exact Or.inr ⟨(), hx⟩)






end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.FixedApertureBentExit.exists_startingLandingPlacement_bounded_with_padded_budget_p2mProof_2173d053d951 := @ContinuousRectangleTilings.FixedApertureBentExit.exists_startingLandingPlacement_bounded_with_padded_budget_p2mProof_2173d053d951
