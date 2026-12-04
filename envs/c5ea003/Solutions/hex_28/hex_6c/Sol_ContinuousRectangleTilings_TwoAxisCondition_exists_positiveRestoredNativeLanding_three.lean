-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRestoredNativeLanding_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:18:32.077121+00:00
-- url     : https://prove2.me/submissions/85a06ac1-a7ff-4585-b082-5298fa4007c4

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_83.hex_73.Def_RectangleTilingsEmittingSubwindow
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_62.hex_c0.Def_RectangleTilingsNetworkOpenCornerExterior
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Theorems.hex_95.hex_68.Thm_ContinuousRectangleTilings_ExteriorFatChart_attach_corridorSleeves
import Theorems.hex_9d.hex_00.Thm_ContinuousRectangleTilings_nativeExitArm_roof_mem_landingExterior
import Theorems.hex_2d.hex_81.Thm_ContinuousRectangleTilings_OpenCornerExteriorMode_nativeObstacle_eq_terminals_union_arms
import Theorems.hex_ed.hex_8e.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveProjectedWindowOutlet_three
import Theorems.hex_36.hex_1d.Thm_ContinuousRectangleTilings_ExteriorFatChart_cell_with_wide_free_window_overlap
import Theorems.hex_f7.hex_63.Thm_ContinuousRectangleTilings_bentTrackChartLevels_extended_withRaw_gap
import Theorems.hex_59.hex_f0.Thm_ContinuousRectangleTilings_nativeLandingRooms_exterior_connected
import Theorems.hex_32.hex_c1.Thm_ContinuousRectangleTilings_exists_wideMarkedExteriorGrid_with_cells
import Theorems.hex_d8.hex_2b.Thm_ContinuousRectangleTilings_localOpenCornerExitExterior_connected
import Theorems.hex_4e.hex_95.Thm_ContinuousRectangleTilings_HalfOpenLatticeBox_prismObstacle_complement_connected
import Theorems.hex_a8.hex_bf.Thm_ContinuousRectangleTilings_StackedPhysicalExit_exists_bentTrack_detourEnvelope
import Theorems.hex_97.hex_0b.Thm_ContinuousRectangleTilings_FixedApertureBentExit_trackPlane_classification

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

/-! Fixed transverse F/G apertures with independent longitudinal escape budgets. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton





/-- The two fixed native slots have room between their whole vertical
intervals. Extending the tracks through any number of horizontal bends
within these intervals preserves this separation. -/
theorem fixedAperture_nativeVerticalBands_separated (T fat qF qG : ℕ)
    (hF : qF < openCornerNativeOffset T fat 0 2 + 4 * T)
    (hG : openCornerNativeOffset T fat 1 2 ≤ qG) :
    qF + 3 * T + fat ≤ qG := by
  have h₁ : openCornerNativeOffset T fat 0 2 = fat := by rfl
  have h₂ : openCornerNativeOffset T fat 1 2 = fat + (7 * T + fat) := by rfl
  omega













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









namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T fat minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T fat minSpan turnMargin extra F f L s axis cut)





end FixedApertureBentExit



end ContinuousRectangleTilings

end

/-! Detours around a planar track confined to a vertical band. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings







/-- A prismatic track can be removed with detours inside its envelope.
A literal attachment to a previously removed room is allowed through
the condition on touching sites outside the envelope. -/
theorem HalfOpenLatticeBox.ambient_sdiff_prismObstacle_connected
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) (H : Set (Site 3))
    (hInvariant : ∀ x z, Function.update x i z ∈ H ↔ x ∈ H)
    (hLo : B.lower i < lo) (hHi : hi < B.upper i) (hBand : lo ≤ hi)
    (w : Site 3) (hw : w ∈ B.cells) (hVacant : w ∉ H)
    (ambient : Set (Site 3)) (hAmbient : RegionPathConnected WireGridAdjacent ambient) :
    let O := {x : Site 3 | x ∈ H ∧ lo ≤ x i ∧ x i < hi}
    B.cells \ O ⊆ ambient →
    (∀ x ∈ ambient \ O, ∀ y ∈ O ∩ ambient, WireGridAdjacent x y → x ∈ B.cells) →
    RegionPathConnected WireGridAdjacent (ambient \ O) := by
  intro O hCollar hTouch
  apply regionPathConnected_sdiff_of_collar (fun _ _ h => h.symm) hAmbient
    (B.prismObstacle_complement_connected i lo hi H hInvariant hLo hHi hBand w hw hVacant)
    ⟨w, hw, fun h => hVacant h.1⟩
    (fun _ h => ⟨hCollar h, h.2⟩)
  intro x y hx hy hY hxy
  exact ⟨hTouch x hx y ⟨hY, hy⟩ hxy, hx.2⟩

/-- Membership in a union of boxes in the same normal band separates
into membership in a planar cross section and the actual normal interval. -/
theorem prismUnion_exact {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (i : Fin 3) (lo hi : ℤ)
    (hBand : ∀ t ∈ S, (B t).lower i = lo ∧ (B t).upper i = hi) :
    let H := {x : Site 3 | ∃ t ∈ S, ∀ j ≠ i, (B t).lower j ≤ x j ∧ x j < (B t).upper j}
    (∀ x z, Function.update x i z ∈ H ↔ x ∈ H) ∧
      (∀ x, x ∈ S.biUnion (fun t => (B t).finsetCells) ↔ x ∈ H ∧ lo ≤ x i ∧ x i < hi) := by
  intro H
  refine ⟨?_, ?_⟩
  · intro x z
    change (∃ t ∈ S, ∀ j ≠ i, (B t).lower j ≤ Function.update x i z j ∧
      Function.update x i z j < (B t).upper j) ↔
      (∃ t ∈ S, ∀ j ≠ i, (B t).lower j ≤ x j ∧ x j < (B t).upper j)
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, fun j hj => by simpa only [Function.update_of_ne hj] using hx j hj⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, fun j hj => by simpa only [Function.update_of_ne hj] using hx j hj⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp hx
      have hb := ((B t).mem_finsetCells_iff x).mp h
      exact ⟨⟨t, ht, fun j _ => hb j⟩, by simpa only [(hBand t ht).1, (hBand t ht).2] using hb i⟩
    · rintro ⟨⟨t, ht, hx⟩, hz⟩
      refine Finset.mem_biUnion.mpr ⟨t, ht, ((B t).mem_finsetCells_iff x).mpr (fun j => ?_)⟩
      by_cases hj : j = i
      · subst j
        simpa only [(hBand t ht).1, (hBand t ht).2] using hz
      · exact hx j hj

/-- With a unit gap on all other faces, a neighbor outside the
envelope can only cross the literal attached face. -/
theorem HalfOpenLatticeBox.neighbour_mem_or_attachedFace
    (B : HalfOpenLatticeBox 3) (axis : Fin 3) (upperFace : Bool) (O : Set (Site 3))
    (hNested : O ⊆ B.cells)
    (hLower : ∀ y ∈ O, ∀ j, (j ≠ axis ∨ upperFace = true) → B.lower j < y j)
    (hUpper : ∀ y ∈ O, ∀ j, (j ≠ axis ∨ upperFace = false) → y j + 1 < B.upper j)
    {x y : Site 3} (hy : y ∈ O) (hxy : WireGridAdjacent x y) :
    x ∈ B.cells ∨ ((if upperFace then x axis = B.upper axis else x axis + 1 = B.lower axis) ∧
      ∀ j ≠ axis, x j = y j) := by
  obtain ⟨i, hStep, hEq⟩ := hxy
  have hY := hNested hy
  by_cases hx : x ∈ B.cells
  · exact Or.inl hx
  · have hFail : ¬ (B.lower i ≤ x i ∧ x i < B.upper i) := by
      intro hi
      apply hx
      intro j
      by_cases hj : j = i
      · subst j; exact hi
      · rw [hEq j hj]
        exact hY j
    have hi : i = axis := by
      by_contra hn
      have hl := hLower y hy i (Or.inl hn)
      have hu := hUpper y hy i (Or.inl hn)
      rcases hStep with h | h <;> exact hFail ⟨by omega, by omega⟩
    subst i
    refine Or.inr ⟨?_, hEq⟩
    have hyA := hY axis
    cases upperFace
    · have hU := hUpper y hy axis (Or.inr rfl)
      simp only [Bool.false_eq_true, if_false]
      rcases hStep with h | h <;> omega
    · have hL := hLower y hy axis (Or.inr rfl)
      simp only [if_true]
      rcases hStep with h | h <;> omega

end ContinuousRectangleTilings

end

/-! Literal paths around staggered two-segment native exit tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

theorem StackedPhysicalExit.bentTrack_is_prism {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hAxis : (2 : Fin 3) ≠ axis) (hJ : (2 : Fin 3) ≠ j)
    (hQ : q 2 = E.site 2) :
    ∃ H : Set (Site 3),
      (∀ x z, Function.update x 2 z ∈ H ↔ x ∈ H) ∧
      (∀ x, x ∈ E.bentTrackCells q j ↔ x ∈ H ∧
        (placedGridRoom T E.site).lower 2 ≤ x 2 ∧ x 2 < (placedGridRoom T E.site).upper 2) := by
  classical
  let boxes : Fin 4 → HalfOpenLatticeBox 3 :=
    ![E.outerLink, placedGridRoom T E.site, placedGridBend T E.site q j (s j) false, placedGridRoom T q]
  let U := Finset.univ.biUnion (fun k => (boxes k).finsetCells)
  have hWindow (k : Fin 4) :
      (boxes k).lower 2 = (placedGridRoom T E.site).lower 2 ∧
      (boxes k).upper 2 = (placedGridRoom T E.site).upper 2 := by
    obtain ⟨hLo, hHi, _, _⟩ := E.profile.transverse 2 hAxis
    fin_cases k
    · exact ⟨hLo.symm, hHi.symm⟩
    · exact ⟨rfl, rfl⟩
    · simp [boxes, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hJ]
    · simp [boxes, placedGridRoom, hQ]
  let H := {x : Site 3 | ∃ t ∈ (Finset.univ : Finset (Fin 4)), ∀ k ≠ (2 : Fin 3),
    (boxes t).lower k ≤ x k ∧ x k < (boxes t).upper k}
  obtain ⟨hInv, hU⟩ := prismUnion_exact (Finset.univ : Finset (Fin 4)) boxes 2
    ((placedGridRoom T E.site).lower 2) ((placedGridRoom T E.site).upper 2) (fun k _ => hWindow k)
  refine ⟨H, hInv, fun x => ?_⟩
  have hEq : U = E.bentTrackCells q j := by
    ext u
    simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, StackedPhysicalExit.bentTrackCells,
      Finset.mem_union]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact Or.inl (Or.inl (Or.inl hk))
      · exact Or.inl (Or.inl (Or.inr hk))
      · exact Or.inl (Or.inr hk)
      · exact Or.inr hk
    · rintro (((hx | hx) | hx) | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
      · exact ⟨2, hx⟩
      · exact ⟨3, hx⟩
  rw [← hEq]
  exact hU x

/-- Remove one physical bent track. The literal obstacle touches its
local enclosure on its native face only. That face's incident sites
are already unavailable, such as when the native node was removed. -/
theorem StackedPhysicalExit.ambient_sdiff_bentTrack_connected {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hJ : (2 : Fin 3) ≠ j) (hAxis : (2 : Fin 3) ≠ axis)
    (hJA : j ≠ axis) (hQ : q 2 = E.site 2) (hT : 0 < T)
    (B : HalfOpenLatticeBox 3) (hPositive : ∀ k, B.lower k < B.upper k)
    (ambient : Set (Site 3)) (hAmbient : RegionPathConnected WireGridAdjacent ambient) :
    let O := (E.bentTrackCells q j : Set (Site 3))
    let lower := (placedGridRoom T E.site).lower 2
    let upper := (placedGridRoom T E.site).upper 2
    O ⊆ B.cells →
    B.lower 2 < lower → upper < B.upper 2 →
    (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = true) → B.lower k < y k) →
    (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = false) → y k + 1 < B.upper k) →
    (B.cells \ O ⊆ ambient) →
    (∀ x y, y ∈ O → (if s axis then x axis = B.upper axis else x axis + 1 = B.lower axis) →
      (∀ k ≠ axis, x k = y k) → WireGridAdjacent x y → x ∉ ambient) →
    RegionPathConnected WireGridAdjacent (ambient \ O) := by
  intro O lower upper hNested hLo hHi hLower hUpper hCollar hTouch
  obtain ⟨H, hInv, hPrism⟩ := E.bentTrack_is_prism q j hAxis hJ hQ
  let Z := {x : Site 3 | x ∈ H ∧ lower ≤ x 2 ∧ x 2 < upper}
  have he : O = Z := Set.ext hPrism
  have hBand : lower < upper := by
    have ht : (0 : ℤ) < T := Int.ofNat_lt.mpr hT
    dsimp [lower, upper, placedGridRoom]
    omega
  have hVacant : B.lower ∉ H := by
    intro h
    let x := Function.update B.lower 2 lower
    have hx : x ∈ Z := ⟨(hInv _ _).mpr h, by simp [x], by simpa [x] using hBand⟩
    have hgap := hLower x (he.symm ▸ hx) j (Or.inl hJA)
    simp [x, Function.update_of_ne hJ.symm] at hgap
  rw [he]
  apply B.ambient_sdiff_prismObstacle_connected 2 lower upper H hInv hLo hHi hBand.le
    B.lower (fun k => ⟨le_rfl, hPositive k⟩) hVacant ambient hAmbient
  · change B.cells \ Z ⊆ ambient
    rwa [← he]
  · intro x hx y hy hAdj
    have hY : y ∈ O := he.symm ▸ hy.1
    rcases B.neighbour_mem_or_attachedFace axis (s axis) O hNested hLower hUpper hY hAdj with
      hIn | ⟨hFace, hEq⟩
    · exact hIn
    · exact False.elim (hTouch x y hY hFace hEq hAdj hx.1)

/-- At the entrance slice of a bent exit, only the original straight
link is present. The turn room and both later pieces lie strictly
beyond that plane along the original normal. -/
theorem StackedPhysicalExit.mem_outerLink_of_bentTrack_near
    {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hj : axis ≠ j) (hAlign : q axis = E.site axis)
    (hSpan : 0 < E.span) {y : Site 3} (hy : y ∈ E.bentTrackCells q j)
    (hNear : openCornerCoordinate (openCornerAnchor F s) s y axis = openCornerReach f L axis) :
    y ∈ E.outerLink.finsetCells := by
  let R := placedGridRoom T E.site
  have hFirst (h : R.lower axis ≤ y axis ∧ y axis < R.upper axis) : False := by
    change (placedGridRoom T E.site).lower axis ≤ y axis ∧ y axis < (placedGridRoom T E.site).upper axis at h
    have hP := E.profile.end_face
    have hPositive : (0 : ℤ) < E.span := Int.ofNat_lt.mpr hSpan
    cases hs : s axis <;>
      simp [openCornerCoordinate, openCornerGridExitLink, openCornerBox, hs] at hP hNear <;> omega
  simp only [StackedPhysicalExit.bentTrackCells, Finset.mem_union] at hy
  rcases hy with ((hLink | hRoom) | hBend) | hFar
  · exact hLink
  · exact False.elim (hFirst ((R.mem_finsetCells_iff y).mp hRoom axis))
  · have hB := ((placedGridBend T E.site q j (s j) false).mem_finsetCells_iff y).mp hBend axis
    have hR : R.lower axis ≤ y axis ∧ y axis < R.upper axis := by
      simpa [R, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hB
    exact False.elim (hFirst hR)
  · have hR := ((placedGridRoom T q).mem_finsetCells_iff y).mp hFar axis
    exact False.elim (hFirst (by simpa [R, placedGridRoom, hAlign] using hR))

end ContinuousRectangleTilings

end

/-! A bent track ends at the literal native F/G cut, in either orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

private theorem nativeFace_mem (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ k, f k ≤ L k)
    (hf : ∀ k, 0 < f k) (axis : Fin 3) (hAxis : mode.hasExit axis)
    {u : Site 3} (hcut : openCornerCoordinate a s u axis = (openCornerReach f L axis : ℤ) - 1)
    (hWindow : ∀ j ≠ axis, 0 ≤ openCornerCoordinate a s u j ∧ openCornerCoordinate a s u j < (f j : ℤ)) :
    u ∈ mode.nativeObstacle a s f L := by
  have hF (h : axis = 0) : u ∈ (openCornerArenas a s f L).fArena.finsetCells := by
    subst axis
    have h1 := hWindow 1 (by decide)
    have h2 := hWindow 2 (by decide)
    have ha : (0 : ℤ) < L 0 := Int.ofNat_lt.mpr ((hf 0).trans_le (hL 0))
    simp [openCornerReach] at hcut
    simp [openCornerArenas, mem_openCornerRect]
    omega
  have hG (h : axis = 1) : u ∈ (openCornerArenas a s f L).gArm.finsetCells := by
    subst axis
    have h0 := hWindow 0 (by decide)
    have h2 := hWindow 2 (by decide)
    have ha : (0 : ℤ) < f 1 := Int.ofNat_lt.mpr (hf 1)
    simp [openCornerReach, Nat.cast_add] at hcut
    simp [openCornerArenas, mem_openCornerRect]
    omega
  have hGA (h : axis = 1) : u ∈ (openCornerArenas a s f L).gArena := by
    rw [← (openCornerArenas_partitions a s f L hL).gArena_split]
    exact Finset.mem_union_right _ (hG h)
  cases mode with
  | parked => exact (show False from hAxis).elim
  | ending => rw [OpenCornerExteriorMode.nativeObstacle_ending]; exact hF hAxis
  | startingParked =>
    rw [OpenCornerExteriorMode.nativeObstacle_startingParked a s f L hL]
    exact Finset.mem_union_right _ (hGA hAxis)
  | startAndEnd =>
    change u ∈ (OpenCornerExteriorMode.startAndEnd.nativeObstacle a s f L : Set (Site 3))
    rw [OpenCornerExteriorMode.nativeObstacle_both]
    rcases (show axis = 0 ∨ axis = 1 from hAxis) with he | he
    · exact Finset.mem_union_left _ (hF he)
    · exact Finset.mem_union_right _ (hGA he)

/-- The one exposed end of a native track is the exact original F/G
exit window. Every incident site beyond that end belongs to the
already removed native obstacle. -/
theorem StackedPhysicalExit.bentTrack_near_neighbor_mem_native
    {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hj : axis ≠ j) (hAlign : q axis = E.site axis) (hSpan : 0 < E.span)
    (mode : OpenCornerExteriorMode) (hAxis : mode.hasExit axis)
    (hL : ∀ k, f k ≤ L k) (hf : ∀ k, 0 < f k)
    (B : HalfOpenLatticeBox 3) (hFace : (if s axis then B.upper axis else B.lower axis) =
      physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis))
    {x y : Site 3} (hY : y ∈ E.bentTrackCells q j) (hyB : y ∈ B.cells)
    (hx : if s axis then x axis = B.upper axis else x axis + 1 = B.lower axis)
    (hEq : ∀ k ≠ axis, x k = y k) (hAdj : WireGridAdjacent x y) :
    x ∈ mode.nativeObstacle (openCornerAnchor F s) s f L := by
  let a := openCornerAnchor F s
  have hNormal : (x axis + 1 = y axis) ∨ (y axis + 1 = x axis) := by
    obtain ⟨k, hStep, _⟩ := hAdj
    have hk : k = axis := by
      by_contra hn
      have hh := hEq k hn
      rcases hStep with h | h <;> omega
    subst k
    exact hStep
  have hYcut : openCornerCoordinate a s y axis = (openCornerReach f L axis : ℤ) ∧
      openCornerCoordinate a s x axis = (openCornerReach f L axis : ℤ) - 1 := by
    have hB := hyB axis
    cases hs : s axis <;> simp [openCornerCoordinate, physicalChartCut, a, hs] at hFace hx ⊢ <;>
      rcases hNormal with h | h <;> omega
  obtain ⟨hy, hx⟩ := hYcut
  have hLink := E.mem_outerLink_of_bentTrack_near q j hj hAlign hSpan hY hy
  apply nativeFace_mem mode a s f L hL hf axis hAxis hx
  intro k hk
  have hv := (mem_openCornerBox _ _ _ _ _).mp hLink k
  have heq : openCornerCoordinate a s x k = openCornerCoordinate a s y k := by
    simp [openCornerCoordinate, hEq k hk]
  have hT : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
  have hq : (0 : ℤ) ≤ E.offset k := Int.natCast_nonneg _
  have hFit : (E.offset k : ℤ) + 3 * (T : ℤ) ≤ (f k : ℤ) := by exact_mod_cast E.transverse k hk
  rw [heq]
  simp only [if_neg hk, hT] at hv
  exact ⟨hq.trans hv.1, hv.2.trans_le hFit⟩

/-- For the actual native F/G obstacle the end-neighbor condition
follows from literal entrance alignment. -/
theorem StackedPhysicalExit.ambient_sdiff_attachedBentTrack_connected
    {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hJ : (2 : Fin 3) ≠ j) (hJA : j ≠ axis)
    (hAlign : ∀ k ≠ j, q k = E.site k) (hSpan : 0 < E.span) (hT : 0 < T)
    (mode : OpenCornerExteriorMode) (hAxis : mode.hasExit axis)
    (hL : ∀ k, f k ≤ L k) (hf : ∀ k, 0 < f k)
    (B : HalfOpenLatticeBox 3) (hPositive : ∀ k, B.lower k < B.upper k)
    (hFace : (if s axis then B.upper axis else B.lower axis) =
      physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis))
    (ambient : Set (Site 3)) (hAmbient : RegionPathConnected WireGridAdjacent ambient)
    (hMissing : Disjoint ambient (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3))) :
    let O := (E.bentTrackCells q j : Set (Site 3))
    O ⊆ B.cells →
    B.lower 2 < (placedGridRoom T E.site).lower 2 →
    (placedGridRoom T E.site).upper 2 < B.upper 2 →
    (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = true) → B.lower k < y k) →
    (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = false) → y k + 1 < B.upper k) →
    (B.cells \ O ⊆ ambient) →
    RegionPathConnected WireGridAdjacent (ambient \ O) := by
  intro O hNested hLo hHi hLower hUpper hCollar
  have hA : (2 : Fin 3) ≠ axis := (OpenCornerExteriorMode.hasExit_ne_vertical hAxis).symm
  apply E.ambient_sdiff_bentTrack_connected q j hJ hA hJA (hAlign 2 hJ) hT B hPositive ambient hAmbient
    hNested hLo hHi hLower hUpper hCollar
  intro x y hy hx hEq hAdj hxA
  apply Set.disjoint_left.mp hMissing hxA
  exact E.bentTrack_near_neighbor_mem_native q j hJA.symm (hAlign axis hJA.symm) hSpan
    mode hAxis hL hf B hFace hy (hNested hy) hx hEq hAdj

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



/-- If each actual physical track's envelope lies in the enclosing
chart and the envelopes are disjoint, the connected mixed native
exterior remains connected after removing every bent track. -/
theorem localOpenCorner_bentTrackExterior_connected
    {I : Type} [Fintype I] (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3)
    (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (T minSpan extra : ℕ)
    (lo hi : Site 3) (hT : 0 < T) (hSpan : 0 < minSpan)
    (hL : ∀ j, f j ≤ L j) (hf : ∀ j, 0 < f j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (axis : I → Fin 3) (hAxis : ∀ t, mode.hasExit (axis t))
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3)
    (hFar : ∀ t j, j ≠ openCornerTurnAxis (axis t) → far t j = (E t).site j)
    (B : I → HalfOpenLatticeBox 3)
    (hPos : ∀ t k, (B t).lower k < (B t).upper k)
    (hFaces : ∀ t, (if s (axis t) then (B t).upper (axis t) else (B t).lower (axis t)) =
      physicalChartCut (openCornerAnchor F s) s (axis t) (openCornerReach f L (axis t)))
    (hLows : ∀ t, (B t).lower 2 < (placedGridRoom T (E t).site).lower 2)
    (hHighs : ∀ t, (placedGridRoom T (E t).site).upper 2 < (B t).upper 2)
    (hSep : Pairwise (fun a b => Disjoint (B a).cells (B b).cells)) :
    let A := openCornerBox (openCornerAnchor F s) s lo hi
    let obs (t : I) := ((E t).bentTrackCells (far t) (openCornerTurnAxis (axis t)) : Set (Site 3))
    (∀ t, (B t).cells ⊆ A.cells) →
    (∀ t, obs t ⊆ (B t).cells) →
    (∀ t y, y ∈ obs t → ∀ k, (k ≠ axis t ∨ s (axis t) = true) → (B t).lower k < y k) →
    (∀ t y, y ∈ obs t → ∀ k, (k ≠ axis t ∨ s (axis t) = false) → y k + 1 < (B t).upper k) →
    RegionPathConnected WireGridAdjacent
      (A.cells \ ((mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ obs t})) := by
  classical
  intro A obs hBox hTrack hNear hFarMargin
  let N := (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3))
  let ambient := A.cells \ N
  have hAmbient : RegionPathConnected WireGridAdjacent ambient := by
    have h := localOpenCornerExitExterior_connected mode (openCornerAnchor F s) s f L T 1 lo hi
      ∅ (fun _ _ => 0) hL hf (by decide) (by omega) hLo hHi (by simp) (by simp)
    simpa [ambient, N, A] using h
  have hNode (t : I) : Disjoint (B t).cells N :=
    bentTrackEnvelope_disjoint_native mode (openCornerAnchor F s) s f L hL (axis t) (B t) (hFaces t)
  have build (J : Finset I) :
      RegionPathConnected WireGridAdjacent (ambient \ {x | ∃ t ∈ J, x ∈ obs t}) := by
    induction J using Finset.induction_on with
    | empty => simpa using hAmbient
    | @insert t J ht ih =>
      let previous := ambient \ {x | ∃ u ∈ J, x ∈ obs u}
      have hMiss : Disjoint previous N := by
        apply Set.disjoint_left.mpr
        exact fun _ hx hn => hx.1.2 hn
      have hx : previous \ obs t = ambient \ {x | ∃ u ∈ insert t J, x ∈ obs u} := by
        ext x
        simp only [previous, Set.mem_diff, Set.mem_setOf_eq, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hx, hJ⟩, ht'⟩
          refine ⟨hx, ?_⟩
          rintro ⟨u, rfl | hu, hw⟩
          · exact ht' hw
          · exact hJ ⟨u, hu, hw⟩
        · rintro ⟨hx, hn⟩
          exact ⟨⟨hx, fun ⟨u, hu, h⟩ => hn ⟨u, Or.inr hu, h⟩⟩, fun h => hn ⟨t, Or.inl rfl, h⟩⟩
      rw [← hx]
      apply (E t).ambient_sdiff_attachedBentTrack_connected (far t) (openCornerTurnAxis (axis t))
        (openCornerTurnAxis_ne_vertical _).symm (openCornerTurnAxis_ne _) (hFar t)
        (hSpan.trans_le (E t).span_min) hT mode (hAxis t) hL hf (B t) (hPos t) (hFaces t)
        previous ih hMiss (hTrack t) (hLows t) (hHighs t) (hNear t) (hFarMargin t)
      intro x hx
      refine ⟨⟨hBox t hx.1, fun h => Set.disjoint_left.mp (hNode t) hx.1 h⟩, ?_⟩
      rintro ⟨u, hu, hw⟩
      have htu : t ≠ u := by
        intro he
        subst u
        exact ht hu
      exact Set.disjoint_left.mp (hSep htu) hx.1 (hTrack u hw)
  have hFinal : (ambient \ {x | ∃ t ∈ (Finset.univ : Finset I), x ∈ obs t}) =
      A.cells \ (N ∪ {x | ∃ t, x ∈ obs t}) := by
    ext x
    simp only [ambient, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, Finset.mem_univ, true_and]
    tauto
  exact hFinal ▸ build Finset.univ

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

/-! Native levels and mesh levels remain separated inside one exceptional chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton





















namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T pad minSpan turnMargin extra F f L s axis cut)



end FixedApertureBentExit



/-- The same clearance budgets place both actual mesh rooms a unit
inside the parent chart and preserve the literal entrance plane. -/
theorem FixedApertureBentExit.detourEnvelope_budget {I : Type*} [Fintype I]
    {banned : Fin 3 → Finset ℤ} {T pad minSpan turnMargin extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit I banned T pad minSpan turnMargin extra F f L s axis cut)
    (lo hi : Site 3) (fat : ℕ) (hg : 0 < fat) (hPad : fat ≤ pad)
    (hLo : ∀ j, lo j ≤ 0) (hL : ∀ j, f j ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hSpan : fat ≤ X.native.span)
    (hSpanFit : (openCornerReach f L axis : ℤ) + X.native.span + 3 * (T : ℤ) + fat ≤ hi axis)
    (hTurnLo : let j := openCornerTurnAxis axis
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut + X.turn)
    (hTurnHi : let j := openCornerTurnAxis axis
      cut + X.turn + 3 * (T : ℤ) + fat ≤ hi j) :
    let A := openCornerBox (openCornerAnchor F s) s lo hi
    let p := physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis)
    (A.lower axis ≤ p ∧ p ≤ A.upper axis) ∧
      ∀ site : Site 3, site = X.native.site ∨ site = X.far → ∀ k,
        A.lower k + 1 ≤ (placedGridRoom T site).lower k ∧
        (placedGridRoom T site).upper k + 1 ≤ A.upper k := by
  intro A p
  have hPos : (0 : ℤ) < fat := Int.ofNat_lt.mpr hg
  have hF (k : Fin 3) : (f k : ℤ) ≤ openCornerReach f L k := by
    have h := hL k
    fin_cases k <;> simp [openCornerReach] at h ⊢
    all_goals omega
  have hRange (k : Fin 3) (z : ℤ) (h : nativeMeshWindow hi f L fat k z) :
      lo k + 1 ≤ z ∧ z + 1 ≤ hi k := by
    have hl := hLo k
    have hu := hHi k
    have hf := hF k
    have hn : (0 : ℤ) ≤ openCornerReach f L k := Int.natCast_nonneg _
    rcases h with h | h <;> omega
  constructor
  · have hl := hLo axis
    have hu := hHi axis
    have hn : (0 : ℤ) ≤ openCornerReach f L axis := Int.natCast_nonneg _
    cases hs : s axis <;> simp [A, p, openCornerBox, physicalChartCut, hs] <;> omega
  · intro site hSite k
    obtain ⟨hl, hu⟩ := (X.trackPlane_classification lo hi fat hPad hSpan hSpanFit hTurnLo hTurnHi).2 site hSite k
    have hp := hRange k _ hl
    have hq := hRange k _ hu
    cases hs : s k <;> simp [A, openCornerBox, pullPlane, hs] at hp hq ⊢ <;> omega

/-- Staggered apertures give room for the unit collars in physical z. -/
theorem fixedApertureBentExit_vertical_separated {I : Type*} [Fintype I]
    {banned : Fin 3 → Finset ℤ} {T pad minSpan turnMargin extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {d₀ d₁ : Fin 3} {c₀ c₁ : ℤ}
    (X : FixedApertureBentExit I banned T pad minSpan turnMargin extra F f L s d₀ c₀)
    (Y : FixedApertureBentExit I banned T pad minSpan turnMargin extra F f L s d₁ c₁)
    (h₀ : d₀ = 0) (h₁ : d₁ = 1) (hp : 2 ≤ pad) :
    (placedGridRoom T X.native.site).upper 2 + 2 ≤ (placedGridRoom T Y.native.site).lower 2 ∨
      (placedGridRoom T Y.native.site).upper 2 + 2 ≤ (placedGridRoom T X.native.site).lower 2 := by
  have hA : (2 : Fin 3) ≠ d₀ := by rw [h₀]; decide
  have hB : (2 : Fin 3) ≠ d₁ := by rw [h₁]; decide
  have hF : X.native.offset 2 < openCornerNativeOffset T pad 0 2 + 4 * T := by
    simpa only [h₀] using (X.transverse 2 hA).2.1
  have hG : openCornerNativeOffset T pad 1 2 ≤ Y.native.offset 2 := by
    simpa only [h₁] using (Y.transverse 2 hB).1
  have hSep : (X.native.offset 2 : ℤ) + 3 * (T : ℤ) + (pad : ℤ) ≤ Y.native.offset 2 := by
    exact_mod_cast fixedAperture_nativeVerticalBands_separated T pad _ _ hF hG
  have hPad : (2 : ℤ) ≤ pad := Int.ofNat_le.mpr hp
  have hW : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
  obtain ⟨l₀, u₀, _, _⟩ := X.native.profile.transverse 2 hA
  obtain ⟨l₁, u₁, _, _⟩ := Y.native.profile.transverse 2 hB
  cases hs : s 2
  · left
    simp [openCornerGridExitLink, openCornerBox, hs, hA, hB, hW] at u₀ l₁
    omega
  · right
    simp [openCornerGridExitLink, openCornerBox, hs, hA, hB, hW] at l₀ u₁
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

/-! Literal terminals and returned sleeves in the native F/G arena. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

open OpenCornerExteriorMode





/-- Disjointness of the actual F and G arms is inherited from their
literal open-corner arenas. -/
theorem nativeExitArms_disjoint (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) {i j : Fin 3} (hi : i ≠ 2) (hj : j ≠ 2) (hne : i ≠ j) :
    Disjoint (nativeExitArm a s f L i).finsetCells (nativeExitArm a s f L j).finsetCells := by
  let A := openCornerArenas a s f L
  have p := openCornerArenas_partitions a s f L hL
  have hF : A.fArm.finsetCells ⊆ A.fArena.finsetCells := p.fArena_split ▸ Finset.subset_union_right
  have hG : A.gArm.finsetCells ⊆ A.gArena := p.gArena_split ▸ Finset.subset_union_right
  have h := p.arenas_disjoint.mono hF hG
  have hKind (k : Fin 3) (hk : k ≠ 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp_all
  rcases hKind i hi with rfl | rfl <;> rcases hKind j hj with rfl | rfl
  · exact (hne rfl).elim
  · rw [nativeExitArm_zero, nativeExitArm_one]
    exact h
  · rw [nativeExitArm_zero, nativeExitArm_one]
    exact h.symm
  · exact (hne rfl).elim



end ContinuousRectangleTilings

end

/-! An actual emitting subbox from a native/coarse transverse overlap. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





theorem emittingSubwindow_tangent (native receiver : HalfOpenLatticeBox 3) (axis : Fin 3)
    (j : Fin 3) (hj : j ≠ axis) :
    (emittingSubwindow native receiver axis).upper j - (emittingSubwindow native receiver axis).lower j =
      min (native.upper j) (receiver.upper j) - max (native.lower j) (receiver.lower j) := by
  simp only [emittingSubwindow, if_neg hj]

theorem emittingSubwindow_nested (native receiver : HalfOpenLatticeBox 3) (axis : Fin 3)
    (hNormal : native.lower axis ≤ native.upper axis)
    (hOverlap : ∀ j ≠ axis, 0 ≤ min (native.upper j) (receiver.upper j) -
      max (native.lower j) (receiver.lower j)) :
    (emittingSubwindow native receiver axis).IsNestedIn native ∧
    ∀ j ≠ axis, receiver.lower j ≤ (emittingSubwindow native receiver axis).lower j ∧
      (emittingSubwindow native receiver axis).upper j ≤ receiver.upper j := by
  constructor
  · intro j
    by_cases hj : j = axis
    · subst j
      simp only [emittingSubwindow, if_true]
      exact ⟨le_rfl, hNormal, le_rfl⟩
    · simp only [emittingSubwindow, if_neg hj]
      exact ⟨le_max_left _ _, sub_nonneg.mp (hOverlap j hj), min_le_left _ _⟩
  · intro j hj
    simp only [emittingSubwindow, if_neg hj]
    exact ⟨le_max_right _ _, min_le_right _ _⟩

/-- Choose a genuine emitting subbox after the late coarse receiver is
known. Its required tangential width is independent of native fatness. -/
theorem ExteriorFatChart.exists_emittingSubwindow {fat : ℕ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (needed : ℕ) (R window receiver : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (hFat : 0 < fat)
    (hInside : region ⊆ R.finsetCells) (hWindowNest : window.IsNestedIn R)
    (hWindowPos : ∀ j, window.lower j < window.upper j)
    (hWindowFace : if reflected then window.lower axis = R.lower axis else window.upper axis = R.upper axis)
    (hWindow : ∀ j ≠ axis, ((A.count * needed : ℕ) : ℤ) <
      min (window.upper j) (receiver.upper j) - max (window.lower j) (receiver.lower j))
    (hFree : ∀ x ∈ window.finsetCells, (if reflected then x axis = R.lower axis
      else x axis + 1 = R.upper axis) → x ∈ region) :
    ∃ (v : Fin A.count) (S : HalfOpenLatticeBox 3),
      S.IsNestedIn (A.cell v) ∧
      (if reflected then S.lower axis = R.lower axis else S.upper axis = R.upper axis) ∧
      S.upper axis - S.lower axis = (A.cell v).upper axis - (A.cell v).lower axis ∧
      (∀ j ≠ axis, (needed : ℤ) ≤ S.upper j - S.lower j) ∧
      ∀ j ≠ axis, receiver.lower j ≤ S.lower j ∧ S.upper j ≤ receiver.upper j := by
  obtain ⟨v, hFace, hOverlap⟩ := A.cell_with_wide_free_window_overlap needed R window receiver axis reflected
    hFat hInside hWindowNest hWindowPos hWindowFace hWindow hFree
  have hOrd : (A.cell v).lower axis ≤ (A.cell v).upper axis := by
    have hh := A.width v axis
    have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    omega
  have hOverlap0 (j : Fin 3) (hj : j ≠ axis) : 0 ≤
      min ((A.cell v).upper j) (receiver.upper j) - max ((A.cell v).lower j) (receiver.lower j) :=
    (Int.natCast_nonneg needed).trans (hOverlap j hj)
  let S := emittingSubwindow (A.cell v) receiver axis
  obtain ⟨hNested, hTangent⟩ := emittingSubwindow_nested (A.cell v) receiver axis hOrd hOverlap0
  refine ⟨v, S, hNested, ?_, ?_, ?_, hTangent⟩
  · simpa only [S, emittingSubwindow, if_true] using hFace
  · simp [S, emittingSubwindow]
  · intro j hj
    simpa only [S, emittingSubwindow_tangent _ _ _ j hj] using hOverlap j hj

end ContinuousRectangleTilings

end

/-! Discover a wide emitting source after the actual coarse receiver is known. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings



/-- The native chart has fixed early fatness and count. The late coarse
window supplies enough transverse overlap to discover an emitting
subbox, rather than assuming that a previously chosen outlet fits. -/
theorem TwoAxisCondition.exists_positiveProjectedOverlapOutlet_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {U : Finset (Site 3)} (R : HalfOpenLatticeBox 3) (A : ExteriorFatChart fat U)
        (freeWindow receiver : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool),
      A.count ≤ N → U ⊆ R.finsetCells → freeWindow.IsNestedIn R →
      (∀ j, freeWindow.lower j < freeWindow.upper j) →
      (if reflected then freeWindow.lower i = R.lower i else freeWindow.upper i = R.upper i) →
      (∀ x ∈ freeWindow.finsetCells, (if reflected then x i = R.lower i else x i + 1 = R.upper i) → x ∈ U) →
      (∀ v, (if reflected then (A.cell v).lower i = R.lower i else (A.cell v).upper i = R.upper i) →
        ((a * M + gap : ℕ) : ℤ) ≤ (A.cell v).upper i - (A.cell v).lower i) →
      (∀ j ≠ i, (((A.count * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
        min (freeWindow.upper j) (receiver.upper j) - max (freeWindow.lower j) (receiver.lower j)) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        (∀ j ≠ i, receiver.lower j ≤ X.frame.frame.box.lower j ∧
          X.frame.frame.box.upper j ≤ receiver.upper j) ∧
        FiniteRegionTiling P (U ∪ X.output) ∧ finiteRegionCharge P X.output = -finiteRegionCharge P U := by
  obtain ⟨D, hD, outlet⟩ := hP.exists_positiveProjectedWindowOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, outlet⟩ := outlet M hM hDM
  refine ⟨minimum, hMin, fun a hMinA haM N => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, outlet⟩ := outlet a hMinA haM N
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hGap hHeight U R A freeWindow receiver i reflected hN hSub hFreeNest hFreePos hFreeFace
    hFree hNormalRoom hOverlap
  obtain ⟨v, S, hNested, hFace, hNormalWidth, hWidth, hTangent⟩ :=
    A.exists_emittingSubwindow (projectedOutletWindowWidth M a K gap) R freeWindow receiver i reflected
      hFat hSub hFreeNest hFreePos hFreeFace hOverlap hFree
  have hCellPos (j : Fin 3) : (A.cell v).lower j < (A.cell v).upper j := by
    have hh := A.width v j
    have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    omega
  have hCellR : (A.cell v).IsNestedIn R := by
    intro j
    have hh := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hCellPos ((A.cell_subset v).trans hSub) j
    exact ⟨hh.1, (hCellPos j).le, hh.2⟩
  have hHostFace : if reflected then (A.cell v).lower i = R.lower i
      else (A.cell v).upper i = R.upper i := by
    have hn := hNested i
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> omega
  have hDepth : ((a * M + gap : ℕ) : ℤ) ≤ S.upper i - S.lower i := by
    rw [hNormalWidth]
    exact hNormalRoom v hHostFace
  obtain ⟨X, hSource, hAxis, hReflected, hHeightX, hFrame, hPositive, hCharge⟩ :=
    outlet gap height hGap hHeight R A v S i reflected hN hSub hCellR hNested hFace hDepth
      (fun j hj => by
        simpa only [projectedOutletWindowWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          using hWidth j hj)
  exact ⟨X, hAxis, hReflected, hHeightX, fun j hj =>
    ⟨(hTangent j hj).1.trans (hFrame j hj).1, (hFrame j hj).2.trans (hTangent j hj).2⟩,
    hPositive, hCharge⟩

end ContinuousRectangleTilings

end

/-! Positive native handoff with the upright core deliveries left open. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Recover the actual connected unextended chart and the contained
far rooms using the literal native placement budgets. -/
theorem fixedAperture_connectedNativeChart {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (fat : ℕ) (hT : 0 < T) (hMin : 0 < minSpan)
    (hFat : 0 < fat) (hPad : fat ≤ pad) (hPad2 : 2 ≤ pad)
    (hAxis : ∀ t, mode.hasExit (axis t)) (hAxisInj : Function.Injective axis)
    (hLo : ∀ j, lo j ≤ 0) (hf : ∀ j, fat ≤ f j) (hL : ∀ j, f j ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hSpan : ∀ t, fat ≤ (X t).native.span)
    (hSpanFit : ∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t))
    (hTurnLo : ∀ t, let j := openCornerTurnAxis (axis t)
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn)
    (hTurnHi : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) + fat ≤ hi j) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    (∀ t, (placedGridRoom T (X t).far).IsNestedIn A) ∧
    RegionPathConnected WireGridAdjacent (A.cells \
      ((mode.nativeObstacle a s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))})) := by
  intro a A
  have hAxis' (t : I) : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical (hAxis t)
  have hHi' (j : Fin 3) : (openCornerReach f L j : ℤ) + 1 ≤ hi j := by
    have h := hHi j
    omega
  have hInside (t : I) := (X t).detourEnvelope_budget lo hi fat hFat hPad hLo hL hHi
    (hSpan t) (hSpanFit t) (hTurnLo t) (hTurnHi t)
  have hRoom (t : I) : (placedGridRoom T (X t).far).IsNestedIn A := by
    intro j
    have hb := (hInside t).2 _ (Or.inr rfl) j
    change A.lower j + 1 ≤ (placedGridRoom T (X t).far).lower j ∧
      (placedGridRoom T (X t).far).upper j + 1 ≤ A.upper j at hb
    have hw : (placedGridRoom T (X t).far).upper j - (placedGridRoom T (X t).far).lower j =
      3 * (T : ℤ) := by simp [placedGridRoom]
    have ht : (0 : ℤ) ≤ T := Int.natCast_nonneg _
    exact ⟨by omega, by omega, by omega⟩
  refine ⟨hRoom, ?_⟩
  have hVertical : Pairwise (fun t u : I =>
      (placedGridRoom T (X t).native.site).upper 2 + 2 ≤ (placedGridRoom T (X u).native.site).lower 2 ∨
      (placedGridRoom T (X u).native.site).upper 2 + 2 ≤ (placedGridRoom T (X t).native.site).lower 2) := by
    have kind (j : Fin 3) (hj : j ≠ 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
    intro t u htu
    rcases kind (axis t) (hAxis' t) with ht | ht <;>
      rcases kind (axis u) (hAxis' u) with hu | hu
    · exact False.elim (htu (hAxisInj (ht.trans hu.symm)))
    · exact fixedApertureBentExit_vertical_separated (X t) (X u) ht hu hPad2
    · exact (fixedApertureBentExit_vertical_separated (X u) (X t) hu ht hPad2).symm
    · exact False.elim (htu (hAxisInj (ht.trans hu.symm)))
  have make (t : I) := (X t).native.exists_bentTrack_detourEnvelope (X t).far (openCornerTurnAxis (axis t))
    (openCornerTurnAxis_ne_vertical _).symm (hAxis' t).symm (openCornerTurnAxis_ne _)
    (X t).same hT
  choose envelope hPos hFace hLowEq hHighEq hObs hLower hUpper hNest using make
  have hLow (t : I) : (envelope t).lower 2 < (placedGridRoom T (X t).native.site).lower 2 := by rw [hLowEq]; omega
  have hHigh (t : I) : (placedGridRoom T (X t).native.site).upper 2 < (envelope t).upper 2 := by rw [hHighEq]; omega
  have hSep : Pairwise (fun t u : I => Disjoint (envelope t).cells (envelope u).cells) := by
    intro t u htu
    apply Set.disjoint_left.mpr
    intro x ht hu
    have h₁ := ht 2
    have h₂ := hu 2
    rw [hLowEq, hHighEq] at h₁ h₂
    rcases hVertical htu with h | h <;> omega
  exact localOpenCorner_bentTrackExterior_connected mode F s f L T minSpan extra lo hi hT hMin
    hL (fun j => hFat.trans_le (hf j)) hLo hHi' axis hAxis (fun t => (X t).native)
    (fun t => (X t).far) (fun t => (X t).same) envelope hPos hFace hLow hHigh hSep
    (fun t => hNest t A ((hInside t).2 _ (Or.inl rfl)) ((hInside t).2 _ (Or.inr rfl))
      (hInside t).1.1 (hInside t).1.2) hObs hLower hUpper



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

/-- Build all cells of the widened native chart from the literal
endpoint grid. Its bound is independent of all delivery lengths and
landing widths. The marked cell is on the actual outbound face. -/
theorem exists_nativeLanding_fatChart_with_cells {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (cut : ℤ) (fat : ℕ) (room : Fin 3 → ℕ)
    (hFat : 0 < fat) (hCount : Fintype.card I ≤ 2) :
    let box := nativeLandingChartBoxes mode F A f L s axis E far wing cut
    let levels := bentTrackChartLevels A box
    let U := cohortCommonExterior A Finset.univ box
    let before := nativeBeforeLanding A (s 2) cut
    let N := (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t))}
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) →
    (∀ j x, x ∈ levels j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x) →
    (∀ t, if s 0 then A.lower 0 < (box t).lower 0 else (box t).upper 0 < A.upper 0) →
    (∀ j, A.lower j < A.upper j) → 0 < T →
    RegionPathConnected WireGridAdjacent (A.cells \ N) →
    (∀ x ∈ N, if s 2 then cut + 1 ≤ x 2 else x 2 + 1 < cut) →
    A.lower 2 < cut → cut < A.upper 2 →
    (∀ t j, j ≠ (2 : Fin 3) → A.lower j < (nativeLandingRoom A T wing (far t) (s 2) cut).lower j ∧
      (nativeLandingRoom A T wing (far t) (s 2) cut).upper j < A.upper j) →
    (Pairwise fun t u => (nativeLandingRoom A T wing (far t) (s 2) cut).SeparatedBy
      (nativeLandingRoom A T wing (far u) (s 2) cut) 1) →
    (∀ t, (placedGridRoom T (far t)).IsNestedIn before) →
    (∀ t, (T : ℤ) ≤ (nativeDeliveryEnd before T (far t) (s 2)).2 - (nativeDeliveryEnd before T (far t) (s 2)).1) →
    (∀ t, Disjoint (nativeDeliveryCollar before T (far t) (s 2)).cells N) →
    (Pairwise fun t u => ∃ j ≠ (2 : Fin 3), far t j ≠ far u j) →
    ∃ C : ExteriorFatChart fat U, C.count ≤ (32 * 32) ^ 3 ∧
      (∀ t, (C.cell t).IsGridCell levels) ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn A ∧
        (∀ j, if s j then (C.cell v).lower j = A.lower j else (C.cell v).upper j = A.upper j) ∧
        (∀ j, (room j : ℤ) ≤ (C.cell v).upper j - (C.cell v).lower j) := by
  intro box levels U before N hGap hWide hBefore hPos hT hConn hBand hCutL hCutU
    hSide hPair hRoom hDepth hSafe hPrivate
  have hCard : Fintype.card ((Fin 3 ⊕ (I × Fin 4)) ⊕ (I × Bool)) ≤ 15 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_bool]
    omega
  have hOwn (t : I) : (placedGridRoom T (far t)).cells ⊆ N := by
    intro x hx
    refine Or.inr ⟨t, ?_⟩
    exact Finset.mem_union_right _ (((placedGridRoom T (far t)).mem_finsetCells_iff x).mpr hx)
  have hConnected : RegionPathConnected WireGridAdjacent (U : Set (Site 3)) := by
    have h := nativeLandingRooms_exterior_connected (Finset.univ : Finset I) A T wing (s 2)
      cut far N hT hConn hBand ⟨hCutL, hCutU⟩ (fun j => (hPos j).le)
      (fun t _ j hj => hSide t j hj) (fun _ _ _ _ h => hPair h)
      (fun t _ => hRoom t) (fun t _ => hDepth t) (fun t _ => hOwn t)
      (fun t _ => hSafe t) (fun _ _ _ _ h => hPrivate h)
    have hSet : (U : Set (Site 3)) =
        ((A.cells \ N) \ {x | ∃ t, x ∈ (nativeLandingRoom A T wing (far t) (s 2) cut).cells ∨
          x ∈ (nativeDeliveryColumn before T (far t) (s 2)).cells}) := by
      exact (nativeLandingChart_remove_exact mode F A f L s axis E far wing cut).trans
        (congrArg (fun S : Set (Site 3) => S \ _) (nativeBentChart_remove_exact mode F f L s axis E far A))
    rw [hSet]
    simpa only [Finset.mem_univ, true_and] using h
  exact exists_wideMarkedExteriorGrid_with_cells A box s fat room hFat 15 hCard hGap hWide hBefore hPos hConnected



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

/-! The actual unit contact over a native arm, between its sleeve and the old exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton











/-- A positive-width arm sleeve gives a literal roof site, and its
outward neighbour differs by a single lattice step. -/
theorem nativeExitArm_roofSample {a : Site 3} {s : Fin 3 → Bool} {f L : Fin 3 → ℕ}
    {axis : Fin 3} {g : ℤ} {core : HalfOpenLatticeBox 3}
    (hAxis : axis ≠ 2) (hg : 0 < g)
    (shell : StraightCorridorShell (nativeExitArm a s f L axis) core axis g) :
    ∃ x ∈ (nativeExitArm a s f L axis).cells \ core.cells,
      WireGridAdjacent (nativeArmRoofOutward a s f x) x := by
  let B := nativeExitArm a s f L axis
  let x := Function.update B.lower 2 (if s 2 then B.lower 2 else B.upper 2 - 1)
  have hB (j : Fin 3) : B.lower j < B.upper j := by
    by_cases hj : j = axis
    · subst j
      have h := shell.length
      change g ≤ B.upper axis - B.lower axis at h
      omega
    · have h := shell.transverse j hj none
      have hn := shell.nested hg.le j
      change g ≤ core.upper j - core.lower j at h
      change B.lower j ≤ core.lower j ∧ core.lower j ≤ core.upper j ∧ core.upper j ≤ B.upper j at hn
      omega
  have hx : x ∈ B.cells := by
    intro j
    by_cases hj : j = 2
    · subst j
      have h := hB 2
      cases hs : s 2 <;> simp [x, hs] <;> omega
    · exact ⟨by simp [x, Function.update_of_ne hj], by simpa [x, Function.update_of_ne hj] using hB j⟩
  have hNo : x ∉ core.cells := by
    intro h
    have hC := h 2
    have hUp := shell.transverse 2 hAxis.symm (some true)
    have hDown := shell.transverse 2 hAxis.symm (some false)
    change g ≤ B.upper 2 - core.upper 2 at hUp
    change g ≤ core.lower 2 - B.lower 2 at hDown
    cases hs : s 2 <;> simp [x, hs] at hC <;> omega
  refine ⟨x, ⟨hx, hNo⟩, 2, ?_, ?_⟩
  · cases hs : s 2 <;>
      simp [x, B, nativeExitArm, nativeArmRoofOutward, openCornerBox, hAxis.symm, hs]; omega
  · intro j hj
    simp [nativeArmRoofOutward, Function.update_of_ne hj]

end ContinuousRectangleTilings

end

/-! Restore the native arm sleeves while preserving the far outlet cell. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem nativeExitArm_endpoints_mem_rawLevels
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (axis : Fin 3) (hAxis : axis ≠ 2) (j : Fin 3) :
    (nativeExitArm a s f L axis).lower j ∈ nativeRawPhysicalLevels a s f L j ∧
      (nativeExitArm a s f L axis).upper j ∈ nativeRawPhysicalLevels a s f L j := by
  let lo : ℤ := if j = axis then (if axis = 0 then (f 0 : ℤ) else L 1) else 0
  let hi : ℤ := if j = axis then (openCornerReach f L axis : ℤ) else f j
  have hKind (k : Fin 3) (hk : k ≠ 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp_all
  have hl : lo ∈ ({0, (f j : ℤ), (L j : ℤ), (openCornerReach f L j : ℤ)} : Finset ℤ) := by
    by_cases h : j = axis
    · subst j
      rcases hKind axis hAxis with he | he <;> subst axis <;> simp [lo]
    · simp [lo, h]
  have hu : hi ∈ ({0, (f j : ℤ), (L j : ℤ), (openCornerReach f L j : ℤ)} : Finset ℤ) := by
    by_cases h : j = axis
    · subst j
      simp [hi]
    · simp [hi, h]
  have hL : physicalChartCut a s j lo ∈ nativeRawPhysicalLevels a s f L j := Finset.mem_image_of_mem _ hl
  have hU : physicalChartCut a s j hi ∈ nativeRawPhysicalLevels a s f L j := Finset.mem_image_of_mem _ hu
  cases hs : s j
  · simpa [nativeExitArm, openCornerBox, physicalChartCut, hs, lo, hi] using And.intro hL hU
  · simpa [nativeExitArm, openCornerBox, physicalChartCut, hs, lo, hi] using And.intro hU hL

/-- The fat chart and marked emitting cell survive restoring the
actual lateral sleeves of both original F/G arms. All interfaces are
derived from the common native cut grid and the literal roof sites. -/
theorem exists_restoredNativeLandingChart {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (wing : ℕ) (level : ℤ) (fat : ℕ)
    (hFat : 0 < fat) (hT : fat ≤ T) (hPad : fat ≤ pad)
    (hf : fat ≤ f 1) (hfL : f 0 + fat ≤ L 0)
    (hL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hTurn : ∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t)
    (hLevel : if s 2 then level ≤ openCornerAnchor F s 2 - 1 - (f 2 : ℤ)
      else openCornerAnchor F s 2 + (f 2 : ℤ) < level)
    (hAxisInj : Function.Injective axis) (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    let a := openCornerAnchor F s
    let R := openCornerBox a s lo hi
    let boxes := nativeLandingChartBoxes mode F R f L s axis (fun t => (X t).native)
      (fun t => (X t).far) wing level
    let levels := bentTrackChartLevels R boxes
    let full (j : Fin 3) := levels j ∪ nativeRawPhysicalLevels a s f L j
    let U := cohortCommonExterior R Finset.univ boxes
    ∀ C : ExteriorFatChart fat U,
      (∀ v, (C.cell v).IsGridCell levels) →
      (∀ j x y, x ∈ full j → y ∈ full j → x < y → (fat : ℤ) ≤ y - x) →
      let sleeve (t : I) := (nativeExitArm a s f L (axis t)).finsetCells \ (X t).native.literalArmCore.finsetCells
      ∃ D : ExteriorFatChart fat (U ∪ Finset.univ.biUnion sleeve),
        D.count ≤ C.count + 27 * Fintype.card I ∧
        ∀ v : Fin C.count, ∃ w, D.cell w = C.cell v := by
  classical
  intro a R boxes levels full U C hGrid hGap sleeve
  let arm (t : I) := nativeExitArm a s f L (axis t)
  let core (t : I) := (X t).native.literalArmCore
  have hAxis' (t : I) : axis t ≠ 2 :=
    OpenCornerExteriorMode.hasExit_ne_vertical ((hTag (axis t)).mpr ⟨t, rfl⟩)
  have hShell (t : I) : StraightCorridorShell (arm t) (core t) (axis t) (fat : ℤ) :=
    (X t).literalArmShell fat (hAxis' t) hT hPad hf hfL
  have hOldDis (t : I) : Disjoint U (arm t).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hxArm
    change x ∈ (U : Set (Site 3)) at hx
    rw [show (U : Set (Site 3)) = _ from nativeLandingChart_remove_exact mode F R f L s axis
      (fun t => (X t).native) (fun t => (X t).far) wing level, nativeBentChart_remove_exact] at hx
    apply hx.1.2
    left
    change x ∈ mode.nativeObstacle a s f L
    rw [mode.nativeObstacle_eq_terminals_union_arms a s f L hL axis hTag]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hxArm⟩)
  have hArms (t : I) (j : Fin 3) : (arm t).lower j ∈ full j ∧ (arm t).upper j ∈ full j := by
    have h := nativeExitArm_endpoints_mem_rawLevels a s f L (axis t) (hAxis' t) j
    exact ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2⟩
  have hCores (t : I) (j : Fin 3) : (core t).lower j ∈ full j ∧ (core t).upper j ∈ full j := by
    by_cases hj : j = axis t
    · subst j
      rw [(hShell t).lower_end, (hShell t).upper_end]
      exact hArms t (axis t)
    · let B := (X t).native.outerLink
      have hEq : (core t).lower j = B.lower j ∧ (core t).upper j = B.upper j := by
        cases hs : s j <;> simp [core, B, StackedPhysicalExit.literalArmCore, StackedPhysicalExit.outerLink,
          openCornerGridExitLink, openCornerBox, Nat.cast_mul, hj, hs]
      rw [hEq.1, hEq.2]
      let slot : ((Fin 3 ⊕ (I × Fin 4)) ⊕ (I × Bool)) := Sum.inl (Sum.inr (t, 0))
      have he : boxes slot = B := rfl
      have hEnd (x : ℤ) (hx : x ∈ ({B.lower j, B.upper j} : Finset ℤ)) : x ∈ full j := by
        apply Finset.mem_union_left
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨slot, Finset.mem_univ _, he.symm ▸ hx⟩
      exact ⟨hEnd _ (Finset.mem_insert_self _ _), hEnd _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  apply C.attach_corridorSleeves hFat arm core axis hShell hOldDis
    (fun t u hne => nativeExitArms_disjoint a s f L hL (hAxis' t) (hAxis' u) (hAxisInj.ne hne))
    full (fun v j => ⟨Finset.mem_union_left _ (hGrid v j).1, Finset.mem_union_left _ (hGrid v j).2.1⟩)
    hArms hCores hGap
  intro t
  obtain ⟨x, hx, hStep⟩ := nativeExitArm_roofSample (hAxis' t) (Int.natCast_pos.mpr hFat) (hShell t)
  refine ⟨x, hx, nativeArmRoofOutward a s f x, ?_, hStep⟩
  exact nativeExitArm_roof_mem_landingExterior banned mode F f L s axis cut X lo hi wing level
    hAxis' hL hLo hHi hTurn hLevel t x hx.1

end ContinuousRectangleTilings

end

/-! Literal far-plane endpoint gaps give every incident native cell enough depth. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.far_face_depth_of_grid {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels)
    (R : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool) (depth : ℕ)
    (hEndGap : ∀ x ∈ levels axis, if reflected then R.lower axis < x → (depth : ℤ) ≤ x - R.lower axis
      else x < R.upper axis → (depth : ℤ) ≤ R.upper axis - x) :
    ∀ v, (if reflected then (A.cell v).lower axis = R.lower axis
      else (A.cell v).upper axis = R.upper axis) →
      (depth : ℤ) ≤ (A.cell v).upper axis - (A.cell v).lower axis := by
  intro v hFace
  have hCell := hGrid v axis
  cases reflected
  · simp only [Bool.false_eq_true, if_false] at hFace hEndGap
    have hh := hEndGap _ hCell.1 (by rw [← hFace]; exact hCell.2.2.1)
    rwa [hFace]
  · simp only [if_true] at hFace hEndGap
    have hh := hEndGap _ hCell.2.1 (by rw [← hFace]; exact hCell.2.2.1)
    rwa [hFace]

end ContinuousRectangleTilings

end

/-! Restoring interior sleeves leaves all far-face depths unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.farFaceCells_of_preserved_union
    {fat : ℤ} {U extra : Finset (Site 3)}
    (A : ExteriorFatChart fat U) (B : ExteriorFatChart fat (U ∪ extra))
    (hFat : 0 < fat) (R : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool)
    (hKeep : ∀ v : Fin A.count, ∃ w, B.cell w = A.cell v)
    (hInside : ∀ x ∈ extra, if reflected then R.lower i < x i else x i + 1 < R.upper i)
    (v : Fin B.count)
    (hFace : if reflected then (B.cell v).lower i = R.lower i else (B.cell v).upper i = R.upper i) :
    ∃ u : Fin A.count, B.cell v = A.cell u := by
  let x := Function.update (B.cell v).lower i
    (if reflected then (B.cell v).lower i else (B.cell v).upper i - 1)
  have hx : x ∈ (B.cell v).cells := by
    intro j
    have hw := B.width v j
    by_cases hj : j = i
    · subst j
      cases reflected <;> simp [x] <;> omega
    · simp only [x, Function.update_of_ne hj, le_refl, true_and]
      omega
  have hxU : x ∈ U := by
    have hu := Finset.mem_union.mp (B.cell_subset v (((B.cell v).mem_finsetCells_iff x).mpr hx))
    apply hu.resolve_right
    intro he
    have h := hInside x he
    cases reflected <;> simp [x] at h hFace <;> omega
  obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp (A.cover.symm ▸ hxU)
  obtain ⟨w, hw⟩ := hKeep u
  have hW : x ∈ (B.cell w).cells := by rw [hw]; exact ((A.cell u).mem_finsetCells_iff x).mp hu
  by_cases hv : v = w
  · exact ⟨u, hv.symm ▸ hw⟩
  · exact False.elim (Set.disjoint_left.mp (B.disjoint hv) hx hW)

theorem nativeExitArm_cells_strictly_before_farFace
    {I : Type} [Fintype I] (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (lo hi : Site 3) (axis : I → Fin 3) (core : I → HalfOpenLatticeBox 3)
    (hAxis : ∀ t, axis t ≠ 2) (hFar : (f 2 : ℤ) < hi 2) :
    let R := openCornerBox a s lo hi
    let sleeve (t : I) := (nativeExitArm a s f L (axis t)).finsetCells \ (core t).finsetCells
    ∀ x ∈ Finset.univ.biUnion sleeve,
      if s 2 then R.lower 2 < x 2 else x 2 + 1 < R.upper 2 := by
  intro R sleeve x hx
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
  have h := (Finset.mem_sdiff.mp ht).1
  rw [nativeExitArm, mem_openCornerBox] at h
  have hs := (h 2).2
  simp only [if_neg (hAxis t).symm] at hs
  cases he : s 2 <;> simp [R, openCornerBox, openCornerCoordinate, he] at hs ⊢ <;> omega

end ContinuousRectangleTilings

/-! Positive native exterior with the original F/G lateral sleeves restored. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The complete projected local complement includes the lateral shell of
each literal F/G arm. The two periodic literal cores remain open. The
outgoing packet can be placed within a later assigned coarse receiver. -/
theorem TwoAxisCondition.exists_positiveRestoredNativeLanding_three_p2mProof_47202fc9f4ae {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K aperture clearance : ℕ, 2 ≤ aperture ∧ 0 < clearance ∧
      ∀ gap capDepth : ℕ, clearance ≤ gap → a * M + gap ≤ capDepth →
      let room (j : Fin 3) := if j = 2 then a * M + gap else 0
      ∀ {I J : Type} [Fintype I] [Fintype J] (banned : Fin 3 → Finset ℤ)
        (T pad minSpan turnMargin extra : ℕ) (mode : OpenCornerExteriorMode)
        (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
        (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
        (lo hi : Site 3) (wing : ℕ) (z : ℤ),
      Fintype.card I ≤ 2 → aperture ≤ T → aperture ≤ pad → 0 < minSpan →
      (∀ j, mode.hasExit j ↔ ∃ t, axis t = j) → Function.Injective axis →
      (∀ j, lo j = 0 ∨ lo j + (aperture : ℤ) ≤ 0) →
      (∀ j, aperture ≤ f j) → (∀ j, f j + aperture ≤ L j) →
      (∀ j, (openCornerReach f L j : ℤ) + (aperture : ℤ) ≤ hi j) →
      (∀ t, aperture ≤ (X t).native.span) →
      (∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + aperture ≤ hi (axis t)) →
      (∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) + (aperture : ℤ) ≤ cut t + (X t).turn) →
      (∀ t, cut t + (X t).turn + 3 * (T : ℤ) + aperture ≤ hi (openCornerTurnAxis (axis t))) →
      (∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t) →
      (f 2 : ℤ) < z → T ∣ wing →
      let anchor := openCornerAnchor F s
      let R := openCornerBox anchor s lo hi
      let p := physicalChartCut anchor s 2 z
      let before := nativeBeforeLanding R (s 2) p
      let land (t : I) := nativeLandingRoom R T wing (X t).far (s 2) p
      let boxes := nativeLandingChartBoxes mode F R f L s axis (fun t => (X t).native)
        (fun t => (X t).far) wing p
      let levels := bentTrackChartLevels R boxes
      let U := cohortCommonExterior R Finset.univ boxes
      let sleeves := Finset.univ.biUnion fun t =>
        (nativeExitArm anchor s f L (axis t)).finsetCells \ (X t).native.literalArmCore.finsetCells
      let V := U ∪ sleeves
      let N := (mode.nativeObstacle anchor s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
      ((T : ℤ) ∣ p) → nativeMeshWindow hi f L aperture 2 z →
      (∀ t j, j ≠ (2 : Fin 3) →
        let oriented (x : ℤ) := if s j then anchor j - x else x - anchor j
        nativeMeshWindow hi f L aperture j (oriented ((land t).lower j)) ∧
        nativeMeshWindow hi f L aperture j (oriented ((land t).upper j))) →
      (∀ j x, x ∈ levels j → if s j then R.lower j < x → (room j : ℤ) ≤ x - R.lower j
        else x < R.upper j → (room j : ℤ) ≤ R.upper j - x) →
      (∀ t, if s 0 then R.lower 0 < (boxes t).lower 0 else (boxes t).upper 0 < R.upper 0) →
      (∀ x ∈ N, if s 2 then p + 1 ≤ x 2 else x 2 + 1 < p) →
      R.lower 2 < p → p < R.upper 2 →
      (∀ t j, j ≠ (2 : Fin 3) → R.lower j < (land t).lower j ∧ (land t).upper j < R.upper j) →
      (Pairwise fun t u => (land t).SeparatedBy (land u) 1) →
      (∀ t, (placedGridRoom T (X t).far).IsNestedIn before) →
      (∀ t, (T : ℤ) ≤ (nativeDeliveryEnd before T (X t).far (s 2)).2 -
        (nativeDeliveryEnd before T (X t).far (s 2)).1) →
      (∀ t, Disjoint (nativeDeliveryCollar before T (X t).far (s 2)).cells N) →
      (Pairwise fun t u => ∃ j ≠ (2 : Fin 3), (X t).far j ≠ (X u).far j) →
      ∀ freeWindow receiver : HalfOpenLatticeBox 3,
      freeWindow.IsNestedIn R →
      (∀ j, freeWindow.lower j < freeWindow.upper j) →
      (if s 2 then freeWindow.lower 2 = R.lower 2 else freeWindow.upper 2 = R.upper 2) →
      (∀ x ∈ freeWindow.finsetCells, (if s 2 then x 2 = R.lower 2 else x 2 + 1 = R.upper 2) →
        x ∈ U) →
      (∀ j ≠ (2 : Fin 3), (((((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
        min (freeWindow.upper j) (receiver.upper j) - max (freeWindow.lower j) (receiver.lower j)) →
      ∃ Y : ExteriorReceiver P M a K gap R,
        Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = capDepth ∧
        (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
          Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
        FiniteRegionTiling P (V ∪ Y.output) ∧ finiteRegionCharge P Y.output = -finiteRegionCharge P V := by
  obtain ⟨D, hD, solve⟩ := hP.exists_positiveProjectedOverlapOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinA, solve⟩ := solve M hM hDM
  refine ⟨minimum, hMinA, fun a ha hMod => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ :=
    solve a ha hMod ((32 * 32) ^ 3 + 54)
  let aperture := max 2 fat
  have h2 : 2 ≤ aperture := le_max_left _ _
  have hfa : fat ≤ aperture := le_max_right _ _
  have hAP : 0 < aperture := hFat.trans_le hfa
  refine ⟨K, aperture, clear, h2, hClear, ?_⟩
  intro gap capDepth hg hCap room I J _ _ banned T pad minSpan turnMargin extra mode F f L s axis cut
    X lo hi wing z hCount hT hPad hMin hTag hAxisInj hLo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi
    hCut hZ hWing anchor R p before land boxes levels U sleeves V N hMesh hWindow hLand hWide hBefore
    hBand hCutL hCutU hSide hPair hRoom hDepth hSafe hPrivate freeWindow receiver
    hFreeNest hFreePos hFreeFace hFree hOverlap
  have hTpos := hAP.trans_le hT
  have hAxis (t : I) : mode.hasExit (axis t) := (hTag (axis t)).mpr ⟨t, rfl⟩
  have hAxis' (t : I) : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical (hAxis t)
  have hJ (j : Fin 3) : lo j ≤ 0 := by
    have h := hLo j
    have hn := Int.natCast_nonneg aperture
    omega
  have hL' (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hL j)
  obtain ⟨_, hConn⟩ := fixedAperture_connectedNativeChart banned mode F f L s axis cut X lo hi aperture
    hTpos hMin hAP hPad (h2.trans hPad) hAxis hAxisInj hJ hf hL' hHi hSpan hSpanFit hTurnLo hTurnHi
  have hBigGap := nativeLandingChartLevels_withRaw_gap banned T pad minSpan turnMargin extra mode F f L s axis cut X
    lo hi wing aperture z hTpos hT hPad hAxis' hLo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi
    hWing hMesh hWindow hLand
  have hGap (j : Fin 3) (x y : ℤ) (hx : x ∈ levels j) (hy : y ∈ levels j) (hxy : x < y) :
      (fat : ℤ) ≤ y - x :=
    (Int.ofNat_le.mpr hfa).trans (hBigGap j x y (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy) hxy)
  have hPos (j : Fin 3) : R.lower j < R.upper j := by
    have hl := hJ j
    have hu := hHi j
    have hp := Int.natCast_pos.mpr hAP
    have hn := Int.natCast_nonneg (openCornerReach f L j)
    rw [← sub_pos, openCornerBox_width]
    omega
  obtain ⟨C, hN, hGrid, _⟩ := exists_nativeLanding_fatChart_with_cells mode F R f L s axis
    (fun t => (X t).native) (fun t => (X t).far) wing p fat room hFat hCount hGap hWide hBefore hPos
      hTpos hConn hBand hCutL hCutU hSide hPair hRoom hDepth hSafe hPrivate
  have hHi' (j : Fin 3) : (openCornerReach f L j : ℤ) + 1 ≤ hi j := by
    have h := hHi j
    have hp := Int.natCast_pos.mpr hAP
    omega
  have hLevel : if s 2 then p ≤ anchor 2 - 1 - (f 2 : ℤ) else anchor 2 + (f 2 : ℤ) < p := by
    cases hs : s 2 <;> simp [p, physicalChartCut, hs] <;> omega
  obtain ⟨A, hCountA, hKeep⟩ := exists_restoredNativeLandingChart banned mode F f L s axis cut X lo hi wing p fat
    hFat (hfa.trans hT) (hfa.trans hPad) (hfa.trans (hf 1)) ((Nat.add_le_add_left hfa _).trans (hL 0))
    hL' hJ hHi' hCut hLevel hAxisInj hTag C hGrid
      (fun j x y hx hy hxy => (Int.ofNat_le.mpr hfa).trans (hBigGap j x y hx hy hxy))
  have hNA : A.count ≤ (32 * 32) ^ 3 + 54 := by omega
  have hReach (j : Fin 3) : f j ≤ openCornerReach f L j := by
    fin_cases j
    · exact hL' 0
    · simp [openCornerReach]
    · exact hL' 2
  have hOutside : sleeves ⊆ R.finsetCells := by
    intro x hx
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
    have hp := (Finset.mem_sdiff.mp ht).1
    rw [nativeExitArm, mem_openCornerBox] at hp
    rw [mem_openCornerBox]
    intro j
    have hl := hJ j
    have hu := hHi' j
    have hr := Int.ofNat_le.mpr (hReach j)
    obtain ⟨h1, h2⟩ := hp j
    constructor
    · by_cases he : j = axis t
      · simp only [if_pos he] at h1
        by_cases hh : axis t = 0
        · simp only [if_pos hh] at h1
          exact hl.trans ((Int.natCast_nonneg _).trans h1)
        · simp only [if_neg hh] at h1
          exact hl.trans ((Int.natCast_nonneg _).trans h1)
      · simp only [if_neg he] at h1
        omega
    · by_cases he : j = axis t
      · simp only [if_pos he] at h2
        rw [← he] at h2
        omega
      · simp only [if_neg he] at h2
        omega
  have hV : V ⊆ R.finsetCells :=
    Finset.union_subset Finset.sdiff_subset hOutside
  have hUpper : (f 2 : ℤ) < hi 2 := by
    have h := hHi' 2
    have hh := Int.ofNat_le.mpr (hReach 2)
    omega
  have hNoFace := nativeExitArm_cells_strictly_before_farFace anchor s f L lo hi axis
    (fun t => (X t).native.literalArmCore) hAxis' hUpper
  have hDepthA (v : Fin A.count)
      (hv : if s 2 then (A.cell v).lower 2 = R.lower 2 else (A.cell v).upper 2 = R.upper 2) :
      ((a * M + gap : ℕ) : ℤ) ≤ (A.cell v).upper 2 - (A.cell v).lower 2 := by
    obtain ⟨u, he⟩ := C.farFaceCells_of_preserved_union A (Int.natCast_pos.mpr hFat) R 2 (s 2) hKeep hNoFace v hv
    rw [he] at hv ⊢
    exact C.far_face_depth_of_grid levels hGrid R 2 (s 2) (a * M + gap)
      (fun x hx => by simpa only [room, if_pos rfl] using hWide 2 x hx) u hv
  exact solve gap capDepth hg hCap R A freeWindow receiver 2 (s 2) hNA hV hFreeNest hFreePos hFreeFace
    (fun x hx hxF => Finset.mem_union_left _ (hFree x hx hxF)) hDepthA
    (fun j hj => ((Int.ofNat_le.mpr (Nat.mul_le_mul_right _ hNA)).trans_lt (hOverlap j hj)))

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRestoredNativeLanding_three_p2mProof_47202fc9f4ae := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRestoredNativeLanding_three_p2mProof_47202fc9f4ae
