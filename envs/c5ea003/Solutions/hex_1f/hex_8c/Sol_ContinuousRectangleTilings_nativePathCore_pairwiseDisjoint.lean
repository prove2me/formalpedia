-- Prove2me | solution 1 for ContinuousRectangleTilings.nativePathCore_pairwiseDisjoint
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:03:56.294404+00:00
-- url     : https://prove2.me/submissions/e2a2cc31-c276-4144-b3c7-2cf3eb20b2d4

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
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_62.hex_c0.Def_RectangleTilingsNetworkOpenCornerExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_a8.hex_bf.Thm_ContinuousRectangleTilings_StackedPhysicalExit_exists_bentTrack_detourEnvelope
import Theorems.hex_2d.hex_81.Thm_ContinuousRectangleTilings_OpenCornerExteriorMode_nativeObstacle_eq_terminals_union_arms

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

/-! Literal upright core deliveries attached to the selected far rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton















theorem nativeDeliveryCollar_index {A : HalfOpenLatticeBox 3} {T : ℕ} (hT : 0 < T)
    {p : Site 3} {reflected : Bool} {x : Site 3}
    (hx : x ∈ (nativeDeliveryCollar A T p reflected).cells) :
    ∀ j ≠ (2 : Fin 3), x j / gridPitch T = p j := by
  intro j hj
  apply gridRoom_interval_ediv T hT p j (x j)
  simpa [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hx j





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

/-! Simultaneous literal path cores for both exits of a native box. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- A native F and G core use separate literal vertical tracks, then
separate private delivery labels and wide landing boxes at one cut. -/
theorem nativePathCore_pairwiseDisjoint_p2mProof_45577d6b767b {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (wing : ℕ) (plane : ℤ) (fat : ℕ)
    (hTpos : 0 < T) (hPad₂ : 2 ≤ pad) (hT : fat ≤ T) (hPad : fat ≤ pad)
    (hf : fat ≤ f 1) (hfL : f 0 + fat ≤ L 0) (hL : ∀ j, f j ≤ L j)
    (hAxis : Function.Injective axis) (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    let anchor := openCornerAnchor F s
    let before := nativeBeforeLanding R (s 2) plane
    let N := (mode.nativeObstacle anchor s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    (∀ x ∈ N, if s 2 then plane ≤ x 2 else x 2 < plane) →
    (∀ t, Disjoint (nativeDeliveryCollar before T (X t).far (s 2)).cells N) →
    (Pairwise fun t u => ∃ j ≠ (2 : Fin 3), (X t).far j ≠ (X u).far j) →
    (Pairwise fun t u => (nativeLandingRoom R T wing (X t).far (s 2) plane).SeparatedBy
      (nativeLandingRoom R T wing (X u).far (s 2) plane) 1) →
    Pairwise fun t u => Disjoint ((X t).nativePathCore R wing plane) ((X u).nativePathCore R wing plane) := by
  intro anchor before N hBefore hSafe hPrivate hLand
  let A (t : I) := (X t).native.literalArmCore.finsetCells
  let Q (t : I) := (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))
  let U (t : I) := nativeDeliveryColumn before T (X t).far (s 2)
  let V (t : I) := nativeLandingRoom R T wing (X t).far (s 2) plane
  have hMode := mode.nativeObstacle_eq_terminals_union_arms anchor s f L hL axis hTag
  have hAxis' (t : I) : axis t ≠ 2 :=
    OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
  have hCore (t : I) : A t ⊆ (nativeExitArm anchor s f L (axis t)).finsetCells :=
    (((X t).literalArmShell fat (hAxis' t) hT hPad hf hfL).nested (Int.natCast_nonneg fat)).finsetCells_subset
  have hArm (t : I) : A t ⊆ mode.nativeObstacle anchor s f L := by
    intro x hx
    rw [hMode]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hCore t hx⟩)
  have hTrack (t : I) : Disjoint (Q t : Set (Site 3)) (mode.nativeObstacle anchor s f L : Set (Site 3)) := by
    obtain ⟨B, _, hFace, _, _, hNest, _, _, _⟩ :=
      (X t).native.exists_bentTrack_detourEnvelope (X t).far (openCornerTurnAxis (axis t))
        (openCornerTurnAxis_ne_vertical _).symm (hAxis' t).symm (openCornerTurnAxis_ne _) (X t).same hTpos
    exact (bentTrackEnvelope_disjoint_native mode anchor s f L hL (axis t) B hFace).mono_left hNest
  have hCols (t : I) : ((U t).finsetCells : Set (Site 3)) ⊆ (nativeDeliveryCollar before T (X t).far (s 2)).cells := by
    intro x hx j
    have hh := ((U t).mem_finsetCells_iff x).mp hx j
    by_cases hj : j = 2
    · subst j
      simpa [U, nativeDeliveryColumn, nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab] using hh
    · have ht := Int.natCast_nonneg T
      simp only [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom]
      simp only [U, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore] at hh
      omega
  have hColBefore (t : I) (x : Site 3) (hx : x ∈ (U t).finsetCells) :
      if s 2 then plane ≤ x 2 else x 2 < plane := by
    have h := ((U t).mem_finsetCells_iff x).mp hx 2
    cases hs : s 2 <;>
      simp [U, before, nativeBeforeLanding, nativeDeliveryColumn, nativeDeliveryEnd,
        HalfOpenLatticeBox.axisSlab, hs] at h ⊢ <;> omega
  have hLandAfter (t : I) (x : Site 3) (hx : x ∈ (V t).finsetCells) :
      ¬ (if s 2 then plane ≤ x 2 else x 2 < plane) := by
    have h := ((V t).mem_finsetCells_iff x).mp hx 2
    cases hs : s 2 <;> simp [V, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at h ⊢ <;> omega
  have hRoomHeight (t : I) (x : Site 3) (hx : x ∈ Q t) :
      (placedGridRoom T (X t).native.site).lower 2 ≤ x 2 ∧ x 2 < (placedGridRoom T (X t).native.site).upper 2 := by
    have hj : (2 : Fin 3) ≠ openCornerTurnAxis (axis t) := (openCornerTurnAxis_ne_vertical _).symm
    have hs := (X t).same 2 hj
    simpa [placedGridRoom, hs] using
      ((X t).native.track_in_farRoom_height (X t).far (openCornerTurnAxis (axis t))
        (hAxis' t).symm hj hs hx)
  have hKind (t : I) : axis t = 0 ∨ axis t = 1 := by
    have h := hAxis' t
    generalize axis t = j at h ⊢
    fin_cases j <;> simp_all
  have hTrackSep (t u : I) (htu : t ≠ u) :
      (placedGridRoom T (X t).native.site).upper 2 + 2 ≤ (placedGridRoom T (X u).native.site).lower 2 ∨
      (placedGridRoom T (X u).native.site).upper 2 + 2 ≤ (placedGridRoom T (X t).native.site).lower 2 := by
    rcases hKind t with ht | ht <;> rcases hKind u with hu | hu
    · exact (htu (hAxis (ht.trans hu.symm))).elim
    · exact fixedApertureBentExit_vertical_separated (X t) (X u) ht hu hPad₂
    · exact (fixedApertureBentExit_vertical_separated (X u) (X t) hu ht hPad₂).symm
    · exact (htu (hAxis (ht.trans hu.symm))).elim
  intro t u htu
  apply Finset.disjoint_left.mpr
  intro x hx hy
  change x ∈ ((A t ∪ Q t) ∪ (U t).finsetCells) ∪ (V t).finsetCells at hx
  change x ∈ ((A u ∪ Q u) ∪ (U u).finsetCells) ∪ (V u).finsetCells at hy
  simp only [Finset.mem_union] at hx hy
  rcases hx with (((hx | hx) | hx) | hx) <;> rcases hy with (((hy | hy) | hy) | hy)
  · exact Finset.disjoint_left.mp (nativeExitArms_disjoint anchor s f L hL (hAxis' t) (hAxis' u) (hAxis.ne htu))
      (hCore t hx) (hCore u hy)
  · exact Set.disjoint_left.mp (hTrack u) hy (hArm t hx)
  · exact Set.disjoint_left.mp (hSafe u) (hCols u hy) (Or.inl (hArm t hx))
  · exact hLandAfter u x hy (hBefore x (Or.inl (hArm t hx)))
  · exact Set.disjoint_left.mp (hTrack t) hx (hArm u hy)
  · have ht := hRoomHeight t x hx
    have hu := hRoomHeight u x hy
    rcases hTrackSep t u htu with h | h <;> omega
  · exact Set.disjoint_left.mp (hSafe u) (hCols u hy) (Or.inr ⟨t, hx⟩)
  · exact hLandAfter u x hy (hBefore x (Or.inr ⟨t, hx⟩))
  · exact Set.disjoint_left.mp (hSafe t) (hCols t hx) (Or.inl (hArm u hy))
  · exact Set.disjoint_left.mp (hSafe t) (hCols t hx) (Or.inr ⟨u, hy⟩)
  · obtain ⟨j, hj, hdiff⟩ := hPrivate htu
    have ht := nativeDeliveryCollar_index hTpos (hCols t hx) j hj
    have hu := nativeDeliveryCollar_index hTpos (hCols u hy) j hj
    exact hdiff (ht.symm.trans hu)
  · exact hLandAfter u x hy (hColBefore t x hx)
  · exact hLandAfter t x hx (hBefore x (Or.inl (hArm u hy)))
  · exact hLandAfter t x hx (hBefore x (Or.inr ⟨u, hy⟩))
  · exact hLandAfter t x hx (hColBefore u x hy)
  · exact Finset.disjoint_left.mp ((hLand htu).disjoint_finsetCells (by norm_num)) hx hy

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.nativePathCore_pairwiseDisjoint_p2mProof_45577d6b767b := @ContinuousRectangleTilings.nativePathCore_pairwiseDisjoint_p2mProof_45577d6b767b
