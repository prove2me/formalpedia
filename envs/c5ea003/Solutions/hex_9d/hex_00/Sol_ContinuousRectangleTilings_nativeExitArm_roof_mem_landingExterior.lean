-- Prove2me | solution 1 for ContinuousRectangleTilings.nativeExitArm_roof_mem_landingExterior
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:55:25.125243+00:00
-- url     : https://prove2.me/submissions/8a5d18cd-b0cd-43fe-8892-9fae7171a3e7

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
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_62.hex_c0.Def_RectangleTilingsNetworkOpenCornerExterior
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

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















/-- Native link, turn room, bend, and receiving room all stay in the
same original vertical aperture. -/
theorem StackedPhysicalExit.bentTrackCells_verticalBand {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hAxis : (2 : Fin 3) ≠ axis) (hJ : (2 : Fin 3) ≠ j)
    (hQ : q 2 = E.site 2) {u : Site 3} (hu : u ∈ E.bentTrackCells q j) :
    (E.offset 2 : ℤ) ≤ openCornerCoordinate (openCornerAnchor F s) s u 2 ∧
      openCornerCoordinate (openCornerAnchor F s) s u 2 < (E.offset 2 : ℤ) + 3 * (T : ℤ) := by
  have hOuter : E.outerLink.lower 2 ≤ u 2 ∧ u 2 < E.outerLink.upper 2 := by
    have hEnds := E.profile.transverse 2 hAxis
    change (placedGridRoom T E.site).lower 2 = E.outerLink.lower 2 ∧
      (placedGridRoom T E.site).upper 2 = E.outerLink.upper 2 ∧ _ at hEnds
    have hRoom : (placedGridRoom T E.site).lower 2 ≤ u 2 ∧
        u 2 < (placedGridRoom T E.site).upper 2 →
        E.outerLink.lower 2 ≤ u 2 ∧ u 2 < E.outerLink.upper 2 := by rw [hEnds.1, hEnds.2.1]; exact id
    simp only [bentTrackCells, Finset.mem_union] at hu
    rcases hu with ((hx | hx) | hx) | hx
    · exact (E.outerLink.mem_finsetCells_iff u).mp hx 2
    · exact hRoom ((HalfOpenLatticeBox.mem_finsetCells_iff _ u).mp hx 2)
    · apply hRoom
      have hh := (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mp hx 2
      simpa [placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hJ] using hh
    · apply hRoom
      have hh := (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mp hx 2
      simpa [placedGridRoom, hQ] using hh
  have hW : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
  cases hs : s 2 <;>
    simp [StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox, openCornerCoordinate,
      hAxis, hs, hW] at hOuter ⊢ <;> omega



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

/-! The actual unit contact over a native arm, between its sleeve and the old exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton





private theorem nativeExitArm_transverse_coordinate {a : Site 3} {s : Fin 3 → Bool} {f L : Fin 3 → ℕ}
    {axis : Fin 3} (hL : ∀ j, f j ≤ L j) {x : Site 3} (hx : x ∈ (nativeExitArm a s f L axis).cells) :
    let y := nativeArmRoofOutward a s f x
    ∀ j ≠ (2 : Fin 3), (0 : ℤ) ≤ openCornerCoordinate a s y j ∧
      openCornerCoordinate a s y j < (openCornerReach f L j : ℤ) := by
  intro y j hj
  have hX := (((nativeExitArm a s f L axis).mem_finsetCells_iff x).mpr hx)
  rw [nativeExitArm, mem_openCornerBox] at hX
  have hv := hX j
  have hy : openCornerCoordinate a s y j = openCornerCoordinate a s x j := by
    simp [y, nativeArmRoofOutward, openCornerCoordinate, Function.update_of_ne hj]
  rw [hy]
  by_cases he : j = axis
  · subst j
    by_cases h0 : axis = 0
    · subst axis
      exact ⟨(Int.natCast_nonneg _).trans (by simpa using hv.1), by simpa using hv.2⟩
    · simp only [if_neg h0] at hv
      exact ⟨(Int.natCast_nonneg _).trans hv.1, hv.2⟩
  · have h := hv.2
    simp only [if_neg he] at hv h
    have hm : (f j : ℤ) ≤ openCornerReach f L j := by
      have h := hL j
      fin_cases j <;> simp [openCornerReach] at h ⊢
      all_goals omega
    exact ⟨hv.1, h.trans_le hm⟩

theorem nativeExitArm_roof_avoids_obstacle (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j)
    {axis : Fin 3} (hAxis : axis ≠ 2) {x : Site 3} (hx : x ∈ (nativeExitArm a s f L axis).cells) :
    nativeArmRoofOutward a s f x ∉ mode.nativeObstacle a s f L := by
  let y := nativeArmRoofOutward a s f x
  intro hy
  have hNode := mode.nativeObstacle_subset_full a s f L hL hy
  change y ∈ (openCornerArenas a s f L).fArena.finsetCells ∪ (openCornerArenas a s f L).gArena at hNode
  have hz : openCornerCoordinate a s y 2 = (f 2 : ℤ) := nativeArmRoofOutward_height a s f x
  have hX := (((nativeExitArm a s f L axis).mem_finsetCells_iff x).mpr hx)
  rw [nativeExitArm, mem_openCornerBox] at hX
  have hLow : (f 0 : ℤ) ≤ openCornerCoordinate a s y 0 ∨ (L 1 : ℤ) ≤ openCornerCoordinate a s y 1 := by
    have hKind : axis = 0 ∨ axis = 1 := by fin_cases axis <;> simp_all
    rcases hKind with h | h
    · have ht := (hX 0).1
      left
      simpa [y, nativeArmRoofOutward, openCornerCoordinate, h] using ht
    · have ht := (hX 1).1
      right
      simpa [y, nativeArmRoofOutward, openCornerCoordinate, h] using ht
  simp only [OpenCornerArenas.gArena, Finset.mem_union] at hNode
  rcases hNode with h | h | h
  · have hh : y ∈ (openCornerRect a s 0 (L 0) 0 (f 1) 0 (f 2)).finsetCells := h
    rw [mem_openCornerRect] at hh
    exact (not_lt_of_ge (le_of_eq hz.symm)) hh.2.2.2
  · have hh : y ∈ (openCornerRect a s 0 (f 0) (f 1) ((L 1 : ℤ) + f 1) 0 (f 2)).finsetCells := h
    rw [mem_openCornerRect] at hh
    exact (not_lt_of_ge (le_of_eq hz.symm)) hh.2.2.2
  · have hh : y ∈ (openCornerRect a s 0 (f 0) 0 (L 1) (f 2) (L 2)).finsetCells := h
    rw [mem_openCornerRect] at hh
    exact hLow.elim (fun h => not_lt_of_ge h hh.1.2) (fun h => not_lt_of_ge h hh.2.1.2)

/-- Every site just above a physical arm shoulder is an actual old
exterior site. The two bent tracks stay below it, the narrow delivery
columns stay beyond it horizontally, and the broad rooms start later. -/
theorem nativeExitArm_roof_mem_landingExterior_p2mProof_2edaeadf3dcf {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (wing : ℕ) (level : ℤ)
    (hAxis : ∀ t, axis t ≠ 2) (hL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hTurn : ∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t)
    (hLevel : if s 2 then level ≤ openCornerAnchor F s 2 - 1 - (f 2 : ℤ)
      else openCornerAnchor F s 2 + (f 2 : ℤ) < level) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let U := cohortCommonExterior A Finset.univ (nativeLandingChartBoxes mode F A f L s axis
      (fun t => (X t).native) (fun t => (X t).far) wing level)
    ∀ t x, x ∈ (nativeExitArm a s f L (axis t)).cells → nativeArmRoofOutward a s f x ∈ U := by
  intro a A U t x hx
  let y := nativeArmRoofOutward a s f x
  have hTrans := nativeExitArm_transverse_coordinate hL hx
  have hz : openCornerCoordinate a s y 2 = (f 2 : ℤ) := nativeArmRoofOutward_height a s f x
  have hA : y ∈ A.finsetCells := by
    apply (mem_openCornerBox a s lo hi y).mpr
    intro j
    by_cases hj : j = 2
    · subst j
      rw [hz]
      have hh : (L 2 : ℤ) + 1 ≤ hi 2 := by simpa [openCornerReach] using hHi 2
      exact ⟨(hLo 2).trans (Int.natCast_nonneg _), (Int.ofNat_le.mpr (hL 2)).trans_lt (by omega)⟩
    · exact ⟨(hLo j).trans ((hTrans j hj).1), (hTrans j hj).2.trans (by have h := hHi j; omega)⟩
  change y ∈ (U : Set (Site 3))
  rw [show (U : Set (Site 3)) = _ from nativeLandingChart_remove_exact mode F A f L s axis
    (fun t => (X t).native) (fun t => (X t).far) wing level, nativeBentChart_remove_exact]
  refine ⟨⟨(A.mem_finsetCells_iff y).mp hA, ?_⟩, ?_⟩
  · rintro (hN | ⟨u, hTrack⟩)
    · exact nativeExitArm_roof_avoids_obstacle mode a s f L hL (hAxis t) hx hN
    · have hJ : (2 : Fin 3) ≠ openCornerTurnAxis (axis u) := (openCornerTurnAxis_ne_vertical _).symm
      have hv := (X u).native.bentTrackCells_verticalBand (X u).far (openCornerTurnAxis (axis u))
        (hAxis u).symm hJ ((X u).same 2 hJ) hTrack
      have hw : ((X u).native.offset 2 : ℤ) + 3 * (T : ℤ) ≤ (f 2 : ℤ) := by
        exact_mod_cast (X u).native.transverse 2 (hAxis u).symm
      rw [hz] at hv
      exact (not_lt_of_ge hw) hv.2
  · rintro ⟨u, hu | hu⟩
    · have hh := hu 2
      have hP := hLevel
      change (if s 2 then level ≤ a 2 - 1 - (f 2 : ℤ) else a 2 + (f 2 : ℤ) < level) at hP
      cases hs : s 2 <;>
        simp [y, nativeArmRoofOutward, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at hh hP <;> omega
    · let j := openCornerTurnAxis (axis u)
      have hj : j ≠ 2 := openCornerTurnAxis_ne_vertical _
      have hh := hu j
      have hZ := (hTrans j hj).2
      have hR := hTurn u
      have hU := (X u).turn_plane
      change (if s j then (placedGridRoom T (X u).far).upper j = a j - cut u - (X u).turn
        else (placedGridRoom T (X u).far).lower j = a j + cut u + (X u).turn) at hU
      have hTurnN : (0 : ℤ) ≤ (X u).turn := Int.natCast_nonneg _
      have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg _
      have hEnd : (placedGridRoom T (X u).far).lower j ≤ y j ∧
          y j < (placedGridRoom T (X u).far).upper j := by
        simp [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore] at hh
        simp [placedGridRoom]
        omega
      change (openCornerReach f L j : ℤ) ≤ cut u at hR
      cases hs : s j
      · have hZ' : y j - a j < (openCornerReach f L j : ℤ) := by
          simpa only [openCornerCoordinate, hs, Bool.false_eq_true, if_false] using hZ
        simp only [hs, Bool.false_eq_true, if_false] at hU
        omega
      · have hZ' : a j - 1 - y j < (openCornerReach f L j : ℤ) := by
          simpa only [openCornerCoordinate, hs, if_true] using hZ
        simp only [hs, if_true] at hU
        omega



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.nativeExitArm_roof_mem_landingExterior_p2mProof_2edaeadf3dcf := @ContinuousRectangleTilings.nativeExitArm_roof_mem_landingExterior_p2mProof_2edaeadf3dcf
