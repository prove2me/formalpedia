-- Prove2me | solution 1 for ContinuousRectangleTilings.FixedApertureBentExit.exists_startingLandingFatChart
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:18:27.850388+00:00
-- url     : https://prove2.me/submissions/149d0c30-897a-4877-aae6-86cfb3e5ed08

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
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_f8.hex_7b.Def_RectangleTilingsStartingCollarLandingChart
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Theorems.hex_56.hex_5e.Thm_ContinuousRectangleTilings_FixedApertureBentExit_startingWrapperExterior_connected
import Theorems.hex_59.hex_f0.Thm_ContinuousRectangleTilings_nativeLandingRooms_exterior_connected
import Theorems.hex_32.hex_c1.Thm_ContinuousRectangleTilings_exists_wideMarkedExteriorGrid_with_cells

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

/-! The literal wide-landing grid with the reserved starting-column wrapper. -/
set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton





/-- The broad private landing shares the original room and keeps the
wrapped exterior connected. The chart has a uniform number of cells
and records every literal cut, including the wrapper. -/
theorem FixedApertureBentExit.exists_startingLandingFatChart_p2mProof_335e3710a6bb
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (lo hi : Site 3) (wing fat : ℕ) (level : ℤ)
    (hT : 0 < T) (hSpan : 0 < X.native.span) (hFat : 0 < fat)
    (hL : ∀ j, f j ≤ L j) (hf : ∀ j, 0 < f j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hY : f 1 + w 0 ≤ L 1) (hZ : f 2 + w 1 ≤ L 2)
    (hW : ∀ j, ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) + 1 ≤ hi j)
    (hLevel : if s 2 then level + (f 2 : ℤ) + w 1 + 1 ≤ openCornerAnchor F s 2
      else openCornerAnchor F s 2 + (f 2 : ℤ) + w 1 < level)
    (room : Fin 3 → ℕ) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let boxes := X.startingLandingBoxes w u A wing level
    let levels := bentTrackChartLevels A boxes
    let U := cohortCommonExterior A Finset.univ boxes
    let before := nativeBeforeLanding A (s 2) level
    let old := (OpenCornerExteriorMode.startingParked.nativeObstacle a s f L : Set (Site 3)) ∪
      (X.native.bentTrackCells X.far 0 : Set (Site 3))
    (∀ k, A.lower k + 1 ≤ (placedGridRoom T X.native.site).lower k ∧
      (placedGridRoom T X.native.site).upper k + 1 ≤ A.upper k) →
    (∀ k, A.lower k + 1 ≤ (placedGridRoom T X.far).lower k ∧
      (placedGridRoom T X.far).upper k + 1 ≤ A.upper k) →
    (∀ x ∈ old, if s 2 then level + 1 ≤ x 2 else x 2 + 1 < level) →
    A.lower 2 < level → level < A.upper 2 →
    (∀ j ≠ (2 : Fin 3), A.lower j < (nativeLandingRoom A T wing X.far (s 2) level).lower j ∧
      (nativeLandingRoom A T wing X.far (s 2) level).upper j < A.upper j) →
    (placedGridRoom T X.far).IsNestedIn before →
    (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
    Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old →
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) →
    (∀ j x, x ∈ levels j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x) →
    (∀ t, if s 0 then A.lower 0 < (boxes t).lower 0 else (boxes t).upper 0 < A.upper 0) →
    ∃ C : ExteriorFatChart fat U, C.count ≤ (22 * 22) ^ 3 ∧
      (∀ t, (C.cell t).IsGridCell levels) ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn A ∧
        (∀ j, if s j then (C.cell v).lower j = A.lower j else (C.cell v).upper j = A.upper j) ∧
        (∀ j, (room j : ℤ) ≤ (C.cell v).upper j - (C.cell v).lower j) := by
  intro a A boxes levels U before old hNear hFar hOldBand hCutL hCutU hSide hRoom hDepth hSafe hGap hWide hBefore
  classical
  let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
  let W := (C.freeWrapper.finsetCells : Set (Site 3))
  let obs := old ∪ W
  have hPos (j : Fin 3) : A.lower j < A.upper j := by
    have hl := hLo j
    have hh := hHi j
    have hp := Int.natCast_nonneg (openCornerReach f L j)
    rw [← sub_pos, openCornerBox_width]
    omega
  have hBase : RegionPathConnected WireGridAdjacent (A.cells \ obs) := by
    have hh := X.startingWrapperExterior_connected w u lo hi hT hSpan hL hf hLo hHi hY hZ hW hNear hFar
    have hObs : obs = (OpenCornerExteriorMode.startingParked.nativeObstacle a s f L : Set (Site 3)) ∪
        (W ∪ (X.native.bentTrackCells X.far 0 : Set (Site 3))) := by
      ext x
      simp only [obs, old, Set.mem_union]
      tauto
    rw [hObs]
    exact hh
  have hCoords {x : Site 3} (hx : x ∈ W) :
      openCornerCoordinate a s x 1 < ((f 1 + w 0 : ℕ) : ℤ) ∧
      openCornerCoordinate a s x 2 < ((f 2 + w 1 : ℕ) : ℤ) := by
    change x ∈ C.freeWrapper.finsetCells at hx
    simp only [C, StartingColumnCollar.freeWrapper, mem_openCornerRect] at hx
    exact ⟨hx.2.1.2, hx.2.2.2⟩
  have hBand (x : Site 3) (hx : x ∈ obs) : if s 2 then level + 1 ≤ x 2 else x 2 + 1 < level := by
    rcases hx with hx | hx
    · exact hOldBand x hx
    · have hZ' := (hCoords hx).2
      have hp := hLevel
      change (if s 2 then level + (f 2 : ℤ) + w 1 + 1 ≤ a 2 else a 2 + (f 2 : ℤ) + w 1 < level) at hp
      cases hs : s 2 <;> simp [hs, openCornerCoordinate, Nat.cast_add] at hZ' hp ⊢ <;> omega
  have hOwn : (placedGridRoom T X.far).cells ⊆ obs := by
    intro x hx
    apply Or.inl
    apply Or.inr
    exact Finset.mem_union_right _ (((placedGridRoom T X.far).mem_finsetCells_iff x).mpr hx)
  have hSafeW : Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells W := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : (placedGridRoom T X.far).lower 1 ≤ x 1 ∧ x 1 < (placedGridRoom T X.far).upper 1 := by
      simpa [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab] using hx 1
    have hy' := (hCoords hy).1
    have hg := Int.ofNat_le.mpr hY
    have hm := Int.natCast_nonneg X.native.span
    have hReach := Int.natCast_nonneg (f 1)
    have hOut := X.farRoom_outward_near (by decide : (1 : Fin 3) ≠ 2) 1 (by decide)
    cases hs : s 1 <;>
      simp [a, hs, openCornerCoordinate, openCornerReach, Nat.cast_add] at hy' hOut hg <;> omega
  have hSafe' : Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells obs :=
    Set.disjoint_left.mpr fun _ hx ho => ho.elim (Set.disjoint_left.mp hSafe hx) (Set.disjoint_left.mp hSafeW hx)
  have hLand := nativeLandingRooms_exterior_connected ({()} : Finset Unit) A T wing (s 2) level
    (fun _ => X.far) obs hT hBase hBand ⟨hCutL, hCutU⟩ (fun j => (hPos j).le)
    (fun _ _ => hSide) (by simp [Set.Pairwise]) (fun _ _ => hRoom) (fun _ _ => hDepth)
    (fun _ _ => hOwn) (fun _ _ => hSafe') (by simp [Set.Pairwise])
  let plain := nativeLandingChartBoxes .startingParked F A f L s (fun _ : Unit => (1 : Fin 3))
    (fun _ => X.native) (fun _ => X.far) wing level
  have hSplit : (U : Set (Site 3)) = (cohortCommonExterior A Finset.univ plain : Set (Site 3)) \ W := by
    ext x
    simp only [U, cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Set.mem_diff]
    constructor
    · rintro ⟨ha, hn⟩
      exact ⟨⟨ha, fun ⟨t, ht⟩ => hn ⟨Sum.inr t, ht⟩⟩, fun hw => hn ⟨Sum.inl (), hw⟩⟩
    · rintro ⟨⟨ha, hn⟩, hw⟩
      refine ⟨ha, ?_⟩
      rintro ⟨t | t, ht⟩
      · exact hw ht
      · exact hn ⟨t, ht⟩
  have hPlain : (cohortCommonExterior A Finset.univ plain : Set (Site 3)) =
      (A.cells \ old) \ {x | x ∈ (nativeLandingRoom A T wing X.far (s 2) level).cells ∨
        x ∈ (nativeDeliveryColumn before T X.far (s 2)).cells} := by
    change (cohortCommonExterior A Finset.univ (nativeLandingChartBoxes .startingParked F A f L s
      (fun _ : Unit => (1 : Fin 3)) (fun _ => X.native) (fun _ => X.far) wing level) : Set (Site 3)) = _
    rw [nativeLandingChart_remove_exact, nativeBentChart_remove_exact]
    have hTurn : openCornerTurnAxis (1 : Fin 3) = 0 := by decide
    simp only [hTurn, exists_const]
    rfl
  have hConnected : RegionPathConnected WireGridAdjacent (U : Set (Site 3)) := by
    rw [hSplit, hPlain]
    have hExact : ((A.cells \ old) \ {x | x ∈ (nativeLandingRoom A T wing X.far (s 2) level).cells ∨
        x ∈ (nativeDeliveryColumn before T X.far (s 2)).cells}) \ W =
        (A.cells \ obs) \ {x | ∃ t ∈ ({()} : Finset Unit),
          x ∈ (nativeLandingRoom A T wing ((fun _ : Unit => X.far) t) (s 2) level).cells ∨
          x ∈ (nativeDeliveryColumn before T ((fun _ : Unit => X.far) t) (s 2)).cells} := by
      ext x
      simp only [obs, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, Finset.mem_singleton, true_and, exists_const]
      tauto
    exact hExact.symm ▸ hLand
  have hCard : Fintype.card StartingLandingIndex ≤ 10 := by simp [StartingLandingIndex]
  exact exists_wideMarkedExteriorGrid_with_cells A boxes s fat room hFat 10 hCard hGap hWide hBefore hPos hConnected

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.FixedApertureBentExit.exists_startingLandingFatChart_p2mProof_335e3710a6bb := @ContinuousRectangleTilings.FixedApertureBentExit.exists_startingLandingFatChart_p2mProof_335e3710a6bb
