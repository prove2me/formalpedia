-- Prove2me | solution 1 for ContinuousRectangleTilings.FixedApertureBentExit.startingNode_omissions_fit
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:06:07.46518+00:00
-- url     : https://prove2.me/submissions/dcb76e0e-7e3f-4bf1-a1e4-55d415caae84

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_a3.hex_d6.Def_RectangleTilingsStartingStreamEnclosure
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_40.hex_b0.Def_RectangleTilingsCohortPhysicalPlacement
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Theorems.hex_2d.hex_81.Thm_ContinuousRectangleTilings_OpenCornerExteriorMode_nativeObstacle_eq_terminals_union_arms
import Theorems.hex_33.hex_6a.Thm_ContinuousRectangleTilings_FixedApertureBentExit_track_subset_guard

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





end ContinuousRectangleTilings

end

/-! The starting collar fits before the actual native G escape. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Every one of the literal seven G-path boxes is beyond y = L_y.
In particular widening the late room cannot enter an early collar
when the actual outward span pays for the widening. -/
theorem FixedApertureBentExit.startingPathBox_outward
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (hWing : wing ≤ X.native.span) (k : Fin 7) :
    let a := openCornerAnchor F s
    let B := X.nativePathBox R wing plane k
    if s 1 then B.upper 1 ≤ a 1 - (L 1 : ℤ) else a 1 + (L 1 : ℤ) ≤ B.lower 1 := by
  intro a B
  have hTurn : openCornerTurnAxis (1 : Fin 3) = 0 := by decide
  have hSame : X.far 1 = X.native.site 1 := X.same 1 (by rw [hTurn]; decide)
  have hRoom := X.farRoom_outward_near (by decide : (1 : Fin 3) ≠ 2) 1 (by decide)
  have hT := Int.natCast_nonneg T
  have hf := Int.natCast_nonneg (f 1)
  have hSpan := Int.ofNat_le.mpr hWing
  change (if s 1 then (placedGridRoom T X.far).upper 1 = a 1 - ((openCornerReach f L 1 : ℤ) + X.native.span)
    else (placedGridRoom T X.far).lower 1 = a 1 + ((openCornerReach f L 1 : ℤ) + X.native.span)) at hRoom
  cases hs : s 1 <;>
    simp only [hs, Bool.false_eq_true, if_false, if_true, placedGridRoom,
      openCornerReach, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_add] at hRoom ⊢
  all_goals
    fin_cases k <;>
      simp [B, FixedApertureBentExit.nativePathBox, StackedPhysicalExit.literalArmCore,
        StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox, openCornerReach,
        placedGridBend, nativeDeliveryColumn, nativeLandingRoom, HalfOpenLatticeBox.axisSlab,
        hTurn, placedGridRoom, placedGridCore, hs, ← hSame, Nat.cast_add, a] at hRoom ⊢ <;> omega

/-- The full expanded G terminal and its continuation are physically
disjoint. The continuation also keeps the claimed clearance from
the actual persistent F on the original absorption-normal axis. -/
theorem FixedApertureBentExit.startingCollar_disjoint_and_clear
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (hWing : wing ≤ X.native.span)
    (w u : Fin 2 → ℕ) (clearance : ℤ)
    (hY : f 1 + w 0 ≤ L 1) (hClear : clearance ≤ (L 1 : ℤ) - f 1) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    (∀ p, Disjoint (C.upperPiece p).finsetCells (X.nativePathCore R wing plane)) ∧
      ∀ k, (X.nativePathBox R wing plane k).SeparatedBy C.original.footprint clearance := by
  intro C
  let a := openCornerAnchor F s
  let B := X.nativePathBox R wing plane
  have hOut (k : Fin 7) : if s 1 then (B k).upper 1 ≤ a 1 - (L 1 : ℤ)
      else a 1 + (L 1 : ℤ) ≤ (B k).lower 1 := X.startingPathBox_outward R wing plane hWing k
  have hBefore (p : Fin 5) {x : Site 3} (hx : x ∈ (C.upperPiece p).finsetCells) :
      openCornerCoordinate a s x 1 < L 1 := by
    change openCornerCoordinate (openCornerAnchor F s) s x 1 < L 1
    have hy := Int.ofNat_le.mpr hY
    have hw := Int.natCast_nonneg (w 0)
    fin_cases p <;>
      simp [C, StartingColumnCollar.upperPiece, StartingColumnCollar.face, StartingColumnCollar.corner,
        StartingColumnCollar.far, mem_openCornerRect, Nat.cast_add] at hx <;> omega
  refine ⟨?_, ?_⟩
  · intro p
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [← X.nativePathBox_cover R wing plane] at hy
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hy
    have h1 := ((B k).mem_finsetCells_iff x).mp hk 1
    have h2 := hOut k
    have h3 := hBefore p hx
    cases hs : s 1 <;> simp [hs, openCornerCoordinate] at h2 h3 <;> omega
  · intro k
    refine ⟨1, ?_⟩
    have hh := hOut k
    cases hs : s 1 <;>
      simp [C, a, B, StartingColumnCollar.original, openCornerArenas, openCornerRect, openCornerBox, hs] at hh ⊢ <;>
      omega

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

/-! Read the literal original footprint and periodic carrier from each actual native enclosure. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags



/-- All of the physical carrier fits the actual inner native node.
The two grown base coordinates use the literal selected M-lengths. -/
theorem openCornerCarrier_nested_nativeNode
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (lo hi : Site 3)
    (hFL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) ≤ hi j) :
    (openCornerArenas a s f L).carrier.IsNestedIn (openCornerBox a s lo hi) := by
  intro j
  have h₁ := hLo j
  have h₂ := hHi j
  have h₃ := hFL j
  fin_cases j
  · cases hs : s 0 <;>
      simp [openCornerArenas, openCornerRect, openCornerBox, openCornerReach, hs] at h₁ h₂ h₃ ⊢ <;> omega
  · cases hs : s 1 <;>
      simp [openCornerArenas, openCornerRect, openCornerBox, openCornerReach, hs] at h₁ h₂ h₃ ⊢ <;> omega
  · cases hs : s 2 <;>
      simp [openCornerArenas, openCornerRect, openCornerBox, openCornerReach, hs] at h₁ h₂ h₃ ⊢ <;> omega



end ContinuousRectangleTilings

end

/-! Actual direct-stream guards stay in their own prepared native enclosure. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

namespace StartingColumnCollar



/-- The whole direct support uses the three actual chosen offsets. -/
theorem directBase_subset_extent (C : StartingColumnCollar) (hSame : C.extensionWidth 0 = C.extensionWidth 1) :
    C.directBase ⊆ (openCornerBox C.anchor C.reflected 0 (fun j => (C.directExtent j : ℤ))).finsetCells := by
  intro x hx
  rw [mem_openCornerBox]
  intro j
  fin_cases j <;>
    simp [directBase, face, corner, mem_openCornerRect, directExtent, Nat.cast_add, ← hSame] at hx ⊢ <;> omega



end StartingColumnCollar



end ContinuousRectangleTilings

end

/-! Every actual omitted starting-collar component fits its selected native enclosure. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The direct collar, parked footprint, trimmed G and protected path
are contained in precisely the same rounded native node and the
protected path avoids all three physical pieces. -/
theorem FixedApertureBentExit.startingNode_omissions_fit_p2mProof_ee91fe00ae17
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (lo hi : Site 3) (wing fat : ℕ) (plane : ℤ) (w u : Fin 2 → ℕ)
    (hT : 0 < T) (hTurn : 0 < turnMargin) (hPad : fat ≤ pad) (hFT : fat ≤ T)
    (hFoot : fat ≤ f 1) (hX : f 0 + fat ≤ L 0) (hFL : ∀ j, f j ≤ L j)
    (hSpan : 0 < X.native.span) (hWing : wing ≤ X.native.span) (hCut : 0 ≤ cut)
    (hTurnFit : cut + X.turn + 3 * (T : ℤ) ≤ (openCornerReach f L 0 : ℤ) + extra)
    (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, (openCornerPaddedReach f L extra j : ℤ) ≤ hi j)
    (hY : f 1 + w 0 ≤ L 1) (hZ : f 2 + w 1 ≤ L 2)
    (hU : f 0 + u 0 ≤ L 0) (hSame : u 0 = u 1) :
    let a := openCornerAnchor F s
    let R := openCornerBox a s lo hi
    let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
    let path := X.nativePathCore R wing plane
    let land := nativeLandingRoom R T wing X.far (s 2) plane
    let before := nativeBeforeLanding R (s 2) plane
    R.lower 2 ≤ plane → plane ≤ R.upper 2 →
    (placedGridRoom T X.far).IsNestedIn before →
    (∀ j ≠ (2 : Fin 3), R.lower j ≤ land.lower j ∧ land.upper j ≤ R.upper j) →
    ((C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) ∪ path) ⊆ R.finsetCells ∧
    Disjoint (C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) path := by
  intro a R C path land before hPlaneLo hPlaneHi hRoom hLand
  let mode := OpenCornerExteriorMode.startingParked
  let axis : Unit → Fin 3 := fun _ => 1
  let Y : ∀ i : Unit, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis i) cut := fun _ => X
  have hAxis (i : Unit) : axis i ≠ 2 := by decide
  have hMode (j : Fin 3) : mode.hasExit j ↔ ∃ t : Unit, axis t = j := by
    fin_cases j <;> simp [mode, axis, OpenCornerExteriorMode.hasExit]
  have hReach (j : Fin 3) : (openCornerReach f L j : ℤ) ≤ hi j := by
    apply le_trans _ (hHi j)
    have h := Int.natCast_nonneg extra
    by_cases hj : j = 2
    · simp [openCornerPaddedReach, hj]
    · simp [openCornerPaddedReach, hj]
  have hBefore : before.IsNestedIn R := nativeBeforeLanding_nested R (s 2) plane (fun j => by
    have hw := openCornerBox_width a s lo hi j
    have ha := hReach j
    have hl := hLo j
    have hn := Int.natCast_nonneg (openCornerReach f L j)
    change R.upper j - R.lower j = hi j - lo j at hw
    omega) hPlaneLo hPlaneHi
  have hPath : path ⊆ R.finsetCells := by
    apply X.nativePathCore_subset_enclosure R wing plane _ hBefore hRoom
      (nativeLandingRoom_nested R T wing X.far (s 2) plane hPlaneLo hPlaneHi hLand)
    intro x hx
    have hOld := nativePath_enter_subset_old banned mode F f L s axis (fun _ => cut) Y fat hFT hPad hFoot hX hFL hMode () hx
    have hHull := nativeOldBand_subset_paddedHull banned mode F f L s axis (fun _ => cut) Y
      hT hTurn hAxis hFL (fun _ => hSpan) (fun _ => hCut) (fun _ => hTurnFit) hOld
    apply (R.mem_finsetCells_iff _).mpr
    intro j
    have hh := hHull j
    have hp := hHi j
    have hl := hLo j
    change (openCornerHull a s (openCornerPaddedReach f L extra)).lower j ≤ x j ∧
      x j < (openCornerHull a s (openCornerPaddedReach f L extra)).upper j at hh
    cases hs : s j <;> simp [R, openCornerHull, openCornerBox, hs] at hh ⊢ <;> omega
  have hCar := openCornerCarrier_nested_nativeNode a s f L lo hi hFL hLo hReach
  have hPartition := openCornerArenas_partitions a s f L hFL
  have hTerm (p : Site 3) (hp : p ∈ C.remainingG) : p ∈ R.finsetCells := by
    have h := Finset.mem_union_right C.directInput hp
    rw [C.directInput_union_remainingG hY hZ] at h
    change p ∈ (openCornerArenas a s f L).gTerminal at h
    rw [hPartition.gTerminal_eq] at h
    exact hCar.finsetCells_subset (Finset.mem_sdiff.mp h).1
  have hD : C.directBase ⊆ R.finsetCells := by
    intro x hx
    have hs := C.directBase_subset_extent hSame hx
    rw [mem_openCornerBox] at hs ⊢
    intro j
    have hw : (C.directExtent j : ℤ) ≤ (openCornerReach f L j : ℤ) := by
      fin_cases j <;> simp [C, StartingColumnCollar.directExtent, openCornerReach, Nat.cast_add] <;> omega
    exact ⟨(hLo j).trans (hs j).1, (hs j).2.trans_le (hw.trans (hReach j))⟩
  have hF : C.original.footprint.finsetCells ⊆ R.finsetCells :=
    hPartition.footprint_inCarrier.trans hCar.finsetCells_subset
  have hClear := X.startingCollar_disjoint_and_clear R wing plane hWing w u 0 hY (by
    have h := Int.ofNat_le.mpr (hFL 1)
    omega)
  have hFootPath : Disjoint C.original.footprint.finsetCells path := by
    change Disjoint C.original.footprint.finsetCells (X.nativePathCore R wing plane)
    rw [← X.nativePathBox_cover R wing plane]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp ((hClear.2 k).disjoint_finsetCells le_rfl) hk hx
  refine ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset hF hD) hTerm) hPath, ?_⟩
  exact Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hFootPath, Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hClear.1 0, hClear.1 1⟩, hClear.1 2⟩⟩,
      Finset.disjoint_union_left.mpr ⟨hClear.1 3, hClear.1 4⟩⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.FixedApertureBentExit.startingNode_omissions_fit_p2mProof_ee91fe00ae17 := @ContinuousRectangleTilings.FixedApertureBentExit.startingNode_omissions_fit_p2mProof_ee91fe00ae17
