-- Prove2me | Theorems.hex_5f.hex_37.Thm_ContinuousRectangleTilings_FixedApertureBentExit_exists_startingLandingPlacement_bounded_with_padded_budget
-- name    : ContinuousRectangleTilings.FixedApertureBentExit.exists_startingLandingPlacement_bounded_with_padded_budget
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:11:37.491501+00:00
-- url     : https://prove2.me/theorems/5f37d5bf-10c2-5c42-b9df-de7e79685387
-- title:
--   Padded starting placement for a bent outlet
-- statement:
--   A fixed-aperture bent outlet admits a phase-aligned starting receiver and a landing plane inside it under the stated guard and padded travel budget. The enclosing box and far receiver stay in the actual ambient region, while the starting and landing rooms retain their prescribed margin and depth.
-- source:
--   Lean project Theorems/RectangleTilingsStartingLandingPlacementNear.lean, lines 14–212. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Jointly prepared wide landing for a literal starting column. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.FixedApertureBentExit.exists_startingLandingPlacement_bounded_with_padded_budget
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
      (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ R.upper j) := by sorry
