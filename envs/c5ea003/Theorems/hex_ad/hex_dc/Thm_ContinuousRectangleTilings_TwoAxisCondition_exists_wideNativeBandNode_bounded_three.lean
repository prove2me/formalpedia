-- Prove2me | Theorems.hex_ad.hex_dc.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_wideNativeBandNode_bounded_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_wideNativeBandNode_bounded_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:50:20.076684+00:00
-- url     : https://prove2.me/theorems/addcbdcf-0585-5ffb-b935-78c9b50df078
-- title:
--   A bounded native receiver with a positive local fill
-- statement:
--   For a three-dimensional palette satisfying the two-axis condition, at most two prepared transverse exit paths with the stated phase and clearance bounds admit a common bounded enclosure and an internal delivery plane. The theorem preserves the native terminals and whole paths. Given a sufficiently overlapping neighboring receiver box, it supplies an outlet with the opposite charge and a positive local tiling.
-- source:
--   Lean project Theorems/RectangleTilingsWideNativeBandNode.lean, lines 17–290. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and contact geometry (lines 194–204).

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
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Build the rounded literal native node and its positive projected receiver. -/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 17000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_wideNativeBandNode_bounded_three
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
          FiniteRegionTiling Q ((U ∪ sleeves) ∪ Y.output) ∧ finiteRegionCharge Q Y.output = -finiteRegionCharge Q (U ∪ sleeves) := by sorry
