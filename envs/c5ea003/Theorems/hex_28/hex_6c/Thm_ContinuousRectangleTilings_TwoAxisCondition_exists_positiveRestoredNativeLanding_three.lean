-- Prove2me | Theorems.hex_28.hex_6c.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveRestoredNativeLanding_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRestoredNativeLanding_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:17:42.127648+00:00
-- url     : https://prove2.me/theorems/286c79c5-c718-50d4-a1a4-a607d6533ce5
-- title:
--   A positive native landing that restores the arm sleeves
-- statement:
--   For a three-dimensional palette satisfying the two-axis condition, a native landing with the prescribed exits, mesh and free-window overlap admits an outgoing receiver in the assigned room. The theorem tiles the exact local exterior, the sleeves around the original arms and the outgoing receiver cells together. The outgoing charge cancels the charge of that restored region.
-- source:
--   Lean project Theorems/RectangleTilingsRestoredPositiveNativeLanding.lean, lines 15–188. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and positive local geometry (lines 194–204).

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
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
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

/-! Positive native exterior with the original F/G lateral sleeves restored. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRestoredNativeLanding_three {P : Finset (Box 3)}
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
        FiniteRegionTiling P (V ∪ Y.output) ∧ finiteRegionCharge P Y.output = -finiteRegionCharge P V := by sorry
