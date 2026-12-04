-- Prove2me | Theorems.hex_86.hex_72.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_compiledStartingReceiver_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_compiledStartingReceiver_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:49:13.431053+00:00
-- url     : https://prove2.me/theorems/86724ab7-16fb-55ef-902b-df880754d23b
-- title:
--   Compiled positive receiver at a starting node
-- statement:
--   A starting node with a fixed-aperture bent track and the stated free-face geometry gives a positive exterior receiver. Its output has the requested axis, orientation and height, its transverse frame stays in the allowed receiver, and its charge cancels the actual residual starting region.
-- source:
--   Lean project Theorems/RectangleTilingsCompiledStartingReceiver.lean, lines 15–181. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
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
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_f8.hex_7b.Def_RectangleTilingsStartingCollarLandingChart
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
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
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Compile the literal projected starting node through its assigned outer receiver face. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_compiledStartingReceiver_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
        {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
        {s : Fin 3 → Bool} {cut : ℤ}
        (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
        (w u : Fin 2 → ℕ) (lo hi : Site 3) (wing : ℕ) (level : ℤ)
        (freeWindow receiver : HalfOpenLatticeBox 3),
      let anchor := openCornerAnchor F s
      let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
      let R := openCornerBox anchor s lo hi
      let box := X.startingLandingBoxes w u R wing level
      let levels := bentTrackChartLevels R box
      let U := cohortCommonExterior R Finset.univ box
      let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
        (fun _ => X.native) (fun _ => X.far) wing level
      let domain := cohortCommonExterior R Finset.univ plain
      let arm := nativeExitArm anchor s f L 1
      let sleeve := arm.finsetCells \ X.native.literalArmCore.finsetCells
      let ext := (C.extension 0).finsetCells ∪ (C.extension 1).finsetCells
      let V := (domain ∪ sleeve) \ ext
      let before := nativeBeforeLanding R (s 2) level
      let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) ∪
        (X.native.bentTrackCells X.far 0 : Set (Site 3))
      let raw (j : Fin 3) := nativeRawPhysicalLevels anchor s f L j
      let oldLevels (j : Fin 3) := bentTrackChartLevels R plain j ∪ raw j
      u 0 = u 1 → (M : ℕ) ∣ u 0 →
      (∀ k j, (periodicFat : ℤ) ≤ (C.wrapperRemainder k).upper j - (C.wrapperRemainder k).lower j) →
      0 < T → 0 < X.native.span → fat ≤ T → fat ≤ pad → fat ≤ f 1 → f 0 + fat ≤ L 0 →
      (∀ j, f j ≤ L j) → (∀ j, 0 < f j) → (∀ j, lo j ≤ 0) →
      (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) → f 1 + w 0 ≤ L 1 → f 2 + w 1 ≤ L 2 →
      (∀ j, ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) + 1 ≤ hi j) →
      (if s 2 then level + (f 2 : ℤ) + w 1 + 1 ≤ anchor 2 else anchor 2 + (f 2 : ℤ) + w 1 < level) →
      (openCornerReach f L 0 : ℤ) ≤ cut →
      (∀ k, R.lower k + 1 ≤ (placedGridRoom T X.native.site).lower k ∧
        (placedGridRoom T X.native.site).upper k + 1 ≤ R.upper k) →
      (∀ k, R.lower k + 1 ≤ (placedGridRoom T X.far).lower k ∧
        (placedGridRoom T X.far).upper k + 1 ≤ R.upper k) →
      (∀ x ∈ old, if s 2 then level + 1 ≤ x 2 else x 2 + 1 < level) →
      R.lower 2 < level → level < R.upper 2 →
      (∀ j ≠ (2 : Fin 3), R.lower j < (nativeLandingRoom R T wing X.far (s 2) level).lower j ∧
        (nativeLandingRoom R T wing X.far (s 2) level).upper j < R.upper j) →
      (placedGridRoom T X.far).IsNestedIn before →
      (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
      Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old →
      (∀ j x y, x ∈ oldLevels j → y ∈ oldLevels j → x < y → (fat : ℤ) ≤ y - x) →
      (∀ j p, p ∈ oldLevels j → (fat : ℤ) <
        |physicalChartCut anchor s j ((f j : ℤ) + (![u 0, w 0, w 1] : Fin 3 → ℕ) j) - p|) →
      (∀ x ∈ levels 2, if s 2 then R.lower 2 < x → ((a * M + gap : ℕ) : ℤ) ≤ x - R.lower 2
        else x < R.upper 2 → ((a * M + gap : ℕ) : ℤ) ≤ R.upper 2 - x) →
      (∀ t, if s 0 then R.lower 0 < (box t).lower 0 else (box t).upper 0 < R.upper 0) →
      freeWindow.IsNestedIn R → (∀ j, freeWindow.lower j < freeWindow.upper j) →
      (if s 2 then freeWindow.lower 2 = R.lower 2 else freeWindow.upper 2 = R.upper 2) →
      (∀ x ∈ freeWindow.finsetCells, (if s 2 then x 2 = R.lower 2 else x 2 + 1 = R.upper 2) → x ∈ U) →
      (∀ j ≠ (2 : Fin 3), (((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
        min (freeWindow.upper j) (receiver.upper j) - max (freeWindow.lower j) (receiver.lower j)) →
      ∃ Y : ExteriorReceiver P M a K gap R,
        Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = height ∧
        (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
          Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
        FiniteRegionTiling P (V ∪ Y.output) ∧ finiteRegionCharge P Y.output = -finiteRegionCharge P V := by sorry
