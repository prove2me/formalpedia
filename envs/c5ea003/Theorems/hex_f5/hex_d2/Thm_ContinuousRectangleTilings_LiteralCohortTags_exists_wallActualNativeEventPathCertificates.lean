-- Prove2me | Theorems.hex_f5.hex_d2.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_wallActualNativeEventPathCertificates
-- name    : ContinuousRectangleTilings.LiteralCohortTags.exists_wallActualNativeEventPathCertificates
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:14:17.810856+00:00
-- url     : https://prove2.me/theorems/f5d20289-0b02-565d-94c4-c63cb076a59e
-- title:
--   Literal native path certificates for wall events
-- statement:
--   At every native slot of an actual wall event, the supplied bent exit and delivery geometry give a core cover of the literal native path and a wall-eligible auxiliary branch. Its input is the actual trimmed slot region and its output is the prescribed landing room.
-- source:
--   Lean project Theorems/RectangleTilingsWallActualNativeEventCertificates.lean, lines 25–151. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_82.hex_bf.Def_RectangleTilingsJointNativeOwnerReceivers
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_de.hex_de.Def_RectangleTilingsStartingCollarTrimmedInput
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_f8.hex_7b.Def_RectangleTilingsStartingCollarLandingChart
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_59.hex_d1.Def_RectangleTilingsOrdinaryNativeOwnerNode
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_b1.hex_d4.Def_RectangleTilingsActualEventCountBudget
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal scheduled-event slots carry wall-eligible, unshifted upper charts. -/
set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 17500
noncomputable section

section
namespace ContinuousRectangleTilings.LiteralCohortTags
end ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.LiteralCohortTags.exists_wallActualNativeEventPathCertificates {ι J : Type} [Fintype J]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (F R : ↥S → HalfOpenLatticeBox 3) (f L : ↥S → Fin 3 → ℕ) (s : ↥S → Fin 3 → Bool)
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
    (cut : Slot S level len start top → ℤ) :
    let I := Slot S level len start top
    let own := eventOwner S level len start top
    let dir := LiteralCohortTags.axis S level len start top
    ∀ (X : ∀ t : I, FixedApertureBentExit J banned T pad minSpan turnMargin extra
      (F (own t)) (f (own t)) (L (own t)) (s (own t)) (dir t) (cut t))
      (A : ι → OpenCornerArenas)
      (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
      (M fat width wing reserve : ℕ) (plane : ↥S → ℤ),
      let a (v : ↥S) := openCornerAnchor (F v) (s v)
      let mode (v : ↥S) := eventMode S level len start top v.val
      let Jv (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
      let Y (v : ↥S) (t : Jv v) := transportNativeOwnerExit X
        ((mem_nativeNodeSlots S level len start top).mp t.property)
      let old (v : ↥S) := ((mode v).nativeObstacle (a v) (s v) (f v) (L v) : Set (Site 3)) ∪
        {x | ∃ t : Jv v, x ∈ (Y v t).native.bentTrackCells (Y v t).far (openCornerTurnAxis (dir t.val))}
      let before (v : ↥S) := nativeBeforeLanding (R v) (s v 2) (plane v)
      let path (t : I) := (X t).nativePathCore (R (own t)) wing (plane (own t))
      let foot (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      (∀ v, A v.val = openCornerArenas (a v) (s v) (f v) (L v)) →
      (∀ i, let v := own i.val
        C i = ⟨a v, s v, f v, L v, (C i).collarWidth, (C i).extensionWidth⟩) →
      M ∣ T → M ∣ wing → max fat width ≤ T → max fat width ≤ pad →
      (∀ v j, max fat width ≤ f v j ∧ f v j + max fat width ≤ L v j) →
      max fat width ≤ turnMargin → (∀ t, max fat width ≤ (X t).native.span) →
      (∀ v x, x ∈ old v → if s v 2 then plane v ≤ x 2 else x 2 < plane v) →
      (∀ v (t : Jv v), Disjoint (nativeDeliveryCollar (before v) T (Y v t).far (s v 2)).cells (old v)) →
      (∀ v (t : Jv v), ((max fat width : ℕ) : ℤ) ≤
        (nativeDeliveryEnd (before v) T (Y v t).far (s v 2)).2 -
          (nativeDeliveryEnd (before v) T (Y v t).far (s v 2)).1) →
      (∀ v, if s v 2 then ((max fat width : ℕ) : ℤ) ≤ plane v - (R v).lower 2
        else ((max fat width : ℕ) : ℤ) ≤ (R v).upper 2 - plane v) →
      (∀ i, f (own i.val) 1 + (C i).collarWidth 0 + fat ≤ L (own i.val) 1) →
      (∀ i, f (own i.val) 2 + (C i).collarWidth 1 + fat ≤ L (own i.val) 2) →
      reserve < fat → (∀ t, (reserve : ℤ) < cut t) →
      (∀ v j, if s v j then a v j = B.upper j ∨ a v j < B.upper j - (reserve : ℤ)
        else a v j = B.lower j ∨ B.lower j + (reserve : ℤ) < a v j) →
      (∀ v j, if s v j then B.lower j + (reserve : ℤ) < (R v).lower j else (R v).upper j < B.upper j - (reserve : ℤ)) →
      (∀ t j, j ≠ (2 : Fin 3) → let S := nativeLandingRoom (R (own t)) T wing (X t).far (s (own t) 2) (plane (own t))
        B.lower j + (reserve : ℤ) < S.lower j ∧ S.upper j < B.upper j - (reserve : ℤ)) →
      (∀ v p, ((openCornerArenas (a v) (s v) (f v) (L v)).terminalBoxes p).IsNestedIn (R v)) →
      (∀ t, path t ⊆ (R (own t)).finsetCells) →
      ∀ t : I, Nonempty (CohortCoreCover M width (path t)) ∧
        ∃ N : NativeAuxiliaryBranch fat (slotTrimmedInput S level len start top foot carrier C t)
          (path t) (nativeLandingRoom (R (own t)) T wing (X t).far (s (own t) 2) (plane (own t))),
          (∀ p, EarlyWallReserve.EligibleBox B (N.chart.cell p) reserve) ∧
          ∀ p, EarlyWallReserve.EligibleBox B (N.inputChart.box p) reserve := by sorry
