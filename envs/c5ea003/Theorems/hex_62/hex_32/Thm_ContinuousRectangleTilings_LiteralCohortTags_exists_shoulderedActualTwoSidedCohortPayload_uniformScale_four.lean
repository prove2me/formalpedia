-- Prove2me | Theorems.hex_62.hex_32.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_shoulderedActualTwoSidedCohortPayload_uniformScale_four
-- name    : ContinuousRectangleTilings.LiteralCohortTags.exists_shoulderedActualTwoSidedCohortPayload_uniformScale_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:43:10.981685+00:00
-- url     : https://prove2.me/theorems/6232e165-d808-58f5-9cca-2be484febd79
-- title:
--   Shouldered array and core data at an actual two-sided cohort
-- statement:
--   At a literal two-sided cohort cut, construct an array pattern at the prescribed height, a lower core cover and a bounded auxiliary cover of the upper region outside enlarged array footprints. The shoulders lie in the cap compartment and are disjoint, and upper primitives satisfy the required normal wall margins and contact widths.
-- source:
--   Lean project Theorems/RectangleTilingsShoulderedActualTwoSidedCohort.lean, lines 44–211. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_d5.hex_5e.Def_RectangleTilingsAuxiliaryCutAtlasCover
import Definitions.hex_17.hex_5d.Def_RectangleTilingsCompressedCutFamilies
import Definitions.hex_e1.hex_62.Def_RectangleTilingsCompressedNativeInput
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_b2.hex_ea.Def_RectangleTilingsWallReserveCharts
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_63.hex_c7.Def_RectangleTilingsTrimmedCohortArrays
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select the real regular event arrays and positive H cover with the early wall reserve. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 17500
noncomputable section

section
namespace ContinuousRectangleTilings.LiteralCohortTags
end ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray PrivateCohortComb RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.LiteralCohortTags.exists_shoulderedActualTwoSidedCohortPayload_uniformScale_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M c d : ℕ+) (movie : Fin 4) (width coreWidth : ℕ) (hWide : 0 < width)
    (hc : width ≤ c) (hd : width ≤ d) (hcd : Nat.Coprime c d)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ)),
      (M : ℕ) ∣ (period : ℕ) → D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ maxPorts : ℕ, ∃ arrayCount : ℕ,
      ∀ N nativeCount : ℕ, ∃ regularFat regularClear : ℕ, 0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ shoulder : ℕ, (period : ℕ) ≤ shoulder → (period : ℕ) ∣ shoulder →
      ∀ {ι : Type} (S : Finset ι), S.card ≤ maxPorts →
      ∀ (B : HalfOpenLatticeBox 3) (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
        (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
        (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
          ↥(cohortCombMembers S level len start top z))
        (R : Slot S level len start top → HalfOpenLatticeBox 3)
        (fine q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
        (side : Slot S level len start top → Bool)
        (plane : Slot S level len start top → ℤ) (path : Slot S level len start top → Finset (Site 3))
        (T enlargement clearance : ℕ),
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      ∀ (hMesh : 0 < mesh) (z : Cut S level len start top),
      let L := twoSidedCohortLayout S level len start top W order side mesh hMesh z
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let raw := slotRawInput S level len start top F carrier
      let input := slotTrimmedInput S level len start top F carrier C
      let lead (t : CohortNative z) := nativeWideLeadTube (R t.val) mesh (q t.val) (side t.val) true
      let late := L.innerNetwork ∪ Finset.univ.biUnion (fun t : CohortNative z => (lead t).finsetCells)
      let core := Finset.univ.biUnion (fun t : CohortNative z => path t.val) ∪ late
      let cap := L.roomCore (localCohortOutputRoom order z)
      let U := (groups S level len start top z).biUnion input
      (∀ p ∈ S, (A p).Partitions) →
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ t, (C t).original.gTerminal = raw t.val) →
      (∀ t k, (M : ℕ) ∣ (C t).collarWidth k) →
      (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
      (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
      finiteRegionCharge (deleteAxisPalette P movie) ((groups S level len start top z).biUnion raw) = 0 →
      (∀ t j, (W t).roomSite (terminal j) = reindexSite cohortRoutingAxes ((order t j).val.elim q array)) →
      coreWidth ≤ mesh → (M : ℕ) ∣ mesh →
      (∀ t : CohortNative z, CohortCoreCover M coreWidth (path t.val)) →
      ∀ (branch : ∀ t : CohortNative z, NativeAuxiliaryBranch (nativeFat + 2 * reserve) (input t.val) (path t.val)
        (nativeLandingRoom (R t.val) T wing (fine t.val) (side t.val) (plane t.val))),
      (∀ j, B.lower j + 2 * (reserve : ℤ) < B.upper j) →
      L.arena ⊆ (⟨fun j => B.lower j + (reserve : ℤ) + 1,
        fun j => B.upper j - (reserve : ℤ) - 1⟩ : HalfOpenLatticeBox 3).finsetCells →
      (∀ t : CohortNative z, (R t.val).IsNestedIn B) →
      (∀ (t : CohortNative z) j, j ≠ (2 : Fin 3) →
        (R t.val).lower j ≤ (placedGridRoom mesh (q t.val)).lower j ∧
        (placedGridRoom mesh (q t.val)).upper j ≤ (R t.val).upper j) →
      (∀ t : CohortNative z, (reserve : ℤ) < (R t.val).upper 2 - (R t.val).lower 2) →
      reserve < mesh →
      (∀ (t : CohortNative z) j, j ≠ (2 : Fin 3) → fine t.val j = wideNativeFineLabel enlargement (q t.val j)) →
      (∀ t : CohortNative z, (R t.val).lower 2 ≤ plane t.val ∧ plane t.val ≤ (R t.val).upper 2) →
      (∀ (t : CohortNative z) j, j ≠ (2 : Fin 3) →
        let landing := nativeLandingRoom (R t.val) T wing (fine t.val) (side t.val) (plane t.val)
        (R t.val).lower j ≤ landing.lower j ∧ landing.upper j ≤ (R t.val).upper j) →
      (∀ t : CohortNative z, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (if side t.val then plane t.val - (R t.val).lower 2
        else (R t.val).upper 2 - plane t.val)) →
      (projectedOutletWindowWidth period a K gap : ℤ) + 2 * (reserve : ℤ) ≤ mesh →
      (∀ t : CohortNative z, (max mesh (depth + 2 * reserve) : ℤ) ≤
        (nativeWideLeadEnds (R t.val) mesh (q t.val) (side t.val)).2 -
        (nativeWideLeadEnds (R t.val) mesh (q t.val) (side t.val)).1) →
      regularFat + 2 * reserve ≤ mesh →
      (∀ t : CohortNative z, Disjoint L.innerNetwork (lead t).finsetCells) →
      (Pairwise fun t u : CohortNative z => Disjoint (lead t).finsetCells (lead u).finsetCells) →
      7 * Fintype.card (Room (CohortSize S level len start top z)) +
        Fintype.card (Link (CohortSize S level len start top z)) + Fintype.card (CohortNative z) ≤ N →
      Fintype.card (CohortNative z) ≤ nativeCount →
      (∀ t : CohortNative z, Disjoint (input t.val) (path t.val)) →
      (Pairwise fun t u : CohortNative z => Disjoint (input t.val ∪ path t.val) (input u.val ∪ path u.val)) →
      (∀ t : CohortNative z, input t.val ∪ path t.val ⊆ (R t.val).finsetCells) →
      (∀ t : CohortNative z, Disjoint late (R t.val).finsetCells) →
      (∀ (t : CohortNative z) j, (R t.val).lower j < (R t.val).upper j) →
      Disjoint ((groups S level len start top z).biUnion raw) core →
      (∀ j, (footprintPackingWidth (M : ℕ) a clearance arrayCount : ℤ) ≤ cap.upper j - cap.lower j) →
      (∀ t v, EarlyWallReserve.EligibleBox B ((branch t).chart.cell v) reserve) →
      (∀ t v, EarlyWallReserve.EligibleBox B ((branch t).inputChart.box v) reserve) →
      (∀ t : CohortNative z, EarlyWallReserve.EligibleBox B (R t.val) reserve) →
      U ∪ core ⊆ B.finsetCells →
      let paddingGap := max clearance (regularClear + 2 * reserve + 2 * (period : ℕ) + 1)
      let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
      let floor := nativeFat + regularFat + depth + span + 10 * reserve + 3
      let keep := max floor (footprintPackingWidth (M : ℕ) a paddingGap arrayCount)
      let count := 2 * (N + 11 * nativeCount) + 2
      (∀ j, (capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (shoulder - (period : ℕ))) : ℤ)
        ≤ cap.upper j - cap.lower j) →
      ∃ (_core : CohortCoreCover M coreWidth core)
        (Y : PhysicalCohortArrayPattern P M movie U cap a paddingGap (z.val - start).toNat arrayCount),
      let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) a
      let collars (p : Fin Y.count) := paletteHalo (atom p) shoulder
      let holes := Finset.univ.biUnion fun p => (collars p).finsetCells
      ∃ H : AuxiliaryBasePrimitiveCover M width bound ((U ∪ core) \ holes),
        (∀ p, (collars p).IsNestedIn cap) ∧
        (Pairwise fun p q => Disjoint (collars p).finsetCells (collars q).finsetCells) ∧
        (∀ p, (H.box p).NormalWallMargins B (H.normal p) reserve ∧
          (H.box p).NormalContactWidth B (H.normal p) reserve) := by sorry
