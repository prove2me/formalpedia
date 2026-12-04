-- Prove2me | Definitions.hex_30.hex_27.Def_RectangleTilingsShoulderedUpperPrimitives
-- name    : RectangleTilingsShoulderedUpperPrimitives
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:02:49.447795+00:00
-- url     : https://prove2.me/theorems/3027c016-4b2f-57b4-813f-29ac516a9fb3
-- title:
--   RectangleTilingsShoulderedUpperPrimitives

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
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
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry

/-! Literal upper primitives from the actual shouldered cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings





namespace ProjectedArray.PhysicalCohortArrayPattern

def weakenGap {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {input : Finset (Site 3)}
    {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}
    (A : PhysicalCohortArrayPattern P M movie input O scale gap front bound)
    {requested : ℕ} (hGap : requested ≤ gap) : PhysicalCohortArrayPattern P M movie input O scale requested front bound where
  count := A.count
  count_le := A.count_le
  array := A.array
  height := A.height
  clearance p j := by
    have h := A.clearance p j
    have h' := Int.ofNat_le.mpr hGap
    exact ⟨by omega, by omega⟩
  separated p q h := (A.separated p q h).lower_gap (Int.ofNat_le.mpr hGap)
  positive := A.positive
  periodCharge := A.periodCharge

end ProjectedArray.PhysicalCohortArrayPattern

structure ShoulderedUpperPrimitives (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (A : HalfOpenLatticeBox 3) (start : ℤ) (height reserve bound : ℕ)
    (radius space : ℤ) (arena : Finset (Site 3))
    {τ : Type} [Fintype τ] (atom : τ → HalfOpenLatticeBox 3) where
  count : ℕ
  count_le : count ≤ bound
  box : Fin count → HalfOpenLatticeBox 3
  normal : Fin count → Fin 3
  baseline : Fin count → Site 3
  ambient : ∀ p, (box p).IsNestedIn A
  normal_pos : ∀ p, (box p).lower (normal p) < (box p).upper (normal p)
  periodic : ∀ p, (M : ℤ) ∣ (box p).upper (normal p) - (box p).lower (normal p)
  baselines : ∀ p j, j ≠ normal p → (box p).lower j + radius ≤ baseline p j ∧
    baseline p j + radius < (box p).upper j ∧ (M : ℤ) ∣ baseline p j - (box p).lower j
  wall : ∀ p, (box p).NormalWallMargins A (normal p) reserve ∧
    ((reserve : ℤ) ≤ (box p).lower (normal p) - A.lower (normal p) ∨
      (reserve : ℤ) ≤ A.upper (normal p) - (box p).upper (normal p)) ∧
    (box p).NormalContactWidth A (normal p) reserve
  clear : ∀ p q (B : HalfOpenLatticeBox 3), B.IsNestedIn (box p) →
    (∀ j, B.lower j < B.upper j) →
    (∀ j ≠ normal p, baseline p j ≤ B.lower j ∧ B.upper j ≤ baseline p j + radius) →
    B.SeparatedBy (atom q) space
  direct : Finset (Site 3)
  positive : FiniteRegionTiling P (extrudedRegion movie start height direct)
  disjoint : Pairwise fun p q => Disjoint (box p).finsetCells (box q).finsetCells
  cover : (Finset.univ.biUnion fun p => (box p).finsetCells) ∪ direct =
      arena \ Finset.univ.biUnion (fun q => (atom q).finsetCells)
  directDisjoint : Disjoint (Finset.univ.biUnion fun p => (box p).finsetCells) direct





end ContinuousRectangleTilings


