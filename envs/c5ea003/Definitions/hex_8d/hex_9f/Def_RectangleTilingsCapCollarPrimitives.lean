-- Prove2me | Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
-- name    : RectangleTilingsCapCollarPrimitives
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:38:54.894513+00:00
-- url     : https://prove2.me/theorems/8d9f31c8-839c-59ae-9c11-24f827290910
-- title:
--   RectangleTilingsCapCollarPrimitives

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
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
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_bb.hex_0f.Def_RectangleTilingsFatOuterCapPalette
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Indexed cap collar primitives and their exact stationary remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

structure CapCollarPrimitives (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (start : ℤ) (height : ℕ) (radius space : ℤ) (outer inner : HalfOpenLatticeBox 3) where
  count : ℕ
  count_le : count ≤ 6
  box : Fin count → HalfOpenLatticeBox 3
  normal : Fin count → Fin 3
  side : Fin count → Bool
  side_available : ∀ p, (normal p, side p) ∈ StationaryColumnCollar.availableFaces outer inner
  normal_bounds : ∀ p, let w := annularGridInterval outer inner (normal p) (some (side p))
    (box p).lower (normal p) = w.1 ∧ (box p).upper (normal p) = w.2
  baseline : Fin count → Site 3
  normal_pos : ∀ p, (box p).lower (normal p) < (box p).upper (normal p)
  periodic : ∀ p, (M : ℤ) ∣ (box p).upper (normal p) - (box p).lower (normal p)
  baselines : ∀ p j, j ≠ normal p → (box p).lower j + radius ≤ baseline p j ∧
    baseline p j + radius < (box p).upper j ∧ (M : ℤ) ∣ baseline p j - (box p).lower j
  clear : ∀ p (Q : HalfOpenLatticeBox 3),
    (∀ j ≠ normal p, baseline p j ≤ Q.lower j ∧ Q.upper j ≤ baseline p j + radius) →
    Q.SeparatedBy inner space
  disjoint : Pairwise fun p q => Disjoint (box p).finsetCells (box q).finsetCells
  direct : Finset (Site 3)
  directDisjoint : Disjoint (Finset.univ.biUnion fun p => (box p).finsetCells) direct
  cover : (Finset.univ.biUnion fun p => (box p).finsetCells) ∪ direct =
    outer.finsetCells \ inner.finsetCells
  positive : FiniteRegionTiling P (extrudedRegion movie start height direct)
  charge : finiteRegionCharge (ProjectedArray.periodPalette M) (outer.finsetCells \ inner.finsetCells) = 0



end ContinuousRectangleTilings


