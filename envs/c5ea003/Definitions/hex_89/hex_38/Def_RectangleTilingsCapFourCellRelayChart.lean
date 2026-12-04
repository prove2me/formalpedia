-- Prove2me | Definitions.hex_89.hex_38.Def_RectangleTilingsCapFourCellRelayChart
-- name    : RectangleTilingsCapFourCellRelayChart
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:46:57.73974+00:00
-- url     : https://prove2.me/theorems/8938694c-e97f-597e-bcef-136cc7a117a0
-- title:
--   RectangleTilingsCapFourCellRelayChart

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_52.hex_da.Def_RectangleTilingsProducerCollarInventory
import Definitions.hex_a7.hex_80.Def_RectangleTilingsFixedReceiverBuffer
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_08.hex_a7.Def_RectangleTilingsPhaseCapCellOutlet
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A four-cell chain keeps the literal cap-facing column, wall strip,
clipped turn strip and far landing room. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def capFourCellRelayChart (fat : ℕ) (cell : Fin 4 → HalfOpenLatticeBox 3)
    (hWidth : ∀ v j, (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j)
    (hPair : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells)
    (h01 : FatRectangularFaceAdjacent fat (cell 0) (cell 1))
    (h12 : FatRectangularFaceAdjacent fat (cell 1) (cell 2))
    (h23 : FatRectangularFaceAdjacent fat (cell 2) (cell 3)) :
    ExteriorFatChart fat (Finset.univ.biUnion fun v => (cell v).finsetCells) := by
  let edge (v w : Fin 4) := FatRectangularFaceAdjacent (fat : ℤ) (cell v) (cell w)
  have hFirst : Relation.ReflTransGen edge 0 1 := Relation.ReflTransGen.single h01
  have hSecond : Relation.ReflTransGen edge 0 2 := hFirst.tail h12
  have hThird : Relation.ReflTransGen edge 0 3 := hSecond.tail h23
  refine ⟨4, cell, 0, rfl, hPair, hWidth, ?_⟩
  intro v
  fin_cases v
  · exact .refl
  · exact hFirst
  · exact hSecond
  · exact hThird



end ContinuousRectangleTilings


