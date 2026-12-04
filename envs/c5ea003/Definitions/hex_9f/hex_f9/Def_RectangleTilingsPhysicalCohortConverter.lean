-- Prove2me | Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
-- name    : RectangleTilingsPhysicalCohortConverter
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:33:39.723263+00:00
-- url     : https://prove2.me/theorems/9ff9200d-0043-58e6-829a-cdb6a4d452bd
-- title:
--   RectangleTilingsPhysicalCohortConverter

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
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge

/-! Physical input events, actual output arrays, and the literal converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

/-- The chosen array footprints, with the actual input height and charge. -/
structure PhysicalCohortArrayPattern (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (input : Finset (Site 3)) (O : HalfOpenLatticeBox 3) (scale gap front bound : ℕ) where
  count : ℕ
  count_le : count ≤ bound
  array : Fin count → Atom P
  height : ∀ j, (array j).height = front
  clearance : ∀ j t, O.lower t + (gap : ℤ) ≤ (arrayFootprint i (array j) scale).lower t ∧
    (arrayFootprint i (array j) scale).upper t + (gap : ℤ) ≤ O.upper t
  separated : ∀ j t, j ≠ t →
    (arrayFootprint i (array j) scale).SeparatedBy (arrayFootprint i (array t) scale) (gap : ℤ)
  positive : FiniteRegionTiling (deleteAxisPalette P i)
    (Finset.univ.biUnion fun j => (arrayFootprint i (array j) scale).finsetCells)
  periodCharge : finiteRegionCharge (periodPalette M)
      (Finset.univ.biUnion fun j => (arrayFootprint i (array j) scale).finsetCells) =
    finiteRegionCharge (periodPalette M) input

namespace PhysicalCohortArrayPattern

variable {P : Finset (Box 4)} {M : ℕ+} {i : Fin 4}
  {input : Finset (Site 3)} {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}

def region (A : PhysicalCohortArrayPattern P M i input O scale gap front bound) : Finset (Site 3) :=
  Finset.univ.biUnion fun t => (arrayFootprint i (A.array t) scale).finsetCells







end PhysicalCohortArrayPattern







end ContinuousRectangleTilings.ProjectedArray


