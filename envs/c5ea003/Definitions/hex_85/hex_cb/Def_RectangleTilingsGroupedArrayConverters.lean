-- Prove2me | Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
-- name    : RectangleTilingsGroupedArrayConverters
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:56:01.480488+00:00
-- url     : https://prove2.me/theorems/85cbdf2d-3b3c-50dd-88b6-bfb62b0c3b64
-- title:
--   RectangleTilingsGroupedArrayConverters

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
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_14.hex_15.Def_RectangleTilingsArrayHeightGroups
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry

/-! Positive replacements of physically placed rows at one literal height. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- The literal base footprints of one indexed array row. -/
def arrayRowBase {n : ℕ} (i : Fin 4) (scale : ℕ) (a : Fin n → Atom P) : Finset (Site 3) :=
  Finset.univ.biUnion fun j => (arrayFootprint i (a j) scale).finsetCells

/-- An indexing can retain multiplicities even when requested phases coincide. -/
def indexedArrayInventory {n : ℕ} (a : Fin n → Atom P) : Multiset (Atom P) :=
  (Finset.univ : Finset (Fin n)).val.map a











/-- The room and the whole finite set of exported prisms are literal. The
auxiliary partition specifies the period-divisible base interval of each port. -/
structure GroupedArrayTopExports (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (upper bound : ℕ) (cut top : ℤ) (upperBase : Finset (Site 3)) where
  cover : AuxiliaryBasePrimitiveCover M upper bound upperBase
  box : Fin cover.count → HalfOpenLatticeBox 4
  support : ∀ t, let axis := i.succAbove (cover.normal t)
    (box t).lower axis = (cover.box t).lower (cover.normal t) ∧
    (box t).upper axis = (cover.box t).upper (cover.normal t) ∧
    (box t).upper i = top ∧
    ∀ j ≠ axis, 0 < (box t).upper j - (box t).lower j ∧
      (box t).upper j - (box t).lower j ≤ (upper : ℤ)
  disjoint : Pairwise fun t s => Disjoint (box t).finsetCells (box s).finsetCells
  contained : (Finset.univ.biUnion fun t => (box t).finsetCells) ⊆ literalTailRegion i cut top upperBase
  charge : finiteRegionCharge P (Finset.univ.biUnion fun t => (box t).finsetCells) =
    finiteRegionCharge P (literalTailRegion i cut top upperBase)

def GroupedArrayTopExports.region {M : ℕ+} {i : Fin 4} {upper bound : ℕ}
    {cut top : ℤ} {upperBase : Finset (Site 3)}
    (R : GroupedArrayTopExports P M i upper bound cut top upperBase) : Finset (Site 4) :=
  Finset.univ.biUnion fun t => (R.box t).finsetCells











end ContinuousRectangleTilings.ProjectedArray


