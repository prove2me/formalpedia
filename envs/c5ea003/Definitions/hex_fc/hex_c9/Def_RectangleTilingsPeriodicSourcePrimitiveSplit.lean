-- Prove2me | Definitions.hex_fc.hex_c9.Def_RectangleTilingsPeriodicSourcePrimitiveSplit
-- name    : RectangleTilingsPeriodicSourcePrimitiveSplit
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:00:24.295644+00:00
-- url     : https://prove2.me/theorems/fcc9c9f7-0674-5954-9d7b-937e18c217b8
-- title:
--   RectangleTilingsPeriodicSourcePrimitiveSplit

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
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Split any nearly spanning periodic source primitive before it emits
ports. Its actual cells and its normal residue are preserved. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure PeriodicSourceSplit {d : ℕ} (A B : HalfOpenLatticeBox d)
    (normal : Fin d) (M minimum buffer : ℕ) where
  sides : Finset Bool
  part : Bool → HalfOpenLatticeBox d
  nested : ∀ side ∈ sides, (part side).IsNestedIn B
  transverse : ∀ side ∈ sides, ∀ j ≠ normal,
    (part side).lower j = B.lower j ∧ (part side).upper j = B.upper j
  normal_width : ∀ side ∈ sides, (minimum : ℤ) ≤ (part side).upper normal - (part side).lower normal
  periodic : ∀ side ∈ sides, (M : ℤ) ∣ (part side).upper normal - (part side).lower normal
  phase : ∀ side ∈ sides, (part side).lower normal ≡ B.lower normal [ZMOD (M : ℤ)]
  far : ∀ side ∈ sides, (buffer : ℤ) ≤ (part side).lower normal - A.lower normal ∨
    (buffer : ℤ) ≤ A.upper normal - (part side).upper normal
  union_exact : (sides.biUnion fun side => (part side).finsetCells) = B.finsetCells
  disjoint : (sides : Set Bool).PairwiseDisjoint fun side => (part side).finsetCells





end ContinuousRectangleTilings


