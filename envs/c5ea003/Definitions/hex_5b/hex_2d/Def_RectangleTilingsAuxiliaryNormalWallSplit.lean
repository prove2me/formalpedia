-- Prove2me | Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
-- name    : RectangleTilingsAuxiliaryNormalWallSplit
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:33:00.664964+00:00
-- url     : https://prove2.me/theorems/5b2d3753-96cf-536b-a3ce-b8f4ce7f03e9
-- title:
--   RectangleTilingsAuxiliaryNormalWallSplit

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
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Refine each input cover along its own periodic primitive normals. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

/-- A primitive meeting an ambient wall along its normal retains the
prescribed length along that same coordinate. -/
def NormalContactWidth {d : ℕ} (X A : HalfOpenLatticeBox d) (normal : Fin d) (width : ℕ) : Prop :=
  (X.lower normal = A.lower normal ∨ X.upper normal = A.upper normal) →
    (width : ℤ) ≤ X.upper normal - X.lower normal

end ContinuousRectangleTilings.HalfOpenLatticeBox

namespace ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover










end ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover


