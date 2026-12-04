-- Prove2me | Definitions.hex_c5.hex_89.Def_RectangleTilingsPrivateCombPlanarExterior
-- name    : RectangleTilingsPrivateCombPlanarExterior
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:27:09.03424+00:00
-- url     : https://prove2.me/theorems/c589f125-4220-5e7c-83b8-b4e5a54d34b3
-- title:
--   RectangleTilingsPrivateCombPlanarExterior

import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_a2.hex_76.Def_RectangleTilingsCombPlacement
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual planar exterior paths at common-spine movie heights. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours



namespace PrivateColumnComb

def planarCells {κ : Type} [Fintype κ] (a : ℕ) (q : κ → Site 2) (left right s : ℤ) : Finset (Site 2) :=
  (Finset.univ.biUnion fun i => (CombPlacement.branch a (q i 0) (q i 1) s).finsetCells) ∪
    (spine a left right s).finsetCells











end PrivateColumnComb
end ContinuousRectangleTilings


