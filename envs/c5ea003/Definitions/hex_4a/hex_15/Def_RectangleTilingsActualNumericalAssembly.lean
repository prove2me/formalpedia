-- Prove2me | Definitions.hex_4a.hex_15.Def_RectangleTilingsActualNumericalAssembly
-- name    : RectangleTilingsActualNumericalAssembly
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:25:13.500495+00:00
-- url     : https://prove2.me/theorems/4a151e83-b097-53c0-a1c2-94713f612900
-- title:
--   RectangleTilingsActualNumericalAssembly

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_d2.hex_a3.Def_RectangleTilingsActualSourceColoring
import Definitions.hex_52.hex_ca.Def_RectangleTilingsActualSourcePacketBudget
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# End-to-end assembly from actual regulated data and numerical budgets

The actual private colors, finite selector keys, simultaneous positive
families, continuous equivariant selection, exact owner residuals and
global tiling are constructed. No positive placement, family existence,
charge-balance or continuity certificate is supplied as a premise.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def actualSourceCarrierBound {I : Type*} [Fintype I] (boxes : I → Box 4)
    (A components Kcompact Krun : ℕ) : ℕ :=
  (2 * (∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A)) *
    max (components * (1 + (8 * (actualCoarseChartBound 4 3)^2) * Kcompact)) Krun



end ContinuousRectangleTilings


