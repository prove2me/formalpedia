-- Prove2me | Definitions.hex_d2.hex_a3.Def_RectangleTilingsActualSourceColoring
-- name    : RectangleTilingsActualSourceColoring
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:24:47.663573+00:00
-- url     : https://prove2.me/theorems/d2a308ad-9e88-52de-8a6a-9241d2d68a2e
-- title:
--   RectangleTilingsActualSourceColoring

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
import Definitions.hex_57.hex_6b.Def_RectangleTilingsActualPacketColorKeys
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement

/-!
# Actual private source colors with a uniform pre-geometry palette

The numerical palette depends only on finite macroboxes, the fixed
source reach factor and the compact component bound. The actual colors
are constructed continuously and equivariantly on regulated geometry.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def actualSourcePotentialLoad {I : Type*} [Fintype I] (boxes : I → Box 4) (A components : ℕ) : ℕ :=
  ∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A *
    (components + 1 + 8 * components * (actualCoarseChartBound 4 3)^2)

def actualSourceColorBound {I : Type*} [Fintype I] (boxes : I → Box 4) (A components : ℕ) : ℕ :=
  50^4 * (actualCoarseChartBound 4 1 * actualSourcePotentialLoad boxes A components)





end ContinuousRectangleTilings


