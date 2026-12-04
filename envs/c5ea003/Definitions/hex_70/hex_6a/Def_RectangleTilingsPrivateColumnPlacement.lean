-- Prove2me | Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
-- name    : RectangleTilingsPrivateColumnPlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:56:22.010202+00:00
-- url     : https://prove2.me/theorems/706a6432-d7ab-5333-8166-a27abaabf5ab
-- title:
--   RectangleTilingsPrivateColumnPlacement

import Mathlib.Tactic.FinCases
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
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance

/-!
# Inward private-column placement with short-coordinate exclusions

Each transverse coordinate has its own finite forbidden interval list.
Thus a long rod is excluded using its bounded short coordinate, without
bounding its length. All chosen columns are separated in both coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateColumnPlacement

open SparseDetours

def lookupWidth (N K M width a gap : ℕ) : ℕ :=
  endpointAvoidanceWidth (K + N) M (width + a + gap)







end ContinuousRectangleTilings.PrivateColumnPlacement


