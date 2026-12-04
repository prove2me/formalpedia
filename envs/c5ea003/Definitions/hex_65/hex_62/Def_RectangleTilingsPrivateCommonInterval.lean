-- Prove2me | Definitions.hex_65.hex_62.Def_RectangleTilingsPrivateCommonInterval
-- name    : RectangleTilingsPrivateCommonInterval
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:44:48.594419+00:00
-- url     : https://prove2.me/theorems/65620ccd-5d88-5396-b128-233decb4822e
-- title:
--   RectangleTilingsPrivateCommonInterval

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# A common fat normal interval for the physical-column processor

Avoid bounded terminal normal bands, bounded normal projections of
non-target rods, and the two endpoints of every target-normal rod.
Only the endpoints of a long target-normal rod enter the search budget.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateCommonInterval

def budget (N K M length bound gap : ℕ) : ℕ :=
  (N + 3 * K + 1) * ((length + bound + 2 * gap + 1) * M)

 def terminalBand {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (t : κ) : EventInterval :=
  ⟨start t, start t + height t, by omega⟩

private def rodBand (R : HalfOpenLatticeBox 3) : EventInterval :=
  ⟨R.lower 0, max (R.lower 0) (R.upper 0), le_max_left _ _⟩

 def bands {κ ι : Type} (start : κ → ℤ) (height : κ → ℕ)
    (R : ι → HalfOpenLatticeBox 3) : κ ⊕ (ι ⊕ (ι × Bool)) → EventInterval
  | .inl t => terminalBand start height t
  | .inr (.inl r) => rodBand (R r)
  | .inr (.inr (r, upper)) => EventInterval.point (if upper then (R r).upper 0 else (R r).lower 0)





end ContinuousRectangleTilings.PrivateCommonInterval


