-- Prove2me | Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
-- name    : RectangleTilingsPhysicalMovieEvents
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:43:46.046493+00:00
-- url     : https://prove2.me/theorems/81897535-ba17-50e5-85e2-54b35abc92e3
-- title:
--   RectangleTilingsPhysicalMovieEvents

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_76.hex_99.Def_RectangleTilingsMovieEventRecodingSchedule
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-! Allocate literal physical endpoints and whole base runs to periodic bands. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

abbrev PhysicalMovieEvent (ι : Type*) := (ι × Bool) ⊕ ι

 def EventInterval.endpoint (A : EventInterval) (upper : Bool) : ℤ :=
  if upper then A.upper else A.lower

 def eventRow (start finish : ℤ) (padding : ℕ) (A : EventInterval) : EventInterval :=
  if h : max (start + (padding : ℤ)) A.lower ≤ min (finish - (padding : ℤ)) A.upper then
    ⟨max (start + (padding : ℤ)) A.lower, min (finish - (padding : ℤ)) A.upper, h⟩
  else EventInterval.point start





end ContinuousRectangleTilings


