-- Prove2me | Definitions.hex_76.hex_99.Def_RectangleTilingsMovieEventRecodingSchedule
-- name    : RectangleTilingsMovieEventRecodingSchedule
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:43:10.245273+00:00
-- url     : https://prove2.me/theorems/76996966-ca93-5988-8c4b-93fd861e8cf6
-- title:
--   RectangleTilingsMovieEventRecodingSchedule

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
import Definitions.hex_87.hex_63.Def_RectangleTilingsSidePortSchedule
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-! Reserve actual periodic recoding gaps while keeping the early
physical endpoint padding independent of the late recoding length. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000

noncomputable section

namespace ContinuousRectangleTilings

 def EventInterval.rebase (A : EventInterval) (c : ℤ) : EventInterval :=
  ⟨A.lower + c, A.upper + c, by have h := A.ordered; omega⟩





end ContinuousRectangleTilings


