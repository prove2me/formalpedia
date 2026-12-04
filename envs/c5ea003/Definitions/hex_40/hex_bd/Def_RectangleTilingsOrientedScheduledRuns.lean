-- Prove2me | Definitions.hex_40.hex_bd.Def_RectangleTilingsOrientedScheduledRuns
-- name    : RectangleTilingsOrientedScheduledRuns
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:21:04.164999+00:00
-- url     : https://prove2.me/theorems/40bdf03b-0404-5524-bab1-b711a27034a4
-- title:
--   RectangleTilingsOrientedScheduledRuns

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose the actual emission direction for an interior scheduled run,
while preserving the complete cap-extended wrapper and normal endpoints.
The existing ScheduledRunPacket interface is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

structure OrientedScheduledRunPacket (P : Finset (Box 4)) (A B : HalfOpenLatticeBox 4)
    (movie normal : Fin 4) (M bottom top expansion minSide maxPorts : ℕ)
    (band : EventInterval) (forward : Bool) where
  reserve : HalfOpenLatticeBox 4
  count : ℕ
  port : Fin count → HalfOpenLatticeBox 4
  geometry : ScheduledRunReserve A B reserve movie normal bottom top expansion band
  periodic_base : ∀ j ≠ movie, (M : ℤ) ∣ reserve.upper j - reserve.lower j
  count_le : count ≤ maxPorts
  port_geometry : ∀ p, (port p).lower normal = B.lower normal ∧ (port p).upper normal = B.upper normal ∧
    (if forward then (port p).upper movie = reserve.upper movie
      else (port p).lower movie = reserve.lower movie) ∧
    ∀ j ≠ normal, (minSide : ℤ) ≤ (port p).upper j - (port p).lower j
  port_disjoint : Pairwise fun p q => Disjoint (port p).finsetCells (port q).finsetCells
  avoids_hole : Disjoint B.finsetCells ((Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells)
  footprint : B.finsetCells ∪ ((Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells) ⊆ reserve.finsetCells
  positive : FiniteRegionTiling P (reserve.finsetCells \
    (B.finsetCells ∪ ((Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells)))







end ContinuousRectangleTilings


