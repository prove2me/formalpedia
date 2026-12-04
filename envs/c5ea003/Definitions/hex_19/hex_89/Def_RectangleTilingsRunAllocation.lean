-- Prove2me | Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
-- name    : RectangleTilingsRunAllocation
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:15:33.635481+00:00
-- url     : https://prove2.me/theorems/19890ea7-4aa3-5f00-8b23-4a8c50f5fada
-- title:
--   RectangleTilingsRunAllocation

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
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Allocate and restore every scheduled literal long-run reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
noncomputable section

namespace ContinuousRectangleTilings

structure ScheduledRunPacket (P : Finset (Box 4)) (A B : HalfOpenLatticeBox 4)
    (movie normal : Fin 4) (M bottom top expansion minSide maxPorts : ℕ) (band : EventInterval) where
  reserve : HalfOpenLatticeBox 4
  count : ℕ
  port : Fin count → HalfOpenLatticeBox 4
  geometry : ScheduledRunReserve A B reserve movie normal bottom top expansion band
  periodic_base : ∀ j ≠ movie, (M : ℤ) ∣ reserve.upper j - reserve.lower j
  count_le : count ≤ maxPorts
  port_geometry : ∀ p, (port p).lower normal = B.lower normal ∧ (port p).upper normal = B.upper normal ∧
    (if B.upper movie = A.upper movie then (port p).lower movie = reserve.lower movie
      else (port p).upper movie = reserve.upper movie) ∧
    ∀ j ≠ normal, (minSide : ℤ) ≤ (port p).upper j - (port p).lower j
  port_disjoint : Pairwise fun p q => Disjoint (port p).finsetCells (port q).finsetCells
  avoids_hole : Disjoint B.finsetCells ((Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells)
  footprint : B.finsetCells ∪ ((Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells) ⊆
    reserve.finsetCells
  positive : FiniteRegionTiling P (reserve.finsetCells \
    (B.finsetCells ∪ ((Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells)))





/-- An ordered list of bands orders every two distinct assigned bands. -/
theorem distinct_movieBand_order {α : Type*} (ordered : List α) (band : α → EventInterval)
    (hOrder : ordered.Pairwise (fun C D => (band C).upper < (band D).lower))
    {C D : α} (hC : C ∈ ordered) (hD : D ∈ ordered) (hne : C ≠ D) :
    (band C).upper < (band D).lower ∨ (band D).upper < (band C).lower := by
  obtain ⟨j, hj, hjC⟩ := List.getElem_of_mem hC
  obtain ⟨k, hk, hkD⟩ := List.getElem_of_mem hD
  have hJK : j ≠ k := by
    intro he
    subst k
    exact hne (hjC.symm.trans hkD)
  rcases lt_or_gt_of_ne hJK with h | h
  · exact Or.inl (by simpa only [hjC, hkD] using List.pairwise_iff_getElem.mp hOrder j k hj hk h)
  · exact Or.inr (by simpa only [hjC, hkD] using List.pairwise_iff_getElem.mp hOrder k j hk hj h)



namespace ProjectedArray.PositiveArrayStage



end ProjectedArray.PositiveArrayStage
end ContinuousRectangleTilings


