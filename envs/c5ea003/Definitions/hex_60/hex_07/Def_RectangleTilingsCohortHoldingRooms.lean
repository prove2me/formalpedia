-- Prove2me | Definitions.hex_60.hex_07.Def_RectangleTilingsCohortHoldingRooms
-- name    : RectangleTilingsCohortHoldingRooms
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:43:15.724484+00:00
-- url     : https://prove2.me/theorems/6007da7a-d88e-5901-b48a-4362b71a8f25
-- title:
--   RectangleTilingsCohortHoldingRooms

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The exact arrays born in one cohort can be held in its actual regular room. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {input : Finset (Site 3)}
  {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}

 def holdKey (A : PhysicalCohortArrayPattern P M movie input O scale gap front bound) (t : Fin A.count) :
    ArrayCarrier P := ((A.array t).tile, (A.array t).anchor)

/-- Record the literal array keys and their own original birth heights. -/
def holdingBoundary (A : PhysicalCohortArrayPattern P M movie input O scale gap front bound) :
    ArrayBoundary P movie scale where
  carriers := Finset.univ.image A.holdKey
  height := fun _ => front
  disjoint := by
    intro p hp q hq hn
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
    exact (A.separated j k (fun h => hn (congrArg A.holdKey h))).disjoint_finsetCells (Int.natCast_nonneg gap)







end ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern


