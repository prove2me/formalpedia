-- Prove2me | Definitions.hex_d9.hex_22.Def_RectangleTilingsSharedMovieEndpointAdditionalObstacles
-- name    : RectangleTilingsSharedMovieEndpointAdditionalObstacles
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:51:59.528477+00:00
-- url     : https://prove2.me/theorems/d922be17-2eab-5534-bedc-ccb3e1fb01d6
-- title:
--   RectangleTilingsSharedMovieEndpointAdditionalObstacles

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Register later parking without changing the actual machine or its endpoint rooms. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

variable {ι κ : Type} {M : ℕ+} {events side width depth margin outerMargin guard : ℕ}
  {B : HalfOpenLatticeBox 3} {I : Finset ι} {O : ι → HalfOpenLatticeBox 3}
  (G : SharedMovieEndpointGrid M events B I O side width depth margin outerMargin guard)

/-- The machine and endpoint rooms have already been fixed. Their exact
geometry is retained when a later parked family is certified clear. -/
def appendObstacles (J : Finset κ) (T : κ → HalfOpenLatticeBox 3)
    (hAway : ∀ q ∈ J, G.machine.SeparatedBy (T q) (guard : ℤ)) :
    SharedMovieEndpointGrid M events B (I.disjSum J) (Sum.elim O T) side width depth margin outerMargin guard where
  machine := G.machine
  room := G.room
  nested := G.nested
  lateralSize := G.lateralSize
  depthSize := G.depthSize
  machinePeriodic := G.machinePeriodic
  wall := G.wall
  originalAvoid := by
    rintro (p | q) h
    · exact G.originalAvoid p (Finset.inl_mem_disjSum.mp h)
    · exact hAway q (Finset.inr_mem_disjSum.mp h)
  roomWidth := G.roomWidth
  roomNested := G.roomNested
  strips := G.strips
  roomPair := G.roomPair





end ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid


