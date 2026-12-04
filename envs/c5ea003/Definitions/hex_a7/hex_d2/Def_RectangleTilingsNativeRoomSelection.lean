-- Prove2me | Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
-- name    : RectangleTilingsNativeRoomSelection
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:56:07.430526+00:00
-- url     : https://prove2.me/theorems/a7d2159e-52fa-5af4-b63c-9497d4abd71f
-- title:
--   RectangleTilingsNativeRoomSelection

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! Actual clipped native rooms selected around bounded physical ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

structure NativeRoomGeometry {κ : Type} (C bound : ℕ) (ambient : HalfOpenLatticeBox 3)
    (port room : κ → HalfOpenLatticeBox 3) : Prop where
  contains : ∀ i, (port i).IsNestedIn (room i)
  inside : ∀ i, (room i).IsNestedIn ambient
  endpoints : ∀ i, HasRegularEndpoints ambient C (room i)
  width : ∀ i j, (C : ℤ) ≤ (room i).upper j - (room i).lower j ∧
    (room i).upper j - (room i).lower j ≤ ((bound + 6 * C : ℕ) : ℤ)
  expansion : ∀ i j, (room i).upper j - (port i).upper j ≤ 3 * (C : ℤ) ∧
    (port i).lower j - (room i).lower j ≤ 3 * (C : ℤ)
  lowerPort : ∀ i j, ((port i).lower j = (room i).lower j ∧ (room i).lower j = ambient.lower j) ∨
    (C : ℤ) ≤ (port i).lower j - (room i).lower j
  upperPort : ∀ i j, ((port i).upper j = (room i).upper j ∧ (room i).upper j = ambient.upper j) ∨
    (C : ℤ) ≤ (room i).upper j - (port i).upper j



def nativeRoomStart {κ : Type} (room : κ → HalfOpenLatticeBox 3) (i : κ) : ℤ := (room i).lower 0
def nativeRoomHeight {κ : Type} (room : κ → HalfOpenLatticeBox 3) (i : κ) : ℕ :=
  ((room i).upper 0 - (room i).lower 0).toNat
def nativeRoomBase {κ : Type} (room : κ → HalfOpenLatticeBox 3) (i : κ) : HalfOpenLatticeBox 2 :=
  RodPrivateColumns.transverse (room i)



end ContinuousRectangleTilings


