-- Prove2me | Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
-- name    : RectangleTilingsEndpointNetworkExterior
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:58:42.40852+00:00
-- url     : https://prove2.me/theorems/6dabf6e6-0211-5b35-90c6-e4f59e72c289
-- title:
--   RectangleTilingsEndpointNetworkExterior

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! A connected coarse exterior for tubes meeting literal native room faces. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

/-- A straight tube ends at an ambient face or at the actual face of
a removed node. Only the tube core's transverse window must fit in the
node; the positive lateral collar remains outside that node. -/
structure TubeEndAttachment {ι : Type} (S : Finset ι) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer core : HalfOpenLatticeBox 3) (axis : Fin 3) : Prop where
  lower : outer.lower axis = B.lower axis ∨ ∃ i ∈ S,
    (node i).upper axis = outer.lower axis ∧ (node i).lower axis < (node i).upper axis ∧
    ∀ j ≠ axis, (node i).lower j ≤ core.lower j ∧ core.upper j ≤ (node i).upper j
  upper : outer.upper axis = B.upper axis ∨ ∃ i ∈ S,
    (node i).lower axis = outer.upper axis ∧ (node i).lower axis < (node i).upper axis ∧
    ∀ j ≠ axis, (node i).lower j ≤ core.lower j ∧ core.upper j ≤ (node i).upper j







end ContinuousRectangleTilings


