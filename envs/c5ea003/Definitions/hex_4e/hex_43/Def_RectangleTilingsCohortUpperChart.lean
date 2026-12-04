-- Prove2me | Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
-- name    : RectangleTilingsCohortUpperChart
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:36:14.356634+00:00
-- url     : https://prove2.me/theorems/4e43b45a-b98a-5afa-845d-85e0de8e40b9
-- title:
--   RectangleTilingsCohortUpperChart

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
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_41.hex_0d.Def_RectangleTilingsProtectedCohortExterior
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree

/-! Connected exact upper chart of physical terminals and the cohort core. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
namespace ProtectedCohortExterior

section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {g : ℤ}
  {L : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch L}
  (X : ProtectedCohortExterior L branch)
  (inputChart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window)

def UpperChoice (_X : ProtectedCohortExterior L branch)
    (A : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window) :
    CohortExteriorPiece I → Type
  | none => L.InnerSlot
  | some (.inl t) => Option (Fin (A t).count)
  | some (.inr _) => Unit

instance (p : CohortExteriorPiece I) : Fintype (X.UpperChoice inputChart p) := by
  rcases p with _ | ⟨t | t⟩ <;> dsimp [UpperChoice] <;> infer_instance











section

omit [Fintype I]













end





end

end ProtectedCohortExterior
end ContinuousRectangleTilings


