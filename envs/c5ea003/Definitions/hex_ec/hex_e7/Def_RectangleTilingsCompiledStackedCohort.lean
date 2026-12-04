-- Prove2me | Definitions.hex_ec.hex_e7.Def_RectangleTilingsCompiledStackedCohort
-- name    : RectangleTilingsCompiledStackedCohort
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:58:06.318494+00:00
-- url     : https://prove2.me/theorems/ece71800-e52a-56d9-b500-27315c9f3d10
-- title:
--   RectangleTilingsCompiledStackedCohort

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
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement

/-! Compile the actual chart of a physical cohort without supplying cap arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped BigOperators









namespace PhysicalEndpointCohort

variable {ι : Type*}

def endings (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (z : ℤ) : Finset ι := by
  classical
  exact S.filter fun t => level t + (len t : ℤ) = z ∧ 0 < len t

def starts (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (z : ℤ) : Finset ι := by
  classical
  exact S.filter fun t => level t = z ∧ 0 < len t

abbrev Slot (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (z : ℤ) :=
  ↥(endings S level len z) ⊕ ↥(starts S level len z)

def port {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {z : ℤ} : Slot S level len z → ι
  | .inl t => t.val
  | .inr t => t.val

def axis {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {z : ℤ} : Slot S level len z → Fin 3
  | .inl _ => 0
  | .inr _ => 1



theorem endings_starts_disjoint (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (z : ℤ) :
    Disjoint (endings S level len z) (starts S level len z) := by
  apply Finset.disjoint_left.mpr
  intro t hEnd hStart
  have he := (Finset.mem_filter.mp hEnd).2
  have hs := (Finset.mem_filter.mp hStart).2
  omega

theorem port_injective {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {z : ℤ} :
    Function.Injective (port : Slot S level len z → ι) := by
  intro t s h
  have hDisj := Finset.disjoint_left.mp (endings_starts_disjoint S level len z)
  rcases t with t | t <;> rcases s with s | s
  · exact congrArg Sum.inl (Subtype.ext h)
  · change t.val = s.val at h
    exact (hDisj t.property (h.symm ▸ s.property)).elim
  · change t.val = s.val at h
    exact (hDisj s.property (h ▸ t.property)).elim
  · exact congrArg Sum.inr (Subtype.ext h)



end PhysicalEndpointCohort

end ContinuousRectangleTilings


