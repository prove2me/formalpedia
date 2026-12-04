-- Prove2me | Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
-- name    : RectangleTilingsPrivateWrapperForeignExterior
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:59:46.405828+00:00
-- url     : https://prove2.me/theorems/05408e72-b6a6-5e11-961e-c0a6f62115c7
-- title:
--   RectangleTilingsPrivateWrapperForeignExterior

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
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
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_8a.hex_28.Def_RectangleTilingsPrivateWrapperSliceExterior
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_fd.hex_27.Def_RectangleTilingsPrivateColumnExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Central wrapper exteriors in the presence of whole foreign carriers

The foreign carriers may span the movie direction. Each has two
nonspanning lateral directions, and its actual clipped one-cell collar
avoids the wrapper and all other whole carriers. Internal subdivisions
of a foreign carrier play no role and may have arbitrary face contacts.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes ProjectedRodExterior

theorem clipped_collar_avoids_box {d : ℕ} (ambient R C : HalfOpenLatticeBox d)
    (hSep : R.SeparatedBy C 1) :
    Disjoint
      ({u | ∀ j, max (ambient.lower j) (R.lower j - 1) ≤ u j ∧
        u j < min (ambient.upper j) (R.upper j + 1)} : Set (Site d)) C.cells := by
  obtain ⟨j, h | h⟩ := hSep
  all_goals
    apply Set.disjoint_left.mpr
    intro u hu hv
    have hr := hu j
    have hc := hv j
    have hlo := le_max_right (ambient.lower j) (R.lower j - 1)
    have hhi := min_le_right (ambient.upper j) (R.upper j + 1)
    omega

namespace PrivateWrapper



end PrivateWrapper
end ContinuousRectangleTilings


