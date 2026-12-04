-- Prove2me | Definitions.hex_07.hex_50.Def_RectangleTilingsEventStationaryGuardBox
-- name    : RectangleTilingsEventStationaryGuardBox
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:26:06.631703+00:00
-- url     : https://prove2.me/theorems/0750670a-edcb-519c-9e85-563d87c338ca
-- title:
--   RectangleTilingsEventStationaryGuardBox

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! A geometric stationary exclusion can extend past its positive enclosure. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

variable {d : ℕ} (B X : HalfOpenLatticeBox d)

/-- The part of the expanded obstacle lying within the ambient box. -/
def clippedGuard (gap : ℕ) : HalfOpenLatticeBox d where
  lower j := max (B.lower j) (X.lower j - (gap : ℤ))
  upper j := min (B.upper j) (X.upper j + (gap : ℤ))



theorem clippedGuard_under_expansion (gap : ℕ) (j : Fin d) :
    X.lower j - (B.clippedGuard X gap).lower j ≤ (gap : ℤ) ∧
    (B.clippedGuard X gap).upper j - X.upper j ≤ (gap : ℤ) := by
  have hl : X.lower j - (gap : ℤ) ≤ (B.clippedGuard X gap).lower j := le_max_right _ _
  have hu : (B.clippedGuard X gap).upper j ≤ X.upper j + (gap : ℤ) := min_le_right _ _
  exact ⟨by omega, by omega⟩









end ContinuousRectangleTilings.HalfOpenLatticeBox


