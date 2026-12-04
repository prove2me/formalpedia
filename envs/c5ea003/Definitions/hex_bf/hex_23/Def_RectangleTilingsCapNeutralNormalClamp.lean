-- Prove2me | Definitions.hex_bf.hex_23.Def_RectangleTilingsCapNeutralNormalClamp
-- name    : RectangleTilingsCapNeutralNormalClamp
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:58:43.471481+00:00
-- url     : https://prove2.me/theorems/bf238079-ab21-5265-aecd-ad26bb3e78f4
-- title:
--   RectangleTilingsCapNeutralNormalClamp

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Definitions.hex_5d.hex_b1.Def_RectangleTilingsTwoPeriodicCapAnnulus
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! A stationary neutral long box may have an early-size normal gap to
an ambient wall. Fill that gap to the literal wall before the common
late roster. The two periodic transverse lengths stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace ContinuousRectangleTilings

namespace HalfOpenLatticeBox

def capNeutralNormalClamp (B X : HalfOpenLatticeBox 3) (normal : Fin 3) (reach : ℕ) :
    HalfOpenLatticeBox 3 where
  lower j := if j = normal ∧ X.lower j - B.lower j < (reach : ℤ) then B.lower j else X.lower j
  upper j := if j = normal ∧ B.upper j - X.upper j < (reach : ℤ) then B.upper j else X.upper j











end HalfOpenLatticeBox

end ContinuousRectangleTilings


