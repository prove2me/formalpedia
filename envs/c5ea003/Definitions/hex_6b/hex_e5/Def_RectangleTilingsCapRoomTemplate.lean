-- Prove2me | Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
-- name    : RectangleTilingsCapRoomTemplate
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:37:20.060539+00:00
-- url     : https://prove2.me/theorems/6be5f6e5-b71f-5677-b7e2-99633101f540
-- title:
--   RectangleTilingsCapRoomTemplate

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance

/-! Make a bounded template of the marked room with enough slack for the real shoulders. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

def capRoomTemplateSpan (M keep N expansion : ℕ) : ℕ :=
  M + (N + 2) * (keep + M) + keep + expansion

def capRoomTemplateWidth (M keep N expansion : ℕ) : ℕ :=
  let span := capRoomTemplateSpan M keep N expansion
  endpointAvoidanceWidth N 1 span + 2 * span





end ContinuousRectangleTilings


