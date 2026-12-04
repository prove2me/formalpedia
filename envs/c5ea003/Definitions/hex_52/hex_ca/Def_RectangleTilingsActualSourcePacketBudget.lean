-- Prove2me | Definitions.hex_52.hex_ca.Def_RectangleTilingsActualSourcePacketBudget
-- name    : RectangleTilingsActualSourcePacketBudget
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:23:46.339481+00:00
-- url     : https://prove2.me/theorems/52ca90a8-50d2-5732-8308-0095e57b7e18
-- title:
--   RectangleTilingsActualSourcePacketBudget

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_e2.hex_a3.Def_RectangleTilingsActualJointRequestFamilies
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_52.hex_cd.Def_RectangleTilingsActualGlobalPaletteSeparation

/-!
# Explicit numerical budgets and actual outer-color pullback

These are scalar room/guard inequalities only. They contain no packet
positions, source geometry, tilings or supplied family placements.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def actualSourcePacketExtent (terminal g0 a width collar : ℕ) : ℕ :=
  max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal)

structure ActualSourcePacketBudget (nearFactor gap terminal g0 a width collar Kcompact Krun colors pitch clearance G B0 : ℕ) : Prop where
  near : 40 ≤ nearFactor
  inverse : 2 * (collar + a) + width ≤ gap
  clear : actualSourcePacketExtent terminal g0 a width collar + G ≤ clearance
  budget : actualSourcePacketExtent terminal g0 a width collar + G +
    2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap
  room : ((width + 2 * collar : ℕ) : ℤ) + (augmentedRoutingPeriod g0 terminal : ℤ) + (a : ℤ) ≤ pitch
  compact_pitch : (Kcompact : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch
  run_pitch : (Krun : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch
  core_bound : width + 2 * collar ≤ B0
  run_bound : 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0
  medium : g0 ≤ G
  guard : G ≤ pitch



namespace ActualSourcePacketBudget

variable {nearFactor gap terminal g0 a width collar Kcompact Krun colors pitch clearance G B0 : ℕ}
    (T : ActualSourcePacketBudget nearFactor gap terminal g0 a width collar Kcompact Krun colors pitch clearance G B0)

include T

















end ActualSourcePacketBudget







end ContinuousRectangleTilings


