-- Prove2me | Definitions.hex_c0.hex_c7.Def_RectangleTilingsActualOrthantAggregation
-- name    : RectangleTilingsActualOrthantAggregation
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:00:55.516836+00:00
-- url     : https://prove2.me/theorems/c0c746d4-4c85-5b8b-b0ab-00c141a7e6ba
-- title:
--   RectangleTilingsActualOrthantAggregation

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
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata

/-!
# Orthant identities preserve the complete actual owner vector

An actual owner can contain several orthants of an auxiliary junction.
If the work box meets no other actual endpoint plane, ownership is constant
on each work-box orthant. Summing all such orthants therefore preserves
each actual owner's charge, without requiring an owner to be one orthant.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def junctionOrthant {d : ℕ} (g u : Site d) : Fin d → Bool :=
  fun i => decide (g i ≤ u i)





/-- No unselected actual endpoint crosses the physical work box. -/
def ActualJunctionWorkBox {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (A : ℕ) (anchor g : Site d) (W : HalfOpenLatticeBox d) : Prop :=
  (∀ u ∈ W.cells, CoordinateDistLE (A * F.scale) u anchor) ∧
    ∀ i level, level ∈ actualEndpointLevels F x A anchor i → level ≠ g i →
      level ≤ W.lower i ∨ W.upper i ≤ level



/-- Several orthants may have the same owner. Empty work-box orthants
have no owner and contribute zero to every supported region. -/
def workOrthantHasOwner {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (W : HalfOpenLatticeBox d) (g : Site d) (σ : Fin d → Bool)
    (H : HalfOpenLatticeBox d) : Prop :=
  ∃ u ∈ W.cells, InOrthantAt g σ u ∧ F.boxAt x u = H









end ContinuousRectangleTilings


