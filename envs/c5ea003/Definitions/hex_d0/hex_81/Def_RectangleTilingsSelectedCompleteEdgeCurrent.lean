-- Prove2me | Definitions.hex_d0.hex_81.Def_RectangleTilingsSelectedCompleteEdgeCurrent
-- name    : RectangleTilingsSelectedCompleteEdgeCurrent
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:21:30.863163+00:00
-- url     : https://prove2.me/theorems/d0815fac-bdea-5426-bbea-38f1fbb7750c
-- title:
--   RectangleTilingsSelectedCompleteEdgeCurrent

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
import Definitions.hex_85.hex_2e.Def_RectangleTilingsActualSourceCurrentKeys
import Definitions.hex_c5.hex_06.Def_RectangleTilingsTaggedMacroCurrent
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Complete actual nonzero-edge currents of selected whole classes

The edge sum retains every active axis and both directed owner slots.
Its literal physical vector equals the four original rods together, also
at owners outside their supports. Zero relative edges are removed only
after proving that their full physical transfer is zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}

def chosenRunEdgeSigmaEquiv (data : WholeClassRunTuple P R M base h0 A window N) :
    ChosenDirectedRunEdge data ≃
      Σ i : {i : Fin 4 // data.template.tails i ≠ 0},
        Fin (data.route i.val i.property).count × Fin (data.route i.val i.property).count where
  toFun e := ⟨⟨e.axis, e.active⟩, e.fromIndex, e.toIndex⟩
  invFun e := ⟨e.1.val, e.1.property, e.2.1, e.2.2⟩
  left_inv e := by cases e; rfl
  right_inv e := by rcases e with ⟨⟨i, hi⟩, D, E⟩; rfl

def WholeClassRunTuple.physicalEdgeVector
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (source : Site 4) (e : ChosenDirectedRunEdge data) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  faceOwnerCharge (((data.route e.axis e.active).owner e.toIndex).translate source)
    (((data.route e.axis e.active).owner e.fromIndex).translate source) H
      (projectedRunChargeMap P e.axis M (fun C hC => hM C hC e.axis)
        (((data.route e.axis e.active).region.translate source).lower e.axis)
        (M * data.template.tails e.axis) (dvd_mul_right M _)
        (signedRunTransfer negative (chargeShift (deleteAxisPalette P e.axis) (Fin.removeNth e.axis source)
          ((data.route e.axis e.active).weight e.fromIndex e.toIndex))))









end

def MacroCoefficientCopy.negative {d : ℕ} {palette : Finset (Box d)} {c : Box d → ℤ}
    (tag : MacroCoefficientCopy palette c) : Bool := decide (tag.coefficient < 0)







end ContinuousRectangleTilings


