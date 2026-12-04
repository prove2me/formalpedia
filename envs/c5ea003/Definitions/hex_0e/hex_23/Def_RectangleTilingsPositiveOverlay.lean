-- Prove2me | Definitions.hex_0e.hex_23.Def_RectangleTilingsPositiveOverlay
-- name    : RectangleTilingsPositiveOverlay
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:10:07.199477+00:00
-- url     : https://prove2.me/theorems/0e233bb8-1edf-57af-9f7a-df85fcc230a5
-- title:
--   RectangleTilingsPositiveOverlay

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
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_6e.hex_13.Def_RectangleTilingsAssembly

/-!
# A locally finite positive overlay

Relative finite tile lists with a common support bound determine a partial
tiling.  Compatibility is only required where actual translated tiles meet.
The assignment is canonical even when one physical tile has several labels.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

variable {d : ℕ} {P : Finset (Box d)}

def RelativeTilesCover
    (tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P))
    (x : FreeBinaryShift d) (u : Site d) (A : AnchoredBox P) : Prop :=
  ∃ p B, B ∈ tiles x p ∧ A = B.translate p ∧ u ∈ A.cells

def RelativeTilesCompatible
    (tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)) : Prop :=
  ∀ x p q B C, B ∈ tiles x p → C ∈ tiles x q →
    ∀ u, u ∈ (B.translate p).cells → u ∈ (C.translate q).cells →
      B.translate p = C.translate q



def positiveTileAssignment
    (tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P))
    (x : FreeBinaryShift d) (u : Site d) : Option (AnchoredBox P) :=
  if h : ∃ A, RelativeTilesCover tiles x u A then some h.choose else none

















/- The finite tiling choice is made in relative coordinates.  Thus it
depends on the region alone, including when two certificates prove tilability. -/
def finitePositiveTileList (U : Finset (Site d)) : Finset (AnchoredBox P) :=
  if h : FiniteRegionTiling P U then h.choose else ∅











end ContinuousRectangleTilings


