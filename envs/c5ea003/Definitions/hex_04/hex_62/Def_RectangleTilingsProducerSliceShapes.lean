-- Prove2me | Definitions.hex_04.hex_62.Def_RectangleTilingsProducerSliceShapes
-- name    : RectangleTilingsProducerSliceShapes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:16:02.456608+00:00
-- url     : https://prove2.me/theorems/0462f3e2-c844-5b61-b552-ddc25665ba69
-- title:
--   RectangleTilingsProducerSliceShapes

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
import Definitions.hex_ab.hex_3e.Def_RectangleTilingsOrientedWallTurnCollar
import Definitions.hex_09.hex_eb.Def_RectangleTilingsWallTurnCollar
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_db.hex_da.Def_RectangleTilingsClippedBoxRemoval
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual rectangle and oriented wall-turn producer slices have derived
collars. Simultaneous removal treats a touching wall/turn as one shape,
while separation and locality are checked against its literal components. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

inductive ProducerSliceShape (A : HalfOpenLatticeBox 2) : Type
  | rectangle (R : HalfOpenLatticeBox 2) (nested : R.IsNestedIn A)
      (positive : ∀ j, R.lower j < R.upper j) (nonspanning : TwoNonspanningCoordinates A R)
  | wallTurn (W T : HalfOpenLatticeBox 2) (s : Fin 2 → Bool) (xStart xEnd wallTop yEnd : ℤ)
      (wall : cornerFlipBox s W = lowerWallTurnWall (cornerFlipBox s A) xEnd wallTop)
      (turn : cornerFlipBox s T = lowerWallTurnStem xStart xEnd wallTop yEnd)
      (left : (cornerFlipBox s A).lower 0 < xStart) (width : xStart < xEnd)
      (right : xEnd < (cornerFlipBox s A).upper 0)
      (bottom : (cornerFlipBox s A).lower 1 < wallTop) (height : wallTop < yEnd)
      (top : yEnd < (cornerFlipBox s A).upper 1)

def ProducerSliceShape.region {A : HalfOpenLatticeBox 2} (S : ProducerSliceShape A) : Set (Site 2) := by
  cases S with
  | rectangle R _ _ _ => exact R.cells
  | wallTurn W T _ _ _ _ _ _ _ _ _ _ _ _ => exact W.cells ∪ T.cells

def ProducerSliceShape.components {A : HalfOpenLatticeBox 2} (S : ProducerSliceShape A) : Finset (HalfOpenLatticeBox 2) := by
  classical
  cases S with
  | rectangle R _ _ _ => exact {R}
  | wallTurn W T _ _ _ _ _ _ _ _ _ _ _ _ => exact {W, T}









end ContinuousRectangleTilings


