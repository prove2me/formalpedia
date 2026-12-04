-- Prove2me | Definitions.hex_09.hex_eb.Def_RectangleTilingsWallTurnCollar
-- name    : RectangleTilingsWallTurnCollar
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:00:54.409112+00:00
-- url     : https://prove2.me/theorems/09eb5d32-1563-5fc8-a28c-ccb7d26ec0ec
-- title:
--   RectangleTilingsWallTurnCollar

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
import Definitions.hex_db.hex_da.Def_RectangleTilingsClippedBoxRemoval
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual exposed collar of a wall strip followed by a turn. The
lower-left description is transported to the other wall orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

 def rectangle (xlo xhi ylo yhi : ℤ) : HalfOpenLatticeBox 2 :=
  ⟨![xlo, ylo], ![xhi, yhi]⟩





def lowerWallTurnWall (A : HalfOpenLatticeBox 2) (xEnd wallTop : ℤ) : HalfOpenLatticeBox 2 :=
  rectangle (A.lower 0) xEnd (A.lower 1) wallTop

def lowerWallTurnStem (xStart xEnd wallTop yEnd : ℤ) : HalfOpenLatticeBox 2 :=
  rectangle xStart xEnd wallTop yEnd

def lowerWallTurnCollar (A : HalfOpenLatticeBox 2) (xStart xEnd wallTop yEnd : ℤ) : Set (Site 2) :=
  (((rectangle xEnd (xEnd + 1) (A.lower 1) (yEnd + 1)).cells ∪
    (rectangle (xStart - 1) (xEnd + 1) yEnd (yEnd + 1)).cells) ∪
    (rectangle (xStart - 1) xStart wallTop (yEnd + 1)).cells) ∪
    (rectangle (A.lower 0) xStart wallTop (wallTop + 1)).cells



end ContinuousRectangleTilings


