-- Prove2me | Theorems.hex_23.hex_25.Thm_ContinuousRectangleTilings_lowerWallTurnCollar_spec
-- name    : ContinuousRectangleTilings.lowerWallTurnCollar_spec
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:08:12.910156+00:00
-- url     : https://prove2.me/theorems/23251c66-bf43-5474-9c99-a87a2a7c9692
-- title:
--   A connected collar for a lower-wall turn
-- statement:
--   For the planar lower-wall turn with the stated strictly ordered coordinates in a containing rectangle, its explicit collar is nonempty and connected by unit lattice paths. It lies outside the wall and stem, stays within the union of their clipped outer collars, and contains every ambient exterior site adjacent to the wall or stem.
-- source:
--   Lean project Theorems/RectangleTilingsWallTurnCollar.lean, lines 51–147.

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
import Definitions.hex_09.hex_eb.Def_RectangleTilingsWallTurnCollar
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_db.hex_da.Def_RectangleTilingsClippedBoxRemoval
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual exposed collar of a wall strip followed by a turn. The
lower-left description is transported to the other wall orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.lowerWallTurnCollar_spec (A : HalfOpenLatticeBox 2) (xStart xEnd wallTop yEnd : ℤ)
    (hx : A.lower 0 < xStart) (hxx : xStart < xEnd) (hX : xEnd < A.upper 0)
    (hy : A.lower 1 < wallTop) (hyy : wallTop < yEnd) (hY : yEnd < A.upper 1) :
    let W := lowerWallTurnWall A xEnd wallTop
    let T := lowerWallTurnStem xStart xEnd wallTop yEnd
    let L := W.cells ∪ T.cells
    let collar := lowerWallTurnCollar A xStart xEnd wallTop yEnd
    RegionPathConnected LatticeUnitAdjacent collar ∧ collar.Nonempty ∧ collar ⊆ A.cells \ L ∧
      collar ⊆ (clippedBoxCollarOuter A W).cells ∪ (clippedBoxCollarOuter A T).cells ∧
      ∀ {u v}, u ∈ A.cells \ L → v ∈ L → LatticeUnitAdjacent u v → u ∈ collar := by sorry
