-- Prove2me | Theorems.hex_55.hex_80.Thm_ContinuousRectangleTilings_remove_clipped_boxes_connected_nonempty
-- name    : ContinuousRectangleTilings.remove_clipped_boxes_connected_nonempty
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:07:23.706842+00:00
-- url     : https://prove2.me/theorems/5580bd70-1492-5044-a7d5-486167793803
-- title:
--   Connectivity after removing separated clipped boxes
-- statement:
--   Removing disjoint positive boxes with two nonspanning coordinates from a connected nonempty box exterior preserves connectivity and nonemptiness if their clipped outer collars avoid the previously removed region and their boxes have unit separation.
-- source:
--   Lean project Theorems/RectangleTilingsClippedBoxRemoval.lean, lines 97–161. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal box collars clipped at ambient walls. Two nonspanning
coordinates suffice, including simultaneous contacts at corners. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes

theorem ContinuousRectangleTilings.remove_clipped_boxes_connected_nonempty {d : ℕ} {ι : Type}
    (B : HalfOpenLatticeBox d) (removed : Set (Site d)) (I : Finset ι) (Q : ι → HalfOpenLatticeBox d)
    (hConnected : RegionPathConnected LatticeUnitAdjacent (B.cells \ removed))
    (hNonempty : (B.cells \ removed).Nonempty)
    (hInside : ∀ i ∈ I, (Q i).IsNestedIn B)
    (hPositive : ∀ i ∈ I, ∀ j, (Q i).lower j < (Q i).upper j)
    (hNonspan : ∀ i ∈ I, TwoNonspanningCoordinates B (Q i))
    (hPair : (I : Set ι).Pairwise fun i j => (Q i).SeparatedBy (Q j) 1)
    (hAvoid : ∀ i ∈ I, Disjoint (clippedBoxCollarOuter B (Q i)).cells removed) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (Q i).cells})) ∧
      (B.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (Q i).cells})).Nonempty := by sorry
