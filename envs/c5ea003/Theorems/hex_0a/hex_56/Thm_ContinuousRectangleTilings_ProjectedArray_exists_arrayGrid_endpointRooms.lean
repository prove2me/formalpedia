-- Prove2me | Theorems.hex_0a.hex_56.Thm_ContinuousRectangleTilings_ProjectedArray_exists_arrayGrid_endpointRooms
-- name    : ContinuousRectangleTilings.ProjectedArray.exists_arrayGrid_endpointRooms
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:57:58.294213+00:00
-- url     : https://prove2.me/theorems/0a561330-f31e-5f3c-9e57-fb357daadc0f
-- title:
--   Periodic rooms for endpoint cohorts on a grid
-- statement:
--   Assign a three-dimensional cubic room to each cohort with prescribed row and column labels. Under the width, depth and margin requirements, every room has the requested periodic side length, lies inside both labelled strips with the required margin, and is separated from every other room.
-- source:
--   Lean project Theorems/RectangleTilingsArrayEndpointRoomSlots.lean, lines 10–80. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement

/-! Reserve the actual periodic output rooms for the grid endpoints. -/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray

theorem ContinuousRectangleTilings.ProjectedArray.exists_arrayGrid_endpointRooms
    (B : HalfOpenLatticeBox 3) (M : ℕ+) (width side margin n rows cols : ℕ)
    (row : Fin n → Fin rows) (col : Fin n → Fin cols)
    (hWidth : 2 * margin + side ≤ width)
    (hDepth : ((2 * margin + side + n * (side + margin) : ℕ) : ℤ) ≤ B.upper 2 - B.lower 2)
    (hRows : (rows : ℤ) * (width : ℤ) ≤ B.upper 0 - B.lower 0)
    (hCols : (cols : ℤ) * (width : ℤ) ≤ B.upper 1 - B.lower 1)
    (hSide : 0 < side) (hPeriod : (M : ℕ) ∣ side) :
    ∃ room : Fin n → HalfOpenLatticeBox 3,
      (∀ p j, (room p).upper j - (room p).lower j = (side : ℤ)) ∧
      (∀ p j, (M : ℤ) ∣ (room p).upper j - (room p).lower j) ∧
      (∀ p j (C : HalfOpenLatticeBox 3),
        (C = arrayGridStrip B 0 width (row p).val ∨ C = arrayGridStrip B 1 width (col p).val) →
        C.lower j + (margin : ℤ) ≤ (room p).lower j ∧
        (room p).upper j + (margin : ℤ) ≤ C.upper j) ∧
      Pairwise (fun p q => (room p).SeparatedBy (room q) (margin : ℤ)) := by sorry
