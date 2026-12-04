-- Prove2me | Theorems.hex_b5.hex_1e.Thm_ContinuousRectangleTilings_exists_capCoreChart_containing_prescribed_room
-- name    : ContinuousRectangleTilings.exists_capCoreChart_containing_prescribed_room
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:48:49.32748+00:00
-- url     : https://prove2.me/theorems/b51e75d0-3f65-5fa3-bc7b-7f228d9886a1
-- title:
--   A cap chart containing a prescribed room in one cell
-- statement:
--   Given a three-dimensional cap box, a prescribed interior room and a finite family of sufficiently separated regular reserved boxes, the theorem gives a bounded exterior chart of the exact complement. A single marked chart cell contains the entire original room.
-- source:
--   Lean project Theorems/RectangleTilingsPrescribedCapChartRoom.lean, lines 17–207. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and reserved geometry (lines 194–204).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Retain an actual preselected endpoint room in the cap core chart. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

theorem ContinuousRectangleTilings.exists_capCoreChart_containing_prescribed_room
    {ι : Type} (I : Finset ι) (B room : HalfOpenLatticeBox 3) (raw : ι → HalfOpenLatticeBox 3)
    (fat C : ℕ) (hFat : 0 < fat) (hBig : 27 * fat < C)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hRoom : room.IsNestedIn B) (hRoomPos : ∀ j, room.lower j < room.upper j)
    (hRoomLower : ∀ j, 4 * (C : ℤ) ≤ room.lower j - B.lower j)
    (hRoomUpper : ∀ j, 4 * (C : ℤ) ≤ B.upper j - room.upper j)
    (hNest : ∀ p ∈ I, (raw p).IsNestedIn B)
    (hSize : ∀ p ∈ I, ∀ j, (C : ℤ) ≤ (raw p).upper j - (raw p).lower j)
    (hSpan : ∀ p ∈ I, NonspanningTwo B (raw p))
    (hLo : ∀ p ∈ I, ∀ j, (raw p).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (raw p).lower j - B.lower j)
    (hHi : ∀ p ∈ I, ∀ j, (raw p).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (raw p).upper j)
    (hPair : (I : Set ι).Pairwise fun p q => (raw p).SeparatedBy (raw q) (6 * (C : ℤ) + 1))
    (hClear : ∀ p ∈ I, room.SeparatedBy (raw p) (6 * (C : ℤ) + 1)) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \ I.biUnion (fun p => (raw p).finsetCells)),
      A.count ≤ ((2 * (I.card + 1) + 2) * (2 * (I.card + 1) + 2)) ^ 3 + 27 * I.card + 1 ∧
      ∃ mark, room.IsNestedIn (A.cell mark) := by sorry
