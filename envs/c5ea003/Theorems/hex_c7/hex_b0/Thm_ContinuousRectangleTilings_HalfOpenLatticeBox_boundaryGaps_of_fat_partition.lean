-- Prove2me | Theorems.hex_c7.hex_b0.Thm_ContinuousRectangleTilings_HalfOpenLatticeBox_boundaryGaps_of_fat_partition
-- name    : ContinuousRectangleTilings.HalfOpenLatticeBox.boundaryGaps_of_fat_partition
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:05:02.833393+00:00
-- url     : https://prove2.me/theorems/c7b09404-77ce-59c9-be40-6d59614babc4
-- title:
--   Boundary gaps in a partition of fat boxes
-- statement:
--   In a partition of a lattice box by disjoint nested boxes whose side lengths are all at least a positive gap, every face of each part either lies on the corresponding ambient wall or has at least that gap of clearance.
-- source:
--   Lean project Theorems/RectangleTilingsFatPartitionGaps.lean, lines 11–110. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Fat rectangular partitions give exact normal clearance at every port. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

section
namespace ContinuousRectangleTilings.HalfOpenLatticeBox
end ContinuousRectangleTilings.HalfOpenLatticeBox
open ContinuousRectangleTilings
open ContinuousRectangleTilings.HalfOpenLatticeBox

theorem ContinuousRectangleTilings.HalfOpenLatticeBox.boundaryGaps_of_fat_partition {d : ℕ} {ι : Type*}
    (B : HalfOpenLatticeBox d) (I : Finset ι) (C : ι → HalfOpenLatticeBox d) (g : ℤ)
    (hg : 0 < g) (hWide : ∀ p ∈ I, ∀ j, g ≤ (C p).upper j - (C p).lower j)
    (hNest : ∀ p ∈ I, (C p).IsNestedIn B)
    (hApart : (I : Set ι).PairwiseDisjoint fun p => (C p).finsetCells)
    (hCover : I.biUnion (fun p => (C p).finsetCells) = B.finsetCells)
    (p : ι) (hp : p ∈ I) (axis : Fin d) :
    ((C p).lower axis = B.lower axis ∨ g ≤ (C p).lower axis - B.lower axis) ∧
      ((C p).upper axis = B.upper axis ∨ g ≤ B.upper axis - (C p).upper axis) := by sorry
