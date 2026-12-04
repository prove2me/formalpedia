-- Prove2me | Theorems.hex_95.hex_68.Thm_ContinuousRectangleTilings_ExteriorFatChart_attach_corridorSleeves
-- name    : ContinuousRectangleTilings.ExteriorFatChart.attach_corridorSleeves
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:54:05.275627+00:00
-- url     : https://prove2.me/theorems/9568c866-bada-586c-a9cb-c7d717db2df5
-- title:
--   Attaching literal corridor sleeves while retaining the old chart
-- statement:
--   For a projected exterior chart with disjoint corridor arms, compatible endpoint cuts and a neighboring contact from every shell to the old region, the theorem constructs a chart after restoring every arm sleeve around its core. Every original cell is retained and at most 27 cells per sleeve are added.
-- source:
--   Lean project Theorems/RectangleTilingsNativeArmSleeveChart.lean, lines 72–154. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Attach the actual lateral arm sleeves without moving the marked outlet cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.ExteriorFatChart.attach_corridorSleeves {I : Type} [Fintype I] {fat : ℕ}
    {U : Finset (Site 3)} (A : ExteriorFatChart fat U) (hFat : 0 < fat)
    (arm core : I → HalfOpenLatticeBox 3) (axis : I → Fin 3)
    (shell : ∀ t, StraightCorridorShell (arm t) (core t) (axis t) (fat : ℤ))
    (hOutside : ∀ t, Disjoint U (arm t).finsetCells)
    (hPair : Pairwise fun t u => Disjoint (arm t).finsetCells (arm u).finsetCells)
    (levels : Fin 3 → Finset ℤ)
    (hA : ∀ v j, (A.cell v).lower j ∈ levels j ∧ (A.cell v).upper j ∈ levels j)
    (hArm : ∀ t j, (arm t).lower j ∈ levels j ∧ (arm t).upper j ∈ levels j)
    (hCore : ∀ t j, (core t).lower j ∈ levels j ∧ (core t).upper j ∈ levels j)
    (hGap : ∀ j l u, l ∈ levels j → u ∈ levels j → l < u → (fat : ℤ) ≤ u - l)
    (hContact : ∀ t, ∃ x ∈ (arm t).cells \ (core t).cells, ∃ y ∈ U, WireGridAdjacent y x) :
    let sleeve (t : I) := (arm t).finsetCells \ (core t).finsetCells
    ∃ B : ExteriorFatChart fat (U ∪ Finset.univ.biUnion sleeve),
      B.count ≤ A.count + 27 * Fintype.card I ∧
      ∀ v : Fin A.count, ∃ w, B.cell w = A.cell v := by sorry
