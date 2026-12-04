-- Prove2me | Theorems.hex_91.hex_88.Thm_ContinuousRectangleTilings_exists_centralForeignChart_with_collars
-- name    : ContinuousRectangleTilings.exists_centralForeignChart_with_collars
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:43:36.818319+00:00
-- url     : https://prove2.me/theorems/918844c0-e3c9-5a9d-927b-830f2c47adfa
-- title:
--   Central exterior chart with literal foreign collars
-- statement:
--   Given a connected regular complement and sufficiently separated foreign boxes, construct a bounded fat chart of the central exterior outside both families. Each foreign box has its own enclosure with the requested available wall margins, and every valid local annular cell is explicitly present in the chart.
-- source:
--   Lean project Theorems/RectangleTilingsCentralForeignChart.lean, lines 98–229. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# A central physical chart with arbitrarily long foreign rods

Only regular enclosure endpoints enter the coarse grid. Each raw foreign
face is retained in an independent annular chart. Actual clipped collars
prove the coarse exterior connected, and actual free enclosure faces
attach every local chart. No raw global endpoint-spacing hypothesis is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes ProjectedRodExterior

theorem ContinuousRectangleTilings.exists_centralForeignChart_with_collars {V ι : Type} [Fintype V]
    (fat C : ℕ) (hFat : 0 < fat) (hC : 0 < C) (hWide : 27 * fat < C)
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3) (I : Finset ι)
    (R : ι → HalfOpenLatticeBox 3)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hWEndpoints : ∀ v, HasRegularEndpoints B C (W v))
    (hWConnected : RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))))
    (hWNonempty : (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty)
    (hNest : ∀ r ∈ I, (R r).IsNestedIn B)
    (hInner : ∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hNonspan : ∀ r ∈ I, NonspanningTwo B (R r))
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j)
    (hPair : (I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1))
    (hClear : ∀ r ∈ I, ∀ v, (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)),
      A.count ≤ ((2 * (Fintype.card V + I.card) + 2) * (2 * (Fintype.card V + I.card) + 2)) ^ 3 + 27 * I.card ∧
      ∃ E : ι → HalfOpenLatticeBox 3, (∀ r ∈ I, (R r).IsNestedIn (E r)) ∧
        ((I : Set ι).Pairwise fun r t => (E r).SeparatedBy (E t) 1) ∧
        (∀ r ∈ I, ∀ j,
          (B.lower j < (R r).lower j → (C : ℤ) ≤ (R r).lower j - (E r).lower j) ∧
          ((R r).upper j < B.upper j → (C : ℤ) ≤ (E r).upper j - (R r).upper j)) ∧
        ∀ r ∈ I, ∀ c, AnnularGridValid (E r) (R r) c →
          ∃ v, A.cell v = annularGridCell (E r) (R r) c := by sorry
