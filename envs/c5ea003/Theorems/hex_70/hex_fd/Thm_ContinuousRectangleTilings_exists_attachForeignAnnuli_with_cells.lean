-- Prove2me | Theorems.hex_70.hex_fd.Thm_ContinuousRectangleTilings_exists_attachForeignAnnuli_with_cells
-- name    : ContinuousRectangleTilings.exists_attachForeignAnnuli_with_cells
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:02:49.916845+00:00
-- url     : https://prove2.me/theorems/70fde567-8475-5fe8-8077-809be47cddb5
-- title:
--   Attaching literal foreign annuli to a coarse chart
-- statement:
--   Refine a coarse background chart outside outer foreign enclosures to a fat chart outside the actual inner foreign boxes. Each added annulus costs at most 27 cells, and every valid annular grid cell has an exact indexed occurrence in the resulting chart.
-- source:
--   Lean project Theorems/RectangleTilingsAttachForeignAnnuli.lean, lines 13–141. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Attach literal raw-rod annuli to one coarse exterior chart. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_attachForeignAnnuli_with_cells {V ι : Type} [Fintype V]
    (fat : ℕ) (hFat : 0 < fat) (coarse : ℤ) (hCoarse : (27 * fat : ℕ) < coarse)
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
    (I : Finset ι) (E R : ι → HalfOpenLatticeBox 3)
    (levels : Fin 3 → Finset ℤ)
    (background : ExteriorFatChart coarse (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (E r).finsetCells)))
    (hGrid : ∀ v, (background.cell v).IsGridCell levels)
    (hEndpoints : ∀ r ∈ I, ∀ j, (E r).lower j ∈ levels j ∧ (E r).upper j ∈ levels j)
    (hNest : ∀ r ∈ I, (E r).IsNestedIn B)
    (hR : ∀ r ∈ I, (R r).IsNestedIn (E r))
    (hInner : ∀ r ∈ I, ∀ j, (fat : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j - (E r).lower j = 0 ∨
      (fat : ℤ) ≤ (R r).lower j - (E r).lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (E r).upper j - (R r).upper j = 0 ∨
      (fat : ℤ) ≤ (E r).upper j - (R r).upper j)
    (hNonspan : ∀ r ∈ I, ProjectedRodExterior.NonspanningTwo (E r) (R r))
    (hPair : (I : Set ι).Pairwise fun r t => (E r).SeparatedBy (E t) 1)
    (hClear : ∀ r ∈ I, ∀ v, (E r).SeparatedBy (W v) 1)
    (hFace : ∀ r ∈ I, ∃ axis : Fin 3, ∃ reflected : Bool, if reflected then
      B.lower axis < (E r).lower axis ∧ (E r).lower axis < (R r).lower axis else
      (R r).upper axis < (E r).upper axis ∧ (E r).upper axis < B.upper axis) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)),
      A.count ≤ background.count + 27 * I.card ∧
      ∀ r ∈ I, ∀ c, AnnularGridValid (E r) (R r) c →
        ∃ v, A.cell v = annularGridCell (E r) (R r) c := by sorry
