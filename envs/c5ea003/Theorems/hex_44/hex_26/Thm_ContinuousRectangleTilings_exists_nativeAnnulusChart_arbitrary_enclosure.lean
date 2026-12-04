-- Prove2me | Theorems.hex_44.hex_26.Thm_ContinuousRectangleTilings_exists_nativeAnnulusChart_arbitrary_enclosure
-- name    : ContinuousRectangleTilings.exists_nativeAnnulusChart_arbitrary_enclosure
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:55:09.652228+00:00
-- url     : https://prove2.me/theorems/442677be-248a-595a-a536-dae3afd702bf
-- title:
--   Fat chart in an arbitrary native annular enclosure
-- statement:
--   Construct a bounded fat chart of the annulus between an actual native escape region and a larger enclosing prism. It uses the literal native endpoint cuts and contains a marked cell at the chosen normal face and transverse corner with the requested receiver dimensions.
-- source:
--   Lean project Theorems/RectangleTilingsNativeAnnulusArbitraryEnclosure.lean, lines 16–146. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A new outer enclosure may use the actual selected common grid phase.
The old native cuts remain literal, separated from the outer faces by
verified fat gaps or exact contact. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem ContinuousRectangleTilings.exists_nativeAnnulusChart_arbitrary_enclosure (start : ℤ) (height mesh fat normalRoom sideRoom : ℕ)
    (T E B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ) (reflected : Bool) (corner : Fin 2 → Bool)
    (hMesh : 0 < mesh) (hFat : 0 < fat) (hSide : 0 < sideRoom)
    (hFM : fat ≤ mesh) (hFH : fat ≤ height) (hNH : normalRoom ≤ height)
    (hT : T.IsNestedIn E) (hTFat : ∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0)
    (hQInside : ∀ j, E.lower j < q j ∧ q j + (mesh : ℤ) < E.upper j)
    (hyInside : E.lower 1 ≤ y ∧ y + (mesh : ℤ) ≤ E.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < E.upper j - E.lower j)
    (hLowerGap : ∀ j, E.lower j = (hull mesh T q y).lower j ∨ (fat : ℤ) ≤ (hull mesh T q y).lower j - E.lower j)
    (hUpperGap : ∀ j, E.upper j = (hull mesh T q y).upper j ∨ (fat : ℤ) ≤ E.upper j - (hull mesh T q y).upper j) (hTGrid : HasRegularEndpoints B mesh T)
    (hQGrid : ∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ)))
    (hYGrid : RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ)))
    (hEWidth : ∀ j, (sideRoom : ℤ) ≤ E.upper j - E.lower j)
    (hCorner : ∀ j, if corner j then E.lower j + (sideRoom : ℤ) ≤ (hull mesh T q y).lower j
      else (hull mesh T q y).upper j + (sideRoom : ℤ) ≤ E.upper j) :
    ∃ C : ExteriorFatChart fat (nativeCapAnnulus start height mesh T E q y),
      C.count ≤ ((2 + 2 * 7) * (2 + 2 * 7)) ^ 3 ∧
      (∀ v, (C.cell v).IsGridCell
        (bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y))) ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn (tailPrismBox start height E) ∧
        (if reflected then (C.cell v).lower 0 = start else (C.cell v).upper 0 = start + height) ∧
        (normalRoom : ℤ) ≤ (C.cell v).upper 0 - (C.cell v).lower 0 ∧
        (∀ j : Fin 2, (if corner j then (C.cell v).lower j.succ = E.lower j
          else (C.cell v).upper j.succ = E.upper j) ∧
          (sideRoom : ℤ) ≤ (C.cell v).upper j.succ - (C.cell v).lower j.succ) := by sorry
