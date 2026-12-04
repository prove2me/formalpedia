-- Prove2me | Theorems.hex_7d.hex_b2.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveRoutedChart_of_localDegree_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRoutedChart_of_localDegree_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:55:05.328306+00:00
-- url     : https://prove2.me/theorems/7db26b74-ebef-596d-a60e-9dc51349d4a1
-- title:
--   Positive routed chart with bounded local degree
-- statement:
--   A three-dimensional chart with bounded old-hole data and bounded incident nonzero charge transfers per cell admits a positive tiling of its exact punctured region when all cell charge balances and face-frame constraints hold. The local geometric thresholds depend on the degree bound.
-- source:
--   Lean project Theorems/RectangleTilingsLocallyBoundedRoutedChart.lean, lines 53–192. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_c1.hex_fd.Def_RectangleTilingsLocallyBoundedRoutedChart
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Route charges from a fixed finite edge alphabet through a chart of
unbounded size. The positive local hole filler only sees the degree of
the routed subgraph, so its minimum widths do not grow with path length. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators Classical

namespace ContinuousRectangleTilings.RoutedFragmentHoles.Family

variable {V E : Type} [Fintype E] {P : Finset (Box 3)} {cell : V → HalfOpenLatticeBox 3} {M a K gap : ℕ}
    (F : Family (E := E) P cell M a K gap)









end ContinuousRectangleTilings.RoutedFragmentHoles.Family

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRoutedChart_of_localDegree_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum a : ℕ,
    0 < minimum ∧ minimum ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
    ∀ degree oldCount oldBound : ℕ, ∀ Q : Finset (RectangleChargeRing P),
    ∃ K gap room : ℕ, 0 < room ∧
    ∀ {V ι : Type} [Fintype V] [LinearOrder V] (cell : V → HalfOpenLatticeBox 3)
      (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3)
      (f : V → V → RectangleChargeRing P),
    (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
    (∀ v j, (room : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
    (∀ v, (old v).card ≤ oldCount) →
    (∀ v p, p ∈ old v → (H v p).IsNestedIn (cell v)) →
    (∀ v p, p ∈ old v → ∀ j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
      (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
    (∀ v p, p ∈ old v → ∀ j,
      ((H v p).lower j = (cell v).lower j ∨ (gap : ℤ) ≤ (H v p).lower j - (cell v).lower j) ∧
      ((H v p).upper j = (cell v).upper j ∨ (gap : ℤ) ≤ (cell v).upper j - (H v p).upper j)) →
    (∀ v, (old v : Set ι).Pairwise fun p q => (H v p).SeparatedBy (H v q) (gap : ℤ)) →
    (∀ u v, f u v ≠ 0 → u < v) →
    (∀ e : V × V, f e.1 e.2 ≠ 0 → f e.1 e.2 ∈ Q) →
    (∀ v, ((Finset.univ : Finset (V × V)).filter
      (fun e => f e.1 e.2 ≠ 0 ∧ (v = e.1 ∨ v = e.2))).card ≤ degree) →
    (∀ v, (∑ u, f u v) - (∑ u, f v u) =
      finiteRegionCharge P ((cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) →
    ∀ frame : ∀ e : V × V, f e.1 e.2 ≠ 0 → OrientedFatFaceFrame cell (a * M + gap) e.1 e.2,
    (∀ e h j, j ≠ (frame e h).frame.axis →
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        (frame e h).frame.box.upper j - (frame e h).frame.box.lower j) →
    (∀ e h, Disjoint (frame e h).frame.box.finsetCells
      ((old e.1).biUnion (fun p => (H e.1 p).finsetCells) ∪
        (old e.2).biUnion (fun p => (H e.2 p).finsetCells))) →
    FiniteRegionTiling P (Finset.univ.biUnion (fun v =>
      (cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) := by sorry
