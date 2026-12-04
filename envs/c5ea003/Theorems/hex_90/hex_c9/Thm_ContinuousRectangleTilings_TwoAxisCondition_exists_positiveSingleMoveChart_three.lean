-- Prove2me | Theorems.hex_90.hex_c9.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveSingleMoveChart_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positiveSingleMoveChart_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:18:27.543846+00:00
-- url     : https://prove2.me/theorems/90c91eb3-51e2-5e5e-9a83-123d0262b57b
-- title:
--   A positive three-dimensional chart for a single move
-- statement:
--   For a three-dimensional palette with the two-axis condition and compatible period, the theorem tiles the union of disjoint chart cells outside the two prescribed endpoints of an active move. It assumes reachability between the endpoint cells, adequate shared face frames and cancelling endpoint charges. When the move is inactive, the same theorem tiles the whole chart.
-- source:
--   Lean project Theorems/RectangleTilingsPositiveSingleMoveChart.lean, lines 16–135. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and positive local geometry (lines 194–204).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_4a.hex_53.Def_RectangleTilingsSingleMoveChargeReadback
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

/-! Positively fill a fixed-mesh periodic chart with the two actual
endpoints of one channel move. The room requirements depend on the
size of a terminal and its charge catalogue, independently of the
number of stationary rods and the length of the route. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positiveSingleMoveChart_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum a : ℕ,
    0 < minimum ∧ minimum ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
    ∀ oldBound : ℕ, ∃ K gap room : ℕ, 0 < room ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] (cell : V → HalfOpenLatticeBox 3)
      (G : SimpleGraph V) (start finish : V) (movie : Fin 3)
      (input output : HalfOpenLatticeBox 3) (active : Prop),
    let old := fun v => (Finset.univ : Finset Bool).filter fun b =>
      active ∧ v = (if b then finish else start)
    let H := fun b : Bool => if b then output else input
    let both := if active then input.finsetCells ∪ output.finsetCells else ∅
    G.Reachable start finish →
    (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
    (∀ v, (M : ℤ) ∣ (cell v).upper movie - (cell v).lower movie) →
    (∀ v j, (room : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
    (active → finiteRegionCharge Q input.finsetCells + finiteRegionCharge Q output.finsetCells = 0) →
    (input.SeparatedBy output (gap : ℤ)) →
    (∀ b : Bool, active →
      let B := cell (if b then finish else start)
      (H b).IsNestedIn B ∧
      (∀ j, (minimum : ℤ) ≤ (H b).upper j - (H b).lower j ∧
        (H b).upper j - (H b).lower j ≤ (oldBound : ℤ)) ∧
      (∀ j, ((H b).lower j = B.lower j ∨ (gap : ℤ) ≤ (H b).lower j - B.lower j) ∧
        ((H b).upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - (H b).upper j))) →
    ∀ frame : ∀ u v, u < v → G.Adj u v → OrientedFatFaceFrame cell (a * M + gap) u v,
    (∀ u v hu ha j, j ≠ (frame u v hu ha).frame.axis →
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        (frame u v hu ha).frame.box.upper j - (frame u v hu ha).frame.box.lower j) →
    (∀ u v hu ha, Disjoint (frame u v hu ha).frame.box.finsetCells both) →
    FiniteRegionTiling Q ((Finset.univ.biUnion fun v => (cell v).finsetCells) \ both) := by sorry
