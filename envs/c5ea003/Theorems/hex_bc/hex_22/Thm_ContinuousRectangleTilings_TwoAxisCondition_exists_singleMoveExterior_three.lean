-- Prove2me | Theorems.hex_bc.hex_22.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_singleMoveExterior_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_singleMoveExterior_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:47:30.600225+00:00
-- url     : https://prove2.me/theorems/bc22a8f1-f200-5237-9ce7-18d8c50a1daa
-- title:
--   Filling a chart around a single array move
-- statement:
--   Let a three-dimensional palette satisfy the two-axis condition. At a sufficiently large common period it has uniform bounds for filling a positive exterior chart around one move. Whenever all chart cells share the stated periodic time interval and the optional input and output satisfy the separation, size, fit and charge hypotheses, the region outside those active boxes has a finite tile filling.
-- source:
--   Lean project Theorems/RectangleTilingsSingleMoveExterior.lean, lines 16–100.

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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_96.hex_f5.Def_RectangleTilingsFullHeightParkingFrames
import Definitions.hex_4a.hex_53.Def_RectangleTilingsSingleMoveChargeReadback
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Fill a period-height exterior around the actual stationary ribs.
The only old omissions in a normal block are the two original ports
of the moving channel, if its literal interval meets that block. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_singleMoveExterior_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum a : ℕ,
    0 < minimum ∧ minimum ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
    ∀ oldBound : ℕ, ∃ gap depth mesh : ℕ, 0 < mesh ∧
    ∀ {region : Finset (Site 3)} (A : ExteriorFatChart (mesh : ℤ) region)
      (movie : Fin 3) (time : ℤ) (height : ℕ)
      (input output : HalfOpenLatticeBox 3) (start finish : Fin A.count) (active : Prop),
    let H := fun b : Bool => if b then output else input
    let both := if active then input.finsetCells ∪ output.finsetCells else ∅
    (M : ℕ) ∣ height →
    (∀ v, (A.cell v).lower movie = time ∧ (A.cell v).upper movie = time + (height : ℤ)) →
    (active → finiteRegionCharge Q input.finsetCells + finiteRegionCharge Q output.finsetCells = 0) →
    input.SeparatedBy output (gap : ℤ) →
    (∀ b : Bool, active →
      let B := A.cell (if b then finish else start)
      (H b).IsNestedIn B ∧
      (∀ j, (minimum : ℤ) ≤ (H b).upper j - (H b).lower j ∧
        (H b).upper j - (H b).lower j ≤ (oldBound : ℤ)) ∧
      (((H b).lower movie = B.lower movie ∨ (gap : ℤ) ≤ (H b).lower movie - B.lower movie) ∧
        ((H b).upper movie = B.upper movie ∨ (gap : ℤ) ≤ B.upper movie - (H b).upper movie)) ∧
      (∀ j ≠ movie, B.lower j + (depth : ℤ) ≤ (H b).lower j ∧
        (H b).upper j + (depth : ℤ) ≤ B.upper j)) →
    FiniteRegionTiling Q (region \ both) := by sorry
