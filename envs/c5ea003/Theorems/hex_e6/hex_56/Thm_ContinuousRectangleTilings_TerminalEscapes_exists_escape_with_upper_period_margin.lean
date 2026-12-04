-- Prove2me | Theorems.hex_e6.hex_56.Thm_ContinuousRectangleTilings_TerminalEscapes_exists_escape_with_upper_period_margin
-- name    : ContinuousRectangleTilings.TerminalEscapes.exists_escape_with_upper_period_margin
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:56:32.207704+00:00
-- url     : https://prove2.me/theorems/e656c436-0450-5b4e-b4ca-f6657804e776
-- title:
--   An obstacle-free escape with an upper period margin
-- statement:
--   For a source box and target square in a planar ambient box, under the stated obstacle widths, source and target clearances, and room bounds, there is a three-piece escape. Its common transverse level is congruent to the source level modulo $M$, stays within the reach budget, and leaves at least one period above its width-$a$ band. The pieces contain the two endpoints and avoid every obstacle at clearance $g$.
-- source:
--   Lean project Theorems/RectangleTilingsTerminalEscapeGridMargin.lean, lines 13–84.

import Mathlib.Tactic.FinCases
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
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Spare one forbidden-column count to keep the native escape below the final partial grid cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

section
namespace ContinuousRectangleTilings.TerminalEscapes
end ContinuousRectangleTilings.TerminalEscapes
open ContinuousRectangleTilings
open ContinuousRectangleTilings.TerminalEscapes

open SparseDetours

theorem ContinuousRectangleTilings.TerminalEscapes.exists_escape_with_upper_period_margin {ι : Type} (I : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (P M width a g : ℕ) (hM : 0 < M) (hP : 0 < P) (hCard : I.card ≤ P - 1)
    (hWidth : ∀ i ∈ I, (O i).upper 1 - (O i).lower 1 ≤ (width : ℤ))
    (T B : HalfOpenLatticeBox 2) (q : Site 2)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, B.lower j ≤ q j ∧ q j + (a : ℤ) ≤ B.upper j)
    (hRoom : 2 * reach P M width a g + a ≤ B.upper 1 - B.lower 1)
    (hSource : ∀ i ∈ I, T.upper 0 + (g : ℤ) ≤ (O i).lower 0 ∨
      (O i).upper 0 + (g : ℤ) ≤ T.lower 0)
    (hTarget : ∀ i ∈ I, corridorClear a g (O i) 0 (q 0)) :
    ∃ y : ℤ, |y - T.lower 1| ≤ reach P M width a g ∧
      Int.ModEq (M : ℤ) y (T.lower 1) ∧
      (∀ k j, B.lower j ≤ (piece a T q y k).lower j ∧ (piece a T q y k).upper j ≤ B.upper j) ∧
      (∀ k j, (a : ℤ) ≤ (piece a T q y k).upper j - (piece a T q y k).lower j) ∧
      (∀ k i, i ∈ I → (piece a T q y k).SeparatedBy (O i) g) ∧
      T.finsetCells ⊆ (piece a T q y 0).finsetCells ∧
      (square a q).finsetCells ⊆ (piece a T q y 2).finsetCells ∧
      (∀ k, (piece a T q y k).lower 1 ≤ y ∧ y + a ≤ (piece a T q y k).upper 1) ∧
      y + (a : ℤ) + M ≤ B.upper 1 := by sorry
