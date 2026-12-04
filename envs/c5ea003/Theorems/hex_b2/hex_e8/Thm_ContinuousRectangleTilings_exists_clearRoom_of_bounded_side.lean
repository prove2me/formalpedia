-- Prove2me | Theorems.hex_b2.hex_e8.Thm_ContinuousRectangleTilings_exists_clearRoom_of_bounded_side
-- name    : ContinuousRectangleTilings.exists_clearRoom_of_bounded_side
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:25:52.022477+00:00
-- url     : https://prove2.me/theorems/b2e86ec2-ea9c-5e08-957a-e7eeef4199a6
-- title:
--   A clear room around obstacles with one bounded side
-- statement:
--   A finite family of obstacles in a large box leaves a cubical room of the requested side and boundary margin, separated from every obstacle by the stated gap, provided each obstacle is short on at least one coordinate.
-- source:
--   Lean project Theorems/RectangleTilingsClearRoom.lean, lines 10–77. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! A common private room can avoid a finite family of thin projections. -/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_clearRoom_of_bounded_side {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d)
    (I : Finset ι) (H : ι → HalfOpenLatticeBox d) (bound side gap margin : ℕ)
    (hSmall : ∀ p ∈ I, ∃ j, (H p).upper j - (H p).lower j ≤ (bound : ℤ))
    (hWide : ∀ j, ((((I.card + 1) * (side + bound + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
      B.upper j - B.lower j) :
    ∃ R : HalfOpenLatticeBox d, (∀ j, R.upper j - R.lower j = (side : ℤ)) ∧
      (∀ j, B.lower j + (margin : ℤ) ≤ R.lower j ∧ R.upper j + (margin : ℤ) ≤ B.upper j) ∧
      (∀ p ∈ I, R.SeparatedBy (H p) (gap : ℤ)) := by sorry
