-- Prove2me | Theorems.hex_32.hex_fa.Thm_ContinuousRectangleTilings_exists_periodic_lookaheadBox
-- name    : ContinuousRectangleTilings.exists_periodic_lookaheadBox
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:34:49.698102+00:00
-- url     : https://prove2.me/theorems/32fa27d5-5529-5723-9b54-363b235f4fa2
-- title:
--   A periodic lookahead box preserving wall contacts
-- statement:
--   Enclose a three-dimensional column and its prescribed free-face padding in a periodic reserve. The reserve retains the column's ambient wall contacts, clears the other ambient walls by the stated margin and has widths bounded by the original width, twice the padding and one period.
-- source:
--   Lean project Theorems/RectangleTilingsCapLookaheadBox.lean, lines 14–108. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

import Mathlib.Data.Nat.Find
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Periodic reserves around the complete bounded workspace of a neighboring event. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open StationaryColumnCollar

theorem ContinuousRectangleTilings.exists_periodic_lookaheadBox (A F : HalfOpenLatticeBox 3) (M : ℕ+) (padding margin bound : ℕ)
    (hF : F.IsNestedIn A) (hBound : ∀ j, F.upper j - F.lower j ≤ (bound : ℤ))
    (hRoom : ∀ j, (bound : ℤ) < A.upper j - A.lower j)
    (hGap : ∀ j,
      (F.lower j = A.lower j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤ F.lower j - A.lower j) ∧
      (F.upper j = A.upper j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤ A.upper j - F.upper j)) :
    ∃ E : HalfOpenLatticeBox 3,
      (ambientColumnCollar A F padding).IsNestedIn E ∧ E.IsNestedIn A ∧
      (∀ j, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j, E.upper j - E.lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, ((E.lower j = A.lower j ∧ F.lower j = A.lower j) ∨
          (F.lower j ≠ A.lower j ∧ (margin : ℤ) ≤ E.lower j - A.lower j)) ∧
        ((E.upper j = A.upper j ∧ F.upper j = A.upper j) ∨
          (F.upper j ≠ A.upper j ∧ (margin : ℤ) ≤ A.upper j - E.upper j))) := by sorry
