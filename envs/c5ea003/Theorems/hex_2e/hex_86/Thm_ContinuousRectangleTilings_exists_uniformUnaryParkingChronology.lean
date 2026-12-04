-- Prove2me | Theorems.hex_2e.hex_86.Thm_ContinuousRectangleTilings_exists_uniformUnaryParkingChronology
-- name    : ContinuousRectangleTilings.exists_uniformUnaryParkingChronology
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:38:00.651479+00:00
-- url     : https://prove2.me/theorems/2e8637cd-abed-5e49-b255-80be9a2580fe
-- title:
--   A uniform chronology of unary parking slots
-- statement:
--   Given a positive period $M$ and a minimum slot size, there is a positive period-divisible slot meeting that minimum. Any phase-matched interval long enough for the requested number of such slots admits a literal chronology with exactly that number of cells and width at least one slot in each cell. Every cell other than the last has exactly the slot width.
-- source:
--   Lean project Theorems/RectangleTilingsUnaryParkingChronology.lean, lines 13–83.

import Mathlib.Data.Finset.Sort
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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-! Reserve one chronological parking cell per source using a fixed
early slot width. An arbitrary periodic excess can be assigned to
the last literal cell without changing the earlier slots. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_uniformUnaryParkingChronology (M : ℕ+) (minimum : ℕ) :
    ∃ slot : ℕ, 0 < slot ∧ minimum ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ (count : ℕ) (start finish : ℤ),
      (0 < count ∨ start = finish) →
      (count * slot : ℕ) ≤ finish - start →
      finish ≡ start [ZMOD (M : ℤ)] →
      ∃ C : LiteralMovieChronology start finish M, C.count = count ∧
        (∀ k < C.count, slot ≤ (C.cell k).width) ∧
        (∀ k, k + 1 < C.count → (C.cell k).width = slot) := by sorry
