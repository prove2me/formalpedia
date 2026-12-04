-- Prove2me | Theorems.hex_11.hex_cb.Thm_ContinuousRectangleTilings_exists_taggedEventChronology
-- name    : ContinuousRectangleTilings.exists_taggedEventChronology
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:57:59.147595+00:00
-- url     : https://prove2.me/theorems/11cb68ef-1041-5ad8-b3da-f965ac20d5c2
-- title:
--   A literal chronology containing all prescribed event bands
-- statement:
--   Given finitely many separated positive event bands in an interval whose endpoints have the same period phase, suppose every band endpoint has that phase. There is a literal periodic chronology with at most $2|I|+1$ cells which includes every band exactly as a cell. Each noninitial cell that is not an event band has an event band immediately before it.
-- source:
--   Lean project Theorems/RectangleTilingsTaggedEventChronology.lean, lines 65–136.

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

/-! Literal band-endpoint chronologies retain their original event
labels.  Every noninitial gap immediately follows an original band;
there are no synthetic consecutive waiting cells.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

namespace ContinuousRectangleTilings.LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)







end ContinuousRectangleTilings.LiteralMovieChronology

theorem ContinuousRectangleTilings.exists_taggedEventChronology {ι : Type} (I : Finset ι) (band : ι → EventInterval)
    (start finish : ℤ) (M : ℕ+) (hOrder : start ≤ finish)
    (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hBand : ∀ p ∈ I, start ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧ (band p).upper ≤ finish)
    (hPhase : ∀ p ∈ I, (band p).lower ≡ start [ZMOD (M : ℤ)] ∧ (band p).upper ≡ start [ZMOD (M : ℤ)])
    (hApart : (I : Set ι).Pairwise fun p q => (band p).Separated (band q)) :
    ∃ C : LiteralMovieChronology start finish M,
      C.count ≤ 2 * I.card + 1 ∧
      (∀ p ∈ I, ∃ k < C.count, C.cell k = band p) ∧
      ∀ k < C.count, 0 < k → (∀ p ∈ I, C.cell k ≠ band p) →
        ∃ p ∈ I, C.cell (k - 1) = band p := by sorry
