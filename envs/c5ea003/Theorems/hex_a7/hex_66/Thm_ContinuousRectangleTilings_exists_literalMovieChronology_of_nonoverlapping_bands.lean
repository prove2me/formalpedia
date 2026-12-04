-- Prove2me | Theorems.hex_a7.hex_66.Thm_ContinuousRectangleTilings_exists_literalMovieChronology_of_nonoverlapping_bands
-- name    : ContinuousRectangleTilings.exists_literalMovieChronology_of_nonoverlapping_bands
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:20:21.474018+00:00
-- url     : https://prove2.me/theorems/a7661b86-151d-5cf1-8db5-65fb2ba6ae8e
-- title:
--   A literal chronology retaining nonoverlapping reserved bands
-- statement:
--   Given finite, nonoverlapping positive-width bands with compatible phases, the theorem extends their endpoints to a literal chronology across the stated interval. Every supplied band remains one whole cell and the total cell count is at most twice the number of bands plus one.
-- source:
--   Lean project Theorems/RectangleTilingsLiteralMovieChronology.lean, lines 212–274. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and size bounds (lines 194–204).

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

/-!
# Literal chronological cells of the actual movie cut grid

Increasing actual cut levels give a bounded finite chronology. Every
reserved event or collector interval is retained whole, and every cell
has its literal periodic height and adjacent physical endpoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators Classical



namespace ContinuousRectangleTilings.LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)



























end ContinuousRectangleTilings.LiteralMovieChronology

theorem ContinuousRectangleTilings.exists_literalMovieChronology_of_nonoverlapping_bands {ι : Type*} (I : Finset ι)
    (band : ι → EventInterval) (start finish : ℤ) (M : ℕ+)
    (hOrder : start ≤ finish) (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hBand : ∀ p ∈ I, start ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧ (band p).upper ≤ finish)
    (hPhase : ∀ p ∈ I, (band p).lower ≡ start [ZMOD (M : ℤ)] ∧ (band p).upper ≡ start [ZMOD (M : ℤ)])
    (hApart : (I : Set ι).Pairwise fun p q =>
      (band p).upper ≤ (band q).lower ∨ (band q).upper ≤ (band p).lower) :
    ∃ C : LiteralMovieChronology start finish M,
      C.count ≤ 2 * I.card + 1 ∧ ∀ p ∈ I, ∃ k < C.count, C.cell k = band p := by sorry
