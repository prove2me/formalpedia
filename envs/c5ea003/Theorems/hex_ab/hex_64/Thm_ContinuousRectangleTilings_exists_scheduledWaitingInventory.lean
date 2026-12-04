-- Prove2me | Theorems.hex_ab.hex_64.Thm_ContinuousRectangleTilings_exists_scheduledWaitingInventory
-- name    : ContinuousRectangleTilings.exists_scheduledWaitingInventory
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:56:13.785792+00:00
-- url     : https://prove2.me/theorems/ab648659-6974-58f3-9de8-9d2f6c9c3660
-- title:
--   The waiting inventory in a positive event-free interval
-- statement:
--   Take a positive movie interval that misses all scheduled event bands. Suppose the original holes meet the directional and separation hypotheses, their run windows and ordinary endpoints are assigned to the bands as specified, and the punctured ambient box has zero charge. A scheduled waiting inventory for the interval then exists with the actual projected ordinary holes and neutral slice.
-- source:
--   Lean project Theorems/RectangleTilingsScheduledWaitingInventory.lean, lines 90–170.

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact bounded stationary inventory in any genuine gap of the
physical event schedule. Original physical labels are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.exists_scheduledWaitingInventory {P : Finset (Box 4)} {ι β : Type}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M minimum bound gap : ℕ) (kind : ι → DirectionalHoleKind movie)
    (bands : Finset β) (band : β → EventInterval)
    (start finish lo : ℤ) (length padding : ℕ)
    (hLength : 0 < length)
    (hSpan : ambient.lower movie ≤ start ∧ start ≤ lo ∧ lo + (length : ℤ) ≤ finish ∧ finish ≤ ambient.upper movie)
    (hClear : ∀ C ∈ bands, (band C).upper ≤ lo ∨ lo + (length : ℤ) ≤ (band C).lower)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible ambient (hole p) movie M minimum bound gap (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (gap : ℤ))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0)
    (hRuns : ∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ bands,
      (if (hole p).lower movie = ambient.lower movie then (band C).lower = start
        else (band C).lower + (padding : ℤ) ≤ (hole p).lower movie) ∧
      (if (hole p).upper movie = ambient.upper movie then (band C).upper = finish
        else (hole p).upper movie + (padding : ℤ) ≤ (band C).upper))
    (hEnds : ∀ p ∈ I, (kind p).isBaseRun = false →
      ((hole p).lower movie ≠ ambient.lower movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).lower movie ∧ (hole p).lower movie ≤ (band C).upper) ∧
      ((hole p).upper movie ≠ ambient.upper movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).upper movie ∧ (hole p).upper movie ≤ (band C).upper)) :
    Nonempty (ScheduledWaitingInventory P ambient I hole movie minimum bound gap kind lo length) := by sorry
