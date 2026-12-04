-- Prove2me | Theorems.hex_dc.hex_ae.Thm_ContinuousRectangleTilings_ProjectedArray_PositiveArrayStage_keepStationaryArraysDuringBirth
-- name    : ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage.keepStationaryArraysDuringBirth
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:56:14.463706+00:00
-- url     : https://prove2.me/theorems/dcae3185-6daf-558d-b710-cf0ae9e51d70
-- title:
--   Retaining stationary arrays during a positive birth stage
-- statement:
--   Given a positive array-birth stage whose reserved region contains the full columns of a separated stored inventory, suppose its height is at least the common movie period and divisible by it. There is a positive stage over the same time interval keeping only the original physical reservation. Its input is phase-matched to the stored array, and its output has precisely the stored and newly born carriers, with unchanged born heights and stored heights congruent modulo the period.
-- source:
--   Lean project Theorems/RectangleTilingsStationaryDuringBirth.lean, lines 40–113.

import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Keep existing array carriers through a literal event stage. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000

noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage.keepStationaryArraysDuringBirth
    (M : ℕ+) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (stored born : ArrayBoundary P movie scale) (base : Finset (Site 3))
    (start : ℤ) (height : ℕ) (keep : Finset (Site 4)) (hScale : 0 < scale)
    (hPeriod : (M : ℕ) ∣ height) (hHeight : (M : ℕ) ≤ height)
    (hInside : stored.footprintSupport ⊆ base)
    (hBorn : born.Fits (base \ stored.footprintSupport) height)
    (hKeep : Disjoint keep (extrudedRegion movie start height stored.footprintSupport))
    (stage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
      (keep ∪ extrudedRegion movie start height stored.footprintSupport) start height) :
    ∃ L R : ArrayBoundary P movie scale,
      L.PhaseMatched (M : ℕ) stored ∧
      R.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq (M : ℕ) (R.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, R.height p = born.height p) ∧
      PositiveArrayStage base L R keep start height := by sorry
