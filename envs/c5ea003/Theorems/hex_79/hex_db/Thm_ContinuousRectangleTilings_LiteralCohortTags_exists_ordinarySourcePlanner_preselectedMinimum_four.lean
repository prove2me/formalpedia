-- Prove2me | Theorems.hex_79.hex_db.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_ordinarySourcePlanner_preselectedMinimum_four
-- name    : ContinuousRectangleTilings.LiteralCohortTags.exists_ordinarySourcePlanner_preselectedMinimum_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:32:22.076676+00:00
-- url     : https://prove2.me/theorems/79dbbcb1-06f7-5fd8-b68a-79808651015b
-- title:
--   Ordinary source planning with physical minima chosen first
-- statement:
--   Select the aperture, phase, array scale and native physical minimum before choosing the maximum number of ordinary sources. The resulting late planner receives the stationary count and requested clearances independently, and returns the scheduled event compiler at exactly the chosen early scalars.
-- source:
--   Lean project Theorems/RectangleTilingsOrdinarySourcePlanner.lean, lines 31–148. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose the actual source budget before stationary or parking geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 18500
noncomputable section

section
namespace ContinuousRectangleTilings.LiteralCohortTags
end ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.LiteralCohortTags.exists_ordinarySourcePlanner_preselectedMinimum_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ Dq : ℕ, 0 < Dq ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    Dq ≤ (M : ℕ) → ∀ floor : ℕ, ∃ width : ℕ, 0 < width ∧ floor ≤ width ∧
    ∀ guard : ℤ, 0 ≤ guard → ∃ phase : OrdinarySourcePhase M,
    ∀ reserve : ℕ, (phase.period : ℤ) ∣ (reserve : ℤ) → 0 < reserve →
    ∀ scaleFloor : ℕ, ∃ scale : ℕ,
      0 < scale ∧ scaleFloor ≤ scale ∧ Nat.ModEq (phase.period : ℕ) scale 1 ∧ Nat.ModEq (M : ℕ) scale 1 ∧
    ∀ collarFloor fatFloor padFloor openingFloor physicalFloor : ℕ,
    ∃ physicalMinimum nodeAperture fineT pad opening : ℕ, physicalFloor ≤ physicalMinimum ∧
      ∀ maxPorts : ℕ,
    ∃ (E : OrdinaryScalarInputs M) (bound : ℕ),
      E.physicalMinimum = physicalMinimum ∧ E.nodeAperture = nodeAperture ∧ E.fineT = fineT ∧
      E.pad = pad ∧ E.opening = opening ∧ E.period = phase.period ∧ E.scale = scale ∧ E.reserve = reserve ∧ E.maxPorts = maxPorts ∧
      E.minimum = phase.minimum ∧ E.aperture = phase.aperture ∧ E.sourceRadius = phase.sourceRadius ∧
      E.collarCutoff = phase.collarCutoff ∧ E.need = phase.need ∧ E.guard = guard ∧
      collarFloor ≤ E.collarMargin ∧ fatFloor ≤ E.nodeAperture ∧ padFloor ≤ E.pad ∧
      openingFloor ≤ E.opening ∧ physicalFloor ≤ E.physicalMinimum ∧
      (phase.period : ℕ) ∣ E.fineT ∧ (M : ℕ) ∣ E.fineT ∧
      ∀ stationaryBound : ℕ, ∃ qFat qClear : ℕ, 0 < qFat ∧ 0 < qClear ∧
      ∀ (requestedArrayGap stationaryMinimum stationaryGuard : ℕ),
      ∃ L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard,
        ShoulderedScheduledEventAtScalars P movie M width E.minimum phase.lower phase.upper E.aperture E.guard
          E.sourceRadius E.collarCutoff E.need E.period E.reserve E.scale E.nativeK E.nativeFat
          E.periodicFat E.receiverK E.receiverAperture E.pad E.fineT E.maxPorts stationaryBound E.arrayBound
          E.regularFat E.regularClear L.packetGap L.receiverDepth L.chartFat E.nativeGap E.nativeDepth bound := by sorry
