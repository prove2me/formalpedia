-- Prove2me | Theorems.hex_c0.hex_ff.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_actualMachineEarlyScalars_orderedApertureFirst_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_actualMachineEarlyScalars_orderedApertureFirst_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T14:02:13.859508+00:00
-- url     : https://prove2.me/theorems/c0ffe78e-fab1-573c-875f-611b519d7042
-- title:
--   Early machine scalars with ordered aperture selection
-- statement:
--   Choose the machine's physical and exterior minima, aperture, terminal width and phase pad before the raw width and original guard floors are given. The early record provides the guarded machine builder, the collector face builder, the registered collar solver and the fixed-bank projected exterior compiler at those exact values.
-- source:
--   Lean project Theorems/RectangleTilingsActualMachineStartupScalars.lean, lines 65–180. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_fc.hex_e9.Def_RectangleTilingsActualMachineStartupContracts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose the actual machine aperture and births before the source counts,
then make the track, collar, and projected exterior choices after those counts. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray
open scoped Classical



namespace ContinuousRectangleTilings.ActualMachineEarlyScalars









end ContinuousRectangleTilings.ActualMachineEarlyScalars

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_actualMachineEarlyScalars_orderedApertureFirst_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ physicalMinimum exteriorMinimum : ℕ, 0 < physicalMinimum ∧ 0 < exteriorMinimum ∧ exteriorMinimum ≤ (M : ℕ) ∧
    ∀ a, physicalMinimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ apertureFloor terminalFloor phasePadFloor : ℕ, terminalFloor ≤ apertureFloor →
    ∃ aperture terminal pad : ℕ, 0 < aperture ∧ apertureFloor ≤ aperture ∧ terminalFloor ≤ terminal ∧ phasePadFloor ≤ pad ∧
      terminal ≤ aperture ∧
    ∀ rawFloor originalGuardFloor : ℕ,
    ∃ E : ActualMachineEarlyScalars,
      E.aperture = aperture ∧ E.terminalWidth = terminal ∧ E.phasePad = pad ∧
      E.rawBound = max rawFloor (max (aperture + (M : ℕ)) (terminal + (M : ℕ))) ∧
      E.minimumPhysical = physicalMinimum ∧ E.exteriorMinimum = exteriorMinimum ∧
      0 < E.aperture ∧ 0 < E.stageHeight ∧ 0 < E.scaleMinimum ∧ 0 < E.rodMinimum ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ E.transverse ≤ E.aperture ∧ max E.rodMinimum E.minimumPort ≤ E.aperture ∧
      rawFloor ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧ E.terminalWidth + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.terminalWidth ∧ terminalFloor ≤ E.terminalWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max originalGuardFloor E.separation ≤ E.originalGuard ∧
      (M : ℕ) ∣ E.stageHeight ∧ (M : ℕ) ∣ (E.fine : ℕ) ∧
      0 < E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ∣ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      (∀ j, E.collarNeeds j ≤ E.slotNeed) ∧
      (∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
        ∀ N, ∃ trackCount exportBound : ℕ,
        ∀ trackSpace, ∃ arrayGap roomFloor : ℕ,
          OwnedMachineCompilerAt P M movie E.aperture E.stageHeight scale N trackCount exportBound
            trackSpace arrayGap roomFloor (E.originalGuard : ℤ)) ∧
      (∀ exportBound obstacleCount sourceBound obstacleBound gap margin, ∃ roomWidth : ℕ, 0 < roomWidth ∧
        MachineCollectorFaceCompilerAt P M movie E.terminalWidth E.slotNeed E.transverse E.slot E.aperture
          exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth) ∧
      (∀ scale, E.scaleMinimum ≤ scale → ∀ physicalBound nativeCount sourceCount trackCount,
        ∃ L : ActualMachineCollarScalars, 0 < L.guard ∧ 0 < L.width ∧ 0 < L.height ∧
          L.sourceGap = max (L.guard + (E.rodMinimum + 2 * (E.fine : ℕ) : ℕ)) (E.separation : ℤ) ∧
          RegisteredMachineCollarCompilerAt P M movie E.minimumPort E.minimumPhysical E.rodMinimum
            E.rawBound E.terminalWidth E.phasePad E.clearance E.separation E.collarNeeds E.fine
            scale physicalBound nativeCount sourceCount trackCount L.roomGap L.roomFloor L.guard L.width L.height L.sourceGap) ∧
      (∀ laneCount oldCount oldBound, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
        BankedMachineExteriorCompilerAt P M movie E.exteriorMinimum laneCount oldCount oldBound fat clearance) := by sorry
