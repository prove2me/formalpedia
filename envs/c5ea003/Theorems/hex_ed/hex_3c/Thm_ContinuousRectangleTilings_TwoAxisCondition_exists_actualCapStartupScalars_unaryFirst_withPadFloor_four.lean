-- Prove2me | Theorems.hex_ed.hex_3c.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_actualCapStartupScalars_unaryFirst_withPadFloor_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_actualCapStartupScalars_unaryFirst_withPadFloor_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:30:50.992324+00:00
-- url     : https://prove2.me/theorems/ed3c6b8c-a7fc-54b0-9bdd-f0a8c1e303c6
-- title:
--   Upper-cap parameters with parking chosen before late separation
-- statement:
--   For a sufficiently large common period, the theorem chooses the cap aperture and phase padding from their early floors and then gives startup scalars for emission, native geometry and timed parking. After the spatial and source counts are fixed it chooses the unary native clearance, source gap and positive room before the final requested array gap and cap space.
-- source:
--   Lean project Theorems/RectangleTilingsActualCapStartupScalars.lean, lines 114–236. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and count-first bounds (lines 194–204).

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose the early source dimensions and cap height before the physical
minimum and run bound. Choose the recoding time from the port counts,
then select the positive collar's guards and geometric room sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray



namespace ContinuousRectangleTilings.ActualCapStartupScalars

variable {M : ℕ+} (E : ActualCapStartupScalars M)









end ContinuousRectangleTilings.ActualCapStartupScalars



namespace ContinuousRectangleTilings.ActualCapLateScalars

variable {M : ℕ+} (L : ActualCapLateScalars M)















end ContinuousRectangleTilings.ActualCapLateScalars

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_actualCapStartupScalars_unaryFirst_withPadFloor_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ transverse minimumPort minimumPhysical rodMinimum : ℕ,
    0 < transverse ∧ 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < rodMinimum ∧ rodMinimum ≤ (M : ℕ) ∧
    ∀ apertureFloor phasePadFloor : ℕ,
    ∃ aperture phasePad : ℕ, 0 < aperture ∧ apertureFloor ≤ aperture ∧ phasePadFloor ≤ phasePad ∧
    ∀ otherRawWidth terminalFloor guardFloor emitPadFloor : ℕ,
    ∃ E : ActualCapStartupScalars M,
      E.transverse = transverse ∧ E.minimumPort = minimumPort ∧ E.minimumPhysical = minimumPhysical ∧
      E.rodMinimum = rodMinimum ∧ E.aperture = aperture ∧ E.phasePad = phasePad ∧
      E.minWidth = max minimumPort terminalFloor ∧ E.rawBound = max otherRawWidth (aperture + (M : ℕ)) ∧
      0 < E.aperture ∧ 0 < E.minimumPhysical ∧ 0 < E.scaleMinimum ∧ 0 < E.radius ∧
      0 < E.topFloor ∧ E.transverse ≤ E.aperture ∧ E.minimumPort ≤ E.aperture ∧
      E.rodMinimum ≤ E.aperture ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ otherRawWidth ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.minWidth ∧ terminalFloor ≤ E.minWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max E.aperture (max E.clearance (E.phasePad + (M : ℕ))) ≤ E.capPad ∧
      emitPadFloor ≤ E.capPad ∧ E.phasePad + (M : ℕ) ≤ E.clearance ∧
      max guardFloor (max E.clearance E.separation) ≤ E.capGuard ∧
      0 < E.slot ∧ (M : ℕ) ∣ E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse ∧
      ActualCapNativeColumnCompiler P M movie E.capPad E.radius E.nativeTop ∧
      ActualCapLookaheadCompiler P M E.lookaheadTop ∧
      ActualCapAttachedChartCompiler P M E.attachedTop ∧
      ActualCapStandaloneChartCompiler P M E.standaloneTop ∧
      ∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
      ∀ capCount, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
      ∀ physicalBound nativeCount sourceCount : ℕ,
      ∃ nativeGuard sourceGap positiveRoom : ℕ, 0 < nativeGuard ∧ 0 < sourceGap ∧ 0 < positiveRoom ∧
      ∀ requestedGap requestedSpace : ℕ,
      ∃ L : ActualCapLateScalars M,
        L.nativeGuard = nativeGuard ∧ L.sourceGap = sourceGap ∧ L.positiveRoom = positiveRoom ∧
        0 < L.nativeGuard ∧ 0 < L.sourceGap ∧ 0 < L.positiveRoom ∧
        requestedGap ≤ L.arrayGap ∧ L.nativeGuard ≤ L.arrayGap ∧
        requestedSpace ≤ L.space ∧ L.sourceGap ≤ L.space ∧
        L.space ≤ L.eventPadding ∧ (M : ℕ) ∣ L.eventPadding ∧
        ActualCapEmitterCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
          scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) L.roomFloor ∧
        ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ActualCapPositiveParkingCompilerWithFixed P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ∀ far : ℕ, E.capPad ≤ far → ∃ roomFloor : ℕ,
          ActualCapEmitterFarCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
            scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) far roomFloor := by sorry
