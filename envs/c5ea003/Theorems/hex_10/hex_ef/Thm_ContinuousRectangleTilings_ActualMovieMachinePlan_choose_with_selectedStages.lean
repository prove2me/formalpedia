-- Prove2me | Theorems.hex_10.hex_ef.Thm_ContinuousRectangleTilings_ActualMovieMachinePlan_choose_with_selectedStages
-- name    : ContinuousRectangleTilings.ActualMovieMachinePlan.choose_with_selectedStages
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:23:32.167036+00:00
-- url     : https://prove2.me/theorems/10ef561c-ae73-5dc9-9d2a-b4bcf57ce8bc
-- title:
--   Machine plan retaining selected array and collector stages
-- statement:
--   Assemble an actual movie machine plan from the given stage and collar solvers and the selected middle collector budget. The returned plan keeps the chosen track count, export bound, array gap, collector source guard and spine minimum.
-- source:
--   Lean project Theorems/RectangleTilingsActualMovieMachinePlan.lean, lines 115–222. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_fc.hex_e9.Def_RectangleTilingsActualMachineStartupContracts
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Collect the actual post-count machine choices in scheduler order.
The ambient box and literal outside sources are supplied only after all
compile, parking and clock thresholds have been fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ContinuousRectangleTilings.ActualMovieMachinePlan.choose_with_selectedStages
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} (mesh : ℕ+)
    {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (E : ActualMachineEarlyScalars) (F : ActualOutsideMovieScalars) (rooms : ActualOutsideRoomFloors)
    (K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap : ℕ) (kb oldFat oldClear : Fin 3 → ℕ)
    (hH : 0 < E.stageHeight) (hHPeriod : (M : ℕ) ∣ E.stageHeight)
    (trackCount exportBound : ℕ)
    (hFaces : ∀ exportBound obstacleCount sourceBound obstacleBound gap margin, ∃ roomWidth : ℕ, 0 < roomWidth ∧
      MachineCollectorFaceCompilerAt P M movie E.terminalWidth E.slotNeed E.transverse E.slot E.aperture
        exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth)
    (hExterior : ∀ laneCount oldCount oldBound, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      BankedMachineExteriorCompilerAt P M movie E.exteriorMinimum laneCount oldCount oldBound fat clearance)
    (centerBudget : ParkedCollectorCenterBudget P M movie cutoff E.terminalWidth capMinimum a E.rawBound E.phasePad
      (max B0 (scale * (M : ℕ))) E.rawBound (K + trackCount) (F.collectorSourceCount early K exportBound) kb oldFat oldClear)
    (collars : ActualMachineCollarScalars) (hCG : 0 < collars.guard)
    (hCW : 0 < collars.width) (hCH : 0 < collars.height)
    (hCS : collars.sourceGap = max (collars.guard + (E.rodMinimum + 2 * (E.fine : ℕ) : ℕ)) (E.separation : ℤ))
    (solveCollars : RegisteredMachineCollarCompilerAt P M movie E.minimumPort E.minimumPhysical E.rodMinimum
      E.rawBound E.terminalWidth E.phasePad E.clearance E.separation E.collarNeeds E.fine
      scale (max B0 (scale * (M : ℕ))) (K + trackCount) (F.collectorSourceCount early K exportBound)
      trackCount collars.roomGap collars.roomFloor collars.guard collars.width collars.height collars.sourceGap)
    (trackSpace arrayGap arrayRoom : ℕ)
    (hRequested : requestedSpace ≤ trackSpace) (hCenterSpace : centerBudget.numerics.sourceGuard ≤ trackSpace)
    (hCollarGap : collars.sourceGap ≤ (trackSpace : ℤ)) (hZeroGap : collars.roomGap ≤ trackSpace)
    (buildMachine : OwnedMachineCompilerAt P M movie E.aperture E.stageHeight scale
      (F.arrayCount K) trackCount exportBound trackSpace arrayGap arrayRoom (E.originalGuard : ℤ)) :
    ∃ plan : ActualMovieMachinePlan P M mesh movie early E F rooms
      K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap kb oldFat oldClear,
      plan.trackCount = trackCount ∧ plan.exportBound = exportBound ∧ plan.arrayGap = arrayGap ∧
      HEq plan.budget centerBudget ∧
      plan.budget.numerics.sourceGuard = centerBudget.numerics.sourceGuard ∧
      plan.budget.spineMinimum = centerBudget.spineMinimum := by sorry
