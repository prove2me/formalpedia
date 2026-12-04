-- Prove2me | Theorems.hex_97.hex_cc.Thm_ContinuousRectangleTilings_ActualMovieMachinePlan_finish_from_actualOutside
-- name    : ContinuousRectangleTilings.ActualMovieMachinePlan.finish_from_actualOutside
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:25:01.796153+00:00
-- url     : https://prove2.me/theorems/97cc5a58-0f72-5f24-80f1-77ef7563fbc0
-- title:
--   Joining the outside stages to the central tiling
-- statement:
--   In a realized four-dimensional schedule with a compatible central plan, shared room grid and bank, assume the actual left and right outside data, actual protected-run readback, and the stated size, periodicity, clearance and clock bounds. If the ambient lattice box with the original physical holes removed has zero charge, that exact punctured box has a finite tiling by the input palette.
-- source:
--   Lean project Theorems/RectangleTilingsActualMovieMachineCompletion.lean, lines 17–257. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, the directional filling theorem in the sufficiency argument (lines 194–204).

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_2a.hex_2a.Def_RectangleTilingsActualOutsideMachineData
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Run the counted machine, its two collars, and the centre collector on
the two completed causal outside worlds and the actual run clips. -/

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 18000
noncomputable section

section
namespace ContinuousRectangleTilings.ActualMovieMachinePlan
end ContinuousRectangleTilings.ActualMovieMachinePlan
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ActualMovieMachinePlan

open ProjectedArray StraightMovieBridge
open ScheduledMovieRealization (bankObstacleKeys)
open scoped Classical BigOperators

theorem ContinuousRectangleTilings.ActualMovieMachinePlan.finish_from_actualOutside
    {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
    {floor : MovieEarlyFloors} {early : MovieEarlySizes M floor}
    {E : ActualMachineEarlyScalars} {F : ActualOutsideMovieScalars} {rooms : ActualOutsideRoomFloors}
    {K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (plan : ActualMovieMachinePlan P M mesh movie early E F rooms
      K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap kb oldFat oldClear)
    {ι α β τ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top scheduleGap countBound maxWidth expansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top
      (E.stageHeight + plan.clock.middle + E.stageHeight) scheduleGap countBound maxWidth expansion oldA oldK}
    (W : ScheduledMovieRealization S)
    (G : SharedMovieEndpointGrid M (ActualOutsideMovieScalars.eventSlots K) (projectedLatticeBox A movie)
      I (fun p => projectedLatticeBox (W.physicalBox p) movie) plan.side plan.width plan.depth
      (rooms.roomMarginNeed plan.arrayGap) plan.spatial.outerMargin plan.spatial.reserveGap)
    {phase : Site 3} {keys : Finset τ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle G.machine)
      plan.spatial.bankSide plan.spatial.bankGap plan.spatial.bankMargin)
    (T : MachineRecodingTiming M S.time.lo E.stageHeight plan.clock.middle plan.clock.collar plan.clock.center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (JL : Finset α) (JR : Finset β)
    (outs : ActualOutsideMachineData W G bank T C scale plan.arrayGap (F.arrayCount K) (F.bankCount early K)
      cutoff E.terminalWidth E.phasePad E.rawBound plan.budget.numerics.sourceGuard
      E.rodMinimum E.clearance E.exteriorMinimum JL JR)
    (runs : ActualRunClipReadback W)
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ E.stageHeight) (hHPos : 0 < E.stageHeight)
    (hCard : I.card ≤ K) (hExpansion : W.expansion ≤ plan.schedule.expansion B0)
    (hAmbient : ∀ j, (plan.ambient : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    {g0 Gclose : ℕ}
    (hClearance : plan.schedule.clearanceFloor ≤ Gclose)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 Gclose (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hPhysical : max E.minimumPhysical (max E.exteriorMinimum plan.budget.spineMinimum) ≤ g0)
    (hTrack : max E.minimumPhysical plan.budget.spineMinimum ≤ scale)
    (hFloor : max cutoff E.terminalWidth ≤ E.aperture)
    (hRaw : E.aperture + (M : ℕ) ≤ E.rawBound)
    (hTerminal : E.terminalWidth + (M : ℕ) ≤ E.rawBound)
    (hSource : max E.rodMinimum E.minimumPort ≤ E.aperture)
    (hPortGuard : E.separation ≤ E.originalGuard)
    (hTransverse : E.transverse ≤ E.aperture)
    (hNeeds : ∀ j, E.collarNeeds j ≤ E.slotNeed)
    (hExteriorShort : E.exteriorMinimum ≤ max cutoff E.terminalWidth)
    (hExteriorWall : E.exteriorMinimum ≤ max cutoff (E.phasePad + (M : ℕ)))
    (hExteriorGuard : E.exteriorMinimum ≤ plan.budget.numerics.sourceGuard)
    (hCount : C.count = 3 * (M : ℕ))
    (hClock : ∀ k < C.count,
      max plan.budget.numerics.movieMinimum (E.terminalWidth + (M : ℕ)) ≤ (C.cell k).width) :
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by sorry
