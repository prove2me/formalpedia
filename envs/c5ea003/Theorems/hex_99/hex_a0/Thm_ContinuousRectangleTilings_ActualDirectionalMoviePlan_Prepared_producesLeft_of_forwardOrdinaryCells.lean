-- Prove2me | Theorems.hex_99.hex_a0.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_producesLeft_of_forwardOrdinaryCells
-- name    : ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.producesLeft_of_forwardOrdinaryCells
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:31:33.318417+00:00
-- url     : https://prove2.me/theorems/99a091a7-f271-5e0c-99e6-912927a6feef
-- title:
--   The left outside stage from forward ordinary cells
-- statement:
--   Starting with empty held arrays, a prepared forward ordinary-cell builder gives the actual left outside data of the scheduled movie. The completed half retains its exact bank addresses, original channel ownership and final array placement.
-- source:
--   Lean project Theorems/RectangleTilingsPreparedForwardOrdinary.lean, lines 88–154. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_e1.hex_0a.Def_RectangleTilingsPreparedForwardOrdinary
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_3f.hex_59.Def_RectangleTilingsPreparedActualOutsideHalves
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_b0.hex_f6.Def_RectangleTilingsActualLeftOutsideData
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Execute the forward tagged schedule and feed its exact bank and array
history to the left collector. -/
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 16500
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray ScheduledMovieRealization OutsideCellBatch StraightMovieBridge
open scoped Classical

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.FixedBankCertificate



end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.FixedBankCertificate

section
namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ActualDirectionalMoviePlan
open ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L))

theorem ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.producesLeft_of_forwardOrdinaryCells (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (stock : PeriodicMovieClip M movie → Prop)
    (hStock : ∀ p, stock p → OutsidePortGeometry (projectedLatticeBox A movie) p U.cutoff U.machine.terminalWidth
      U.machine.phasePad U.machine.rawBound L.machine.budget.numerics.sourceGuard
      U.machine.rodMinimum U.machine.clearance U.machine.exteriorMinimum)
    (hMargin : U.machine.clearance ≤ L.machine.spatial.bankMargin)
    (retime : LeftOutsideRetiming P M movie V.center S.time.lo (max U.cutoff U.machine.terminalWidth))
    (build : V.ForwardOrdinaryCellBuilder pack stock) : Prepared.producesLeft L V pack := by sorry
