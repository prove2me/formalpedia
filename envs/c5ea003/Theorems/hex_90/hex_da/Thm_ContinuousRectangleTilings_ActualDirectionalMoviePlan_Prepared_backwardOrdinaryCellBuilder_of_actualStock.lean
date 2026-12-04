-- Prove2me | Theorems.hex_90.hex_da.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_backwardOrdinaryCellBuilder_of_actualStock
-- name    : ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.backwardOrdinaryCellBuilder_of_actualStock
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:58:56.918628+00:00
-- url     : https://prove2.me/theorems/90da9cfe-83fa-577f-b79c-009729d47d9d
-- title:
--   Backward ordinary cells with the actual stored stock
-- statement:
--   For a prepared right-hand cap program, the two-axis condition, a common side-length period, the prescribed registry and bank thresholds, and a positive straight-bridge filler give a backward ordinary-cell builder. Its cells carry the current arrays and the actual stored bank stock into the next event of the reflected chronology.
-- source:
--   Lean project Theorems/RectangleTilingsBackwardOrdinaryEventExecution.lean, lines 29–366. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_85.hex_a1.Def_RectangleTilingsActualInwardOrdinaryCellShape
import Definitions.hex_43.hex_de.Def_RectangleTilingsPreparedRightCapProgram
import Definitions.hex_a6.hex_a9.Def_RectangleTilingsPreparedRightHeldAtlas
import Definitions.hex_12.hex_b8.Def_RectangleTilingsActualOutsideRightRetiming
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_7b.hex_4d.Def_RectangleTilingsActualDirectionalHeldSolvers
import Definitions.hex_ac.hex_45.Def_RectangleTilingsForwardOrdinaryEventExecution
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_17.hex_c0.Def_RectangleTilingsPreparedOrdinaryBirth
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_f5.hex_e4.Def_RectangleTilingsForwardPrefixAtlases
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_a3.hex_3c.Def_RectangleTilingsCollectedOrdinaryBirthDriver
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_69.hex_28.Def_RectangleTilingsActualPriorOrdinaryAtlas
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Execute a backward ordinary cell against the cap prefix and the exact
already occupied ordinary slots. -/
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 24500
noncomputable section

section
namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ActualDirectionalMoviePlan
open ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags ScheduledMovieRealization OutsideCellBatch
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {solver : ActualDirectionalHeldSolvers P M movie U.scale} {L : ActualDirectionalMoviePlan U solver.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {clearance size : ℕ}
  {V : L.Prepared W 0 clearance size} {pack : InwardRunPackets (W := W) (L := L)}
  {F : S.BackwardEventChronology} {n : ℕ} {hn : n ≤ F.timeline.count} {α : Type} [Fintype α]
  (Z : V.RightCapProgram pack F n hn α)

theorem ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.backwardOrdinaryCellBuilder_of_actualStock (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRegistry : U.registryMinimum = (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose)
    (hBankEq : U.bankMinimum = (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose)
    (bridge : ∀ X : StraightMovieBridge M movie, (∀ j, j ≠ X.outgoing.normal →
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells) :
    BackwardOrdinaryCellBuilder Z := by sorry
