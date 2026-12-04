-- Prove2me | Theorems.hex_e0.hex_94.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_CapEmission_exists_actual_attached_birth
-- name    : ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission.exists_actual_attached_birth
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:32:45.68346+00:00
-- url     : https://prove2.me/theorems/e094ce72-1bd5-51a0-b38f-101a9b598960
-- title:
--   Ordinary event construction alongside upper-cap outlets
-- statement:
--   For a prepared upper cap whose recoding window ends where the specified scheduled event band begins, assume the raw cap rods meet the indicated cutoff, wall, bank and pairwise clearance bounds. Then there is a positive ordinary event construction on that band. Its new outlets avoid the fine bank boxes, the raw cap outlets, the held cap-array footprints and the assigned physical run bases by the prescribed stationary gap.
-- source:
--   Lean project Theorems/RectangleTilingsActualAttachedOrdinaryBirth.lean, lines 29–162. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, geometric directional filling (lines 194–204).

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_7b.hex_4d.Def_RectangleTilingsActualDirectionalHeldSolvers
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_78.hex_4d.Def_RectangleTilingsActualCapCrossingGuards
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_b4.hex_de.Def_RectangleTilingsAttachedRawCapBankAtlas
import Definitions.hex_17.hex_c0.Def_RectangleTilingsPreparedOrdinaryBirth
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_31.hex_d2.Def_RectangleTilingsRawCapOrdinaryAtlas
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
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
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_f5.hex_e4.Def_RectangleTilingsForwardPrefixAtlases
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_a3.hex_3c.Def_RectangleTilingsCollectedOrdinaryBirthDriver
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_69.hex_28.Def_RectangleTilingsActualPriorOrdinaryAtlas
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Compile the attached ordinary band with the literal cap arrays and
the original cap outlet footprints present throughout its birth. -/
set_option autoImplicit false
set_option maxHeartbeats 17500000
set_option maxRecDepth 17500
noncomputable section

section
namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission
end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ActualDirectionalMoviePlan
open ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
open ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission

open ProjectedArray LiteralCohortTags ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {solver : ActualDirectionalHeldSolvers P M movie U.scale} {L : ActualDirectionalMoviePlan U solver.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {clearance size : ℕ}
  {V : L.Prepared W 0 clearance size} {T : UpperCapRecodingWindow S} {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event))

theorem ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission.exists_actual_attached_birth (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hRegistry : (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose = U.registryMinimum)
    (hBank : (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose = U.bankMinimum)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hFace : T.window.upper = (S.band c).lower)
    (helper : E.Key → Fin 3)
    (hCutoff : (exists_rawCapOrdinaryAtlas_four hP movie).choose ≤ (M : ℕ))
    (hRod : ∀ p, StationaryUnaryRod (projectedLatticeBox A movie) (E.source p)
      (exists_rawCapOrdinaryAtlas_four hP movie).choose U.machine.rawBound (exists_rawCapOrdinaryAtlas_four hP movie).choose)
    (hHelp : ∀ p, 4 * (L.ordinary.mesh : ℤ) ≤ (E.source p).footprint.lower (helper p) - (projectedLatticeBox A movie).lower (helper p) ∧
      4 * (L.ordinary.mesh : ℤ) ≤ (projectedLatticeBox A movie).upper (helper p) - (E.source p).footprint.upper (helper p))
    (hPair : Pairwise fun p q => (E.source p).footprint.SeparatedBy (E.source q).footprint (1 + 8 * (L.ordinary.mesh : ℤ)))
    (hMacro : ∀ p j, (E.source p).footprint.SeparatedBy (V.macroBank.box ((), j)) (1 + 4 * (L.ordinary.mesh : ℤ)))
    (hHeldSpace : 1 + 4 * L.ordinary.mesh + (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) ≤ L.cap.space) :
    let base := projectedLatticeBox A movie
    let birthBand := S.band c
    let regular := regularPhysicalMovieBandInventory I B movie kind birthBand
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := birthBand.lower + birthBand.upper - ((B p).lower movie + (len p : ℤ))
    let run := ↥(W.eventAssignedRuns c)
    let slots := ForwardBankSlot (L := L)
    let stored := ↥E.initialArray.carriers
    let actual := fun p : stored => (arrayFootprint movie (E.initialArray.atom p.val) U.scale).finsetCells
    let capLanes := (Finset.univ : Finset E.Key).biUnion (fun p => (E.source p).footprint.finsetCells)
    ∃ boxes : (run ⊕ (stored ⊕ (E.Key ⊕ slots))) → HalfOpenLatticeBox 3,
    ∃ birth : ActualOrdinaryBirth P M movie base birthBand true V.grid.room event L.ordinary.mesh U.scale
      L.ordinary.arrayGap U.ordinaryWidth (4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2)
      L.D.ordinary.arrayBound (2 * L.D.ordinary.maxPorts) L.D.ordinary.reserve L.stationGuard L.D.ordinary.guard
      W.wrappedPhysical (E.initialArray.footprintSupport ∪ capLanes) boxes
      (parkedBandPorts regular birthBand.lower birthBand.width level len) (fun p => projectedLatticeBox (B p) movie),
    (∀ p (q : slots), (birth.sources.footprint p).SeparatedBy (V.bank.box q.val) (L.stationGuard : ℤ)) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (E.source q).footprint (L.stationGuard : ℤ)) ∧
    (∀ p (q : stored), (birth.sources.footprint p).SeparatedBy (arrayFootprint movie (E.initialArray.atom q.val) U.scale) (L.stationGuard : ℤ)) ∧
    (∀ p (q : run), (birth.sources.footprint p).SeparatedBy (W.eventRunBase q.val) (L.stationGuard : ℤ)) := by sorry
