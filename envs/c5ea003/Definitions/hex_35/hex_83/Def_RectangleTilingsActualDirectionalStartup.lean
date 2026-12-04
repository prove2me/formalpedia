-- Prove2me | Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
-- name    : RectangleTilingsActualDirectionalStartup
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:23:56.023218+00:00
-- url     : https://prove2.me/theorems/3583193a-355e-5c32-a1a7-60fe1c75ee7c
-- title:
--   RectangleTilingsActualDirectionalStartup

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_eb.hex_cc.Def_RectangleTilingsCapWideEarlyCutoff
import Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
import Definitions.hex_cb.hex_3e.Def_RectangleTilingsScheduledCapWrapReadback
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_4c.hex_10.Def_RectangleTilingsActualRawCapLookahead
import Definitions.hex_2a.hex_2a.Def_RectangleTilingsActualOutsideMachineData
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_12.hex_1f.Def_RectangleTilingsRosteredPositiveCapCore
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_fc.hex_e9.Def_RectangleTilingsActualMachineStartupContracts
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner

/-! Choose the common early physical minimum before the outside inventory.
The actual machine, cap and ordinary event compilers retain their exact
count-first contracts after the protected scheduler chooses its widths. -/

set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray LiteralCohortTags
open scoped Classical

def CountedOutsideOrdinaryCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (phase : OrdinarySourcePhase M) (width reserve scale minimum : ℕ) (guard : ℤ) : Prop :=
  ∀ K : ℕ, ∃ (E : OrdinaryScalarInputs M) (bound : ℕ),
    E.physicalMinimum = minimum ∧ E.period = phase.period ∧ E.scale = scale ∧ E.reserve = reserve ∧ E.maxPorts = K ∧
    E.minimum = phase.minimum ∧ E.aperture = phase.aperture ∧ E.sourceRadius = phase.sourceRadius ∧
    E.collarCutoff = phase.collarCutoff ∧ E.need = phase.need ∧ E.guard = guard ∧
    ∀ stationaryBound : ℕ, ∃ qFat qClear : ℕ, 0 < qFat ∧ 0 < qClear ∧
    ∀ requestedArrayGap stationaryMinimum stationaryGuard : ℕ,
    ∃ L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard,
      ShoulderedScheduledEventAtScalars P movie M width E.minimum phase.lower phase.upper E.aperture E.guard
        E.sourceRadius E.collarCutoff E.need E.period E.reserve E.scale E.nativeK E.nativeFat E.periodicFat E.receiverK
        E.receiverAperture E.pad E.fineT E.maxPorts stationaryBound E.arrayBound E.regularFat E.regularClear
        L.packetGap L.receiverDepth L.chartFat E.nativeGap E.nativeDepth bound

def CountedOutsideCapCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (E : ActualCapStartupScalars M) (scale : ℕ) : Prop :=
  ∀ capCount : ℕ, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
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
          scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) far roomFloor

def ActualBottomBootstrapAt (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (bottom minimum : ℕ) : Prop :=
  ∀ countBound B0 reserveWidth : ℕ,
    ∃ G L : ℕ, minimum ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {top length gap maxWidth oldExpansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion a K}
      (W : ScheduledMovieRealization S) (scale : ℕ),
    W.expansion = reserveWidth → I.card ≤ countBound →
    (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth)
        (projectedLatticeBox A movie).finsetCells)
      (A.lower movie) (bottom + S.initialOutsideWidth)

structure ActualDirectionalEarlyPrerequisites where
  registryMinimum : ℕ
  bankMinimum : ℕ
  bridgeMinimum : ℕ
  scaleMinimum : ℕ

structure ActualDirectionalMovieStartup (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) where
  machine : ActualMachineEarlyScalars
  cap : ActualCapStartupScalars M
  palette_twoAxis : TwoAxisCondition P
  palette_period : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)
  primitive_cap_outlet : PrimitiveCapOutletEmitter P M cap.aperture
  phase : OrdinarySourcePhase M
  ordinaryWidth : ℕ
  ordinaryReserve : ℕ
  ordinaryMinimum : ℕ
  registryMinimum : ℕ
  registry_physical : registryMinimum ≤ ordinaryMinimum
  bankMinimum : ℕ
  bridgeMinimum : ℕ
  sourceGuard : ℕ
  ordinaryFine : ℕ
  ordinaryPad : ℕ
  ordinaryOpening : ℕ
  scale : ℕ
  cutoff : ℕ
  capMinimum : ℕ
  workingScale : ℕ
  spineMinimum : ℕ
  kAxis : Fin 3 → ℕ
  oldFat : Fin 3 → ℕ
  oldClear : Fin 3 → ℕ
  runSideBound : ℕ
  runPairGap : ℕ
  runGroupBound : ℕ
  bottomMinimum : ℕ
  floor : MovieEarlyFloors
  early : MovieEarlySizes M floor
  bottom_pos : 0 < floor.bottom
  bottom_period : (M : ℕ) ∣ floor.bottom
  bottom_minimum : bottomMinimum ≤ early.minimum
  min_machine : machine.minimumPhysical ≤ early.minimum
  min_exterior : machine.exteriorMinimum ≤ early.minimum
  min_spine : spineMinimum ≤ early.minimum
  min_cap : cap.minimumPhysical ≤ early.minimum
  min_ordinary : ordinaryMinimum ≤ early.minimum
  scale_pos : 0 < scale
  scale_period : Nat.ModEq (M : ℕ) scale 1
  scale_machine : machine.minimumPhysical ≤ scale
  scale_spine : spineMinimum ≤ scale
  scale_cap : cap.minimumPhysical ≤ scale
  cutoff_pos : 0 < cutoff
  cutoff_period : cutoff ≤ (M : ℕ)
  exterior_period : machine.exteriorMinimum ≤ (M : ℕ)
  bank_period : bankMinimum ≤ (M : ℕ)
  bank_terminal : bankMinimum ≤ machine.terminalWidth
  bank_pad : bankMinimum ≤ machine.phasePad
  bank_source_guard : bankMinimum ≤ sourceGuard
  bridge_terminal : bridgeMinimum ≤ machine.terminalWidth
  exterior_terminal : machine.exteriorMinimum ≤ machine.terminalWidth
  exterior_pad : machine.exteriorMinimum ≤ machine.phasePad
  raw_face : machine.aperture + (M : ℕ) ≤ machine.rawBound
  raw_terminal : machine.terminalWidth + (M : ℕ) ≤ machine.rawBound
  raw_cap : cap.aperture + (M : ℕ) ≤ machine.rawBound
  raw_ordinary : ordinaryWidth + (M : ℕ) ≤ machine.rawBound
  raw_run : runSideBound ≤ machine.rawBound
  cap_raw_ordinary : ordinaryWidth + (M : ℕ) ≤ cap.rawBound
  cap_aperture_pos : 0 < cap.aperture
  wide_cap_cutoff_top :
    capWideEarlyCutoff palette_twoAxis M palette_period cap_aperture_pos primitive_cap_outlet ≤ floor.top
  wide_cap_cutoff_scale :
    capWideEarlyCutoff palette_twoAxis M palette_period cap_aperture_pos primitive_cap_outlet ≤ scale
  wide_cap_cutoff_physical :
    capWideEarlyCutoff palette_twoAxis M palette_period cap_aperture_pos primitive_cap_outlet ≤ early.minimum
  wide_cap_scale : 2 * max cap.capGuard cap.aperture + 2 * cap.aperture + 2 * (M : ℕ) ≤ scale
  wide_cap_physical : 2 * max cap.capGuard cap.aperture + 2 * cap.aperture + 2 * (M : ℕ) ≤ early.minimum
  wide_cap_pad_scale : cap.capPad ≤ scale
  wide_cap_pad_physical : cap.capPad ≤ early.minimum
  cap_raw_aperture : cap.aperture + (M : ℕ) ≤ cap.rawBound
  raw_agree : machine.rawBound = cap.rawBound
  cap_raw_machine : cap.rawBound ≤ machine.rawBound
  cap_rod_pos : 0 < cap.rodMinimum
  cap_rod_aperture : cap.rodMinimum ≤ cap.aperture
  cap_rod_period : cap.rodMinimum ≤ (M : ℕ)
  machine_rod_pos : 0 < machine.rodMinimum
  machine_rod_period : machine.rodMinimum ≤ (M : ℕ)
  machine_rod_cap : machine.rodMinimum ≤ cap.aperture
  cutoff_capPad : cutoff ≤ cap.capPad
  cap_slot_period_floor : (M : ℕ) ≤ cap.slotNeed
  cap_raw_run : runSideBound ≤ cap.rawBound
  cap_short : max cap.minimumPort cap.transverse ≤ cap.aperture
  cap_guard : max cap.clearance cap.separation ≤ cap.capGuard
  bridge_cap_guard : bridgeMinimum ≤ cap.capGuard
  machine_bank_cap_guard : max bankMinimum machine.clearance ≤ cap.capGuard
  machine_clear_cap_pad : machine.clearance ≤ cap.capPad
  cap_clear_normal : max cutoff (cap.phasePad + (M : ℕ)) ≤ cap.clearance
  cap_recoding_pad : max cap.aperture (max cap.clearance (cap.phasePad + (M : ℕ))) ≤ cap.capPad
  cap_slot_pos : 0 < cap.slot
  cap_slot_period : (M : ℕ) ∣ cap.slot
  cap_needs : cap.slotNeed ≤ cap.slot
  terminal_cutoff : cutoff ≤ machine.terminalWidth
  terminal_spine : spineMinimum ≤ machine.terminalWidth
  terminal_aperture : machine.terminalWidth ≤ machine.aperture
  terminal_cap : cap.minWidth = machine.terminalWidth
  terminal_cap_aperture : machine.terminalWidth ≤ cap.aperture
  terminal_ordinary : machine.terminalWidth ≤ ordinaryWidth
  ordinary_period_width : (M : ℕ) ≤ ordinaryWidth
  terminal_run : machine.terminalWidth ≤ early.runSide
  cap_pad : machine.phasePad ≤ cap.phasePad
  ordinary_wall : max cutoff (machine.phasePad + (M : ℕ)) ≤ ordinaryReserve
  run_wall : max cutoff (machine.phasePad + (M : ℕ)) ≤ early.runSide
  run_pad : runSideBound ≤ early.padding
  raw_event_pad : machine.rawBound ≤ early.padding
  ordinary_time : phase.ordinaryTime ≤ early.padding
  ordinary_lower : max phase.lower phase.minimum ≤ early.padding
  ordinary_upper : phase.upper ≤ early.padding
  cap_top : cap.topFloor ≤ floor.top
  cap_outlet_time : 2 * cap.aperture + (M : ℕ) ≤ floor.top
  cap_top_pos : 0 < cap.topFloor
  top_successor_le : floor.top + (M : ℕ) + 1 ≤ early.minimum
  lookCutoff : ℕ
  look_top : lookCutoff ≤ floor.top
  machine_slot : machine.slot ≤ early.slot
  cap_slot : cap.slot ≤ early.slot
  source_guard : max machine.originalGuard cap.capGuard ≤ sourceGuard
  machine_clearance : machine.clearance ≤ sourceGuard
  cap_clearance : cap.clearance ≤ sourceGuard
  physical_guard : sourceGuard ≤ early.minimum
  reserve_guard : sourceGuard ≤ ordinaryReserve
  cap_transverse : cap.transverse ≤ machine.terminalWidth
  cap_terminal_port : cap.minimumPort ≤ machine.terminalWidth
  cap_ordinary_wall : max cutoff (cap.phasePad + (M : ℕ)) ≤ ordinaryReserve
  cap_run_wall : max cutoff (cap.phasePad + (M : ℕ)) ≤ early.runSide
  run_guard : sourceGuard ≤ runPairGap
  aperture_transverse : machine.transverse ≤ machine.aperture
  aperture_rods : max machine.rodMinimum machine.minimumPort ≤ machine.aperture
  machine_guard : machine.separation ≤ machine.originalGuard
  stage_pos : 0 < machine.stageHeight
  stage_period : (M : ℕ) ∣ machine.stageHeight
  machine_needs : ∀ j, machine.collarNeeds j ≤ machine.slotNeed
  machine_owned : ∀ N, ∃ trackCount exportBound : ℕ, ∀ trackSpace, ∃ arrayGap roomFloor : ℕ,
    OwnedMachineCompilerAt P M movie machine.aperture machine.stageHeight scale N trackCount exportBound
      trackSpace arrayGap roomFloor (machine.originalGuard : ℤ)
  machine_faces : ∀ exportBound obstacleCount sourceBound obstacleBound gap margin,
    ∃ roomWidth : ℕ, 0 < roomWidth ∧
    MachineCollectorFaceCompilerAt P M movie machine.terminalWidth machine.slotNeed machine.transverse
      machine.slot machine.aperture exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth
  machine_collars : ∀ physicalBound nativeCount sourceCount trackCount,
    ∃ L : ActualMachineCollarScalars, 0 < L.guard ∧ 0 < L.width ∧ 0 < L.height ∧
      L.sourceGap = max (L.guard + (machine.rodMinimum + 2 * (machine.fine : ℕ) : ℕ)) (machine.separation : ℤ) ∧
      RegisteredMachineCollarCompilerAt P M movie machine.minimumPort machine.minimumPhysical machine.rodMinimum
        machine.rawBound machine.terminalWidth machine.phasePad machine.clearance machine.separation machine.collarNeeds
        machine.fine scale physicalBound nativeCount sourceCount trackCount L.roomGap L.roomFloor L.guard L.width L.height L.sourceGap
  machine_exterior : ∀ laneCount oldCount oldBound,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    BankedMachineExteriorCompilerAt P M movie machine.exteriorMinimum laneCount oldCount oldBound fat clearance
  machine_center : ∀ physicalBound rawBound physicalCount sourceCount,
    ∃ B : ParkedCollectorCenterBudget P M movie cutoff machine.terminalWidth capMinimum workingScale machine.rawBound
      machine.phasePad physicalBound rawBound physicalCount sourceCount kAxis oldFat oldClear,
      B.spineMinimum ≤ spineMinimum
  cap_counted : CountedOutsideCapCompiler P M movie cap scale
  cap_timed : ActualCapTimedBankCompiler P M movie cap.minWidth cap.slot cap.transverse
  cap_native : ActualCapNativeColumnCompiler P M movie cap.capPad cap.radius cap.nativeTop
  cap_lookahead : ActualCapLookaheadCompiler P M cap.lookaheadTop
  cap_raw_lookahead : ActualCapRawLookaheadCompiler P M movie lookCutoff
  cap_attached : ActualCapAttachedChartCompiler P M cap.attachedTop
  cap_standalone : ActualCapStandaloneChartCompiler P M cap.standaloneTop
  ordinary_counted : CountedOutsideOrdinaryCompiler P M movie phase ordinaryWidth ordinaryReserve scale ordinaryMinimum sourceGuard
  bottom_bootstrap : ActualBottomBootstrapAt P M movie floor.bottom bottomMinimum
  compile : ∀ K B0 guard buffer : ℕ, 0 < buffer → ∃ baseMinimum : ℕ,
    (∃ B : RealizedMovieSizing early, baseMinimum ≤ B.basePadding ∧
      B.FillsScheduledMovie P movie K B0 runSideBound runPairGap runGroupBound guard buffer) →
    ∃ G L : ℕ, early.minimum ≤ G ∧ 0 < L ∧ DirectionalFillerAt P M movie early.minimum K B0 G L










end ContinuousRectangleTilings


