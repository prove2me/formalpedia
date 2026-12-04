-- Prove2me | Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
-- name    : RectangleTilingsActualDirectionalLatePlan
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:25:12.860168+00:00
-- url     : https://prove2.me/theorems/1182a340-c640-5b71-9140-3b48fca817a0
-- title:
--   RectangleTilingsActualDirectionalLatePlan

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
import Definitions.hex_0e.hex_28.Def_RectangleTilingsWideCapBudget
import Definitions.hex_db.hex_4f.Def_RectangleTilingsSelectedCapArrayStock
import Definitions.hex_b4.hex_c9.Def_RectangleTilingsActualCapEmitterCountWeakening
import Definitions.hex_a3.hex_3c.Def_RectangleTilingsCollectedOrdinaryBirthDriver
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_eb.hex_cc.Def_RectangleTilingsCapWideEarlyCutoff
import Definitions.hex_4c.hex_10.Def_RectangleTilingsActualRawCapLookahead
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Fix the exact capacities before selecting the centre budget and the
protected-run buffer. Read the resulting room and bank sizes into the
same schedule that will construct the literal outside worlds. -/

set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray LiteralCohortTags
open scoped Classical

structure ActualDirectionalPlanRequests where
  bankMesh : ℕ+
  work : ℕ → ℕ
  work_mono : Monotone work
  room : ActualOutsideRoomFloors
  basePadding : ℕ
  sourceSpace : ℕ
  topGap : ℕ
  runGuard : ℕ
  runBuffer : ℕ
  ordinaryHeldGap : ℕ → ℕ
  ordinaryHeldDepth : ℕ → ℕ
  capAtlasGap : ℕ
  capAtlasDepth : ℕ
  extraStationary : ℕ
  extraCapNative : ℕ
  stationaryWidth : ℕ
  stationaryMinimum : ℕ
  stationaryGuard : ℕ
  far : ℕ

structure ActualDirectionalCountedSources (M : ℕ+) where
  ordinary : OrdinaryScalarInputs M
  ordinaryBound : ℕ
  capCoarse : ℕ
  capArrays : ℕ
  capPorts : ℕ

def ActualDirectionalCountedSources.sizing
    {M : ℕ+} (D : ActualDirectionalCountedSources M) (R : ActualDirectionalPlanRequests) (K : ℕ) :
    ActualOutsideMovieScalars where
  ordinaryPorts := 4 * K * max (2 * D.ordinaryBound) 2
  lowerPorts := 0
  upperPorts := D.capPorts
  ordinaryArrays := 2 * K * D.ordinary.arrayBound
  lowerArrays := 0
  upperArrays := D.capArrays
  collectorGap := 0
  basePadding := R.basePadding
  clearanceFloor := 0
  sizeFloor := 0
  work := R.work
  work_mono := R.work_mono

def ActualCapNativeAt {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (U : ActualDirectionalMovieStartup P M movie)
    (B0 reserveWidth coarse space width clearance ambient : ℕ) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
    {kind : ι → DirectionalHoleKind movie} {top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S),
    U.cap.nativeTop ≤ top → top < U.early.minimum → W.expansion = reserveWidth →
    (∀ j, (ambient : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M U.early.minimum B0 clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    Nonempty (ScheduledMovieRealization.UpperCapCollars W U.cap.capPad coarse width U.cap.radius (space : ℤ))

structure ActualDirectionalMoviePlan
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (U : ActualDirectionalMovieStartup P M movie) (R : ActualDirectionalPlanRequests) (K B0 : ℕ) where
  D : ActualDirectionalCountedSources M
  ordinaryPhysical : D.ordinary.physicalMinimum = U.ordinaryMinimum
  ordinaryPeriod : D.ordinary.period = U.phase.period
  ordinaryScale : D.ordinary.scale = U.scale
  ordinaryReserve : D.ordinary.reserve = U.ordinaryReserve
  ordinaryCount : D.ordinary.maxPorts = K
  ordinaryMinimum : D.ordinary.minimum = U.phase.minimum
  ordinaryAperture : D.ordinary.aperture = U.phase.aperture
  ordinaryRadius : D.ordinary.sourceRadius = U.phase.sourceRadius
  ordinaryCutoff : D.ordinary.collarCutoff = U.phase.collarCutoff
  ordinaryNeed : D.ordinary.need = U.phase.need
  ordinaryGuard : D.ordinary.guard = (U.sourceGuard : ℤ)
  capCoarse_pos : 0 < D.capCoarse
  cap_array_budget : capArraySelectionBound M movie U.palette_period (2 * K + 3 + (M : ℕ)) ≤ D.capArrays
  cap_port_budget : capWidePortCount M (2 * K + 3 + (M : ℕ)) D.capArrays ≤ D.capPorts
  runGuard : ℕ
  runBuffer : ℕ
  runBuffer_pos : 0 < runBuffer
  baseMinimum : ℕ
  runExpansion : ℕ
  stationCount : ℕ
  stationWidth : ℕ
  stationMinimum : ℕ
  stationGuard : ℕ
  sourceSpace : ℕ
  additionalGap : ℕ
  machineArrayGap : ℕ
  cap : ActualCapLateScalars M
  capNativeGuard : 0 < cap.nativeGuard
  capSourceGap : 0 < cap.sourceGap
  capPositiveRoom : 0 < cap.positiveRoom
  capArrayGap : machineArrayGap ≤ cap.arrayGap
  capNativeGap : cap.nativeGuard ≤ cap.arrayGap
  capSpace : sourceSpace ≤ cap.space
  capGapSpace : cap.sourceGap ≤ cap.space
  capPadding : cap.space ≤ cap.eventPadding
  capPaddingPeriod : (M : ℕ) ∣ cap.eventPadding
  capWidth : ℕ
  capWidthPeriod : (M : ℕ) ∣ capWidth
  capClearance : ℕ
  capAmbient : ℕ
  lookWidth : ℕ
  lookWidth_period : (M : ℕ) ∣ lookWidth
  lookWidth_space : 2 * (cap.space : ℤ) ≤ (lookWidth : ℤ)
  lookReach : ℕ
  lookReach_eq : lookReach = max (capWidth + 4 * D.capCoarse + runExpansion)
    (max (B0 + 2 * lookWidth + (M : ℕ)) (runExpansion + lookWidth + 4 * D.capCoarse))
  lookClearance : ℕ
  lookAmbient : ℕ
  capNative : ActualCapNativeAt U B0 runExpansion D.capCoarse cap.space capWidth capClearance capAmbient
  far : ℕ
  farCap : U.cap.capPad ≤ far
  wideCap : CapWideLayout
  capFarRoom : ℕ
  capFarEmit : ActualCapEmitterFarCompiler P M movie U.cap.aperture U.cap.capPad (U.cap.capGuard : ℤ)
    U.cap.emitterTop U.cap.radius U.scale (2 * K + 3 + (M : ℕ)) D.capCoarse D.capArrays D.capPorts cap.arrayGap (cap.space : ℤ)
    far capFarRoom
  capPark : ActualCapPositiveParkingCompiler P M movie U.cap.minimumPort U.cap.minimumPhysical U.cap.rodMinimum
    U.cap.rawBound U.cap.minWidth U.cap.phasePad U.cap.clearance U.cap.separation U.cap.slotNeed
    (max runExpansion (U.scale * (M : ℕ))) (K + (D.sizing R K).arrayCount K + R.extraCapNative)
    ((D.sizing R K).bankCount U.early K) cap.nativeGuard cap.sourceGap cap.positiveRoom
  capParkFixed : ActualCapPositiveParkingCompilerWithFixed P M movie U.cap.minimumPort U.cap.minimumPhysical
    U.cap.rodMinimum U.cap.rawBound U.cap.minWidth U.cap.phasePad U.cap.clearance U.cap.separation U.cap.slotNeed
    (max runExpansion (U.scale * (M : ℕ))) (K + (D.sizing R K).arrayCount K + R.extraCapNative)
    ((D.sizing R K).bankCount U.early K) cap.nativeGuard cap.sourceGap cap.positiveRoom
  ordinaryFat : ℕ
  ordinaryClear : ℕ
  ordinaryFat_pos : 0 < ordinaryFat
  ordinaryClear_pos : 0 < ordinaryClear
  ordinaryArrayRequest : ℕ
  ordinary : OrdinaryLateScalars D.ordinary ordinaryFat ordinaryClear ordinaryArrayRequest stationMinimum stationGuard
  wideCap_eq : wideCap = CapWideLayout.choose M U.cap.aperture U.cap.capGuard ordinary.mesh cap.space far
    (2 * K + 3 + (M : ℕ)) D.capArrays D.capPorts (max cap.arrayGap cap.space)
    (max (capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet) lookReach)
  ordinaryCompile : ShoulderedScheduledEventAtScalars P movie M U.ordinaryWidth D.ordinary.minimum U.phase.lower
    U.phase.upper D.ordinary.aperture D.ordinary.guard D.ordinary.sourceRadius D.ordinary.collarCutoff
    D.ordinary.need D.ordinary.period D.ordinary.reserve D.ordinary.scale D.ordinary.nativeK D.ordinary.nativeFat
    D.ordinary.periodicFat D.ordinary.receiverK D.ordinary.receiverAperture D.ordinary.pad D.ordinary.fineT
    D.ordinary.maxPorts stationCount D.ordinary.arrayBound D.ordinary.regularFat D.ordinary.regularClear
    ordinary.packetGap ordinary.receiverDepth ordinary.chartFat D.ordinary.nativeGap D.ordinary.nativeDepth D.ordinaryBound
  rooms : ActualOutsideRoomFloors
  bankMesh : ℕ+
  bank_period_ordinary : ordinary.mesh ∣ (bankMesh : ℕ)
  bank_period_cap : D.capCoarse ∣ (bankMesh : ℕ)
  storedWidth : ℕ
  capHeldGap : ℕ
  cap_held_spacing : 2 * (max capHeldGap ordinary.mesh + ordinary.mesh) + 1 ≤ cap.arrayGap
  machine : ActualMovieMachinePlan P M bankMesh movie U.early U.machine (D.sizing R K) rooms
    K B0 U.scale U.cutoff U.capMinimum U.workingScale baseMinimum sourceSpace additionalGap U.kAxis U.oldFat U.oldClear
  lookahead : ActualCapRawLookaheadAt P M movie U.lookCutoff U.cap cap U.early.minimum B0 runExpansion
    D.capCoarse capWidth (machine.schedule.maxWidth K B0) (machine.schedule.collar K) U.floor.bottom
    (U.floor.top + (M : ℕ)) lookWidth lookClearance lookAmbient
  look_clearance : lookClearance ≤ machine.schedule.clearanceFloor
  look_ambient : lookAmbient ≤ machine.schedule.sizeFloor
  cap_look_reach : 2 * (max (capWidth + 4 * D.capCoarse + runExpansion)
    (max (B0 + 2 * lookWidth + (M : ℕ)) (runExpansion + lookWidth + 4 * D.capCoarse))) + 6 * D.capCoarse + 1 ≤
      machine.spatial.reserveGap
  cap_held_atlas_gap : 1 + 4 * ordinary.mesh + (max capHeldGap ordinary.mesh + ordinary.mesh) ≤ cap.space
  cap_run_atlas_gap : 1 + ordinary.registryGrowth U.registryMinimum runExpansion + 4 * ordinary.mesh ≤ cap.space
  cap_native_gap : ordinary.physicalNativeGap (machine.schedule.maxWidth K B0) stationWidth stationCount +
    4 * ordinary.mesh ≤ cap.space
  bank_local_gap : rooms.laneGap ≤ machine.spatial.bankGap
  park_slack : rooms.laneGap ≤ machine.spatial.slack
  park_width : U.machine.rawBound + (M : ℕ) + 2 * machine.spatial.slack ≤ machine.spatial.bankSide
  raw_atlas_width : U.machine.rawBound + 8 * ordinary.mesh ≤ machine.spatial.bankSide
  raw_atlas_ambient : U.machine.rawBound + 8 * ordinary.mesh + 1 ≤ machine.ambient
  station_count : stationCount = K + (D.sizing R K).arrayCount K + ActualOutsideMovieScalars.eventSlots K * (2 * K) +
    3 * (D.sizing R K).bankCount U.early K + D.capPorts + R.extraStationary
  station_width : stationWidth = ordinary.registryStationaryWidth U.registryMinimum runExpansion storedWidth
    (machine.spatial.bankSide + 2)
  station_mesh : U.registryMinimum ≤ ordinary.mesh
  held_ordinary_gap : R.ordinaryHeldGap D.ordinary.arrayBound ≤ ordinary.arrayGap
  held_ordinary_depth : R.ordinaryHeldDepth D.ordinary.arrayBound ≤ ordinary.mesh
  held_cap_gap : R.capAtlasGap ≤ capHeldGap
  held_cap_depth : R.capAtlasDepth ≤ ordinary.mesh
  held_ordinary_width : ordinary.mesh + 2 ≤ storedWidth
  held_cap_width : U.scale * (M : ℕ) + 2 * (max capHeldGap ordinary.mesh + ordinary.mesh) + 2 ≤ storedWidth
  held_cap_margin : max capHeldGap ordinary.mesh + ordinary.mesh ≤ rooms.roomMarginNeed machine.arrayGap
  bank_minimum_slack : U.bankMinimum ≤ machine.spatial.slack
  bank_minimum_side : U.bankMinimum ≤ machine.spatial.bankSide
  bank_minimum_ambient : U.bankMinimum ≤ machine.ambient
  bank_fat_margin : ordinary.chartFat ≤ machine.spatial.bankMargin
  ordinary_cap_source_gap : cap.sourceGap ≤ stationGuard
  machine_gap : machine.arrayGap = machineArrayGap
  machine_spine : machine.budget.spineMinimum ≤ U.spineMinimum
  guard_buffer : machine.budget.numerics.sourceGuard ≤ runBuffer
  early_guard_buffer : U.sourceGuard ≤ runBuffer
  early_guard_station : U.sourceGuard ≤ stationGuard
  guard_far : machine.budget.numerics.sourceGuard ≤ far
  guard_stock : machine.budget.numerics.sourceGuard ≤ stationGuard
  expansion_eq : machine.schedule.expansion B0 = runExpansion
  cap_event_gap : cap.eventMargin D.capCoarse ≤ machine.schedule.gap K
  cap_time_gap : U.cap.recodingHeight D.capPorts ((D.sizing R K).portsPerCell U.early K) ≤ machine.schedule.gap K
  cap_array_room : footprintPackingWidth M U.scale wideCap.arrayGap D.capArrays ≤ machine.side
  wide_cap_room_margin : 2 * wideCap.reach + cap.space ≤ rooms.roomMarginNeed machine.arrayGap
  wide_cap_reserve : 2 * wideCap.reach + 2 * cap.space ≤ machine.spatial.reserveGap
  wide_cap_wall : wideCap.reach + cap.space + far ≤ machine.spatial.outerMargin
  wide_cap_clearance : 2 * wideCap.reach + 2 * cap.space + runExpansion ≤ machine.schedule.clearanceFloor
  wide_cap_ambient : wideCap.spacing + 2 * wideCap.reach + 2 * cap.space ≤ machine.ambient
  wide_cap_room_margin_full : 2 * wideCap.reach + max cap.space wideCap.pairGap + 2 * cap.eventPadding ≤
    rooms.roomMarginNeed machine.arrayGap
  wide_cap_reserve_full : 2 * wideCap.reach + 2 * cap.space + 2 * lookReach + wideCap.pairGap ≤
    machine.spatial.reserveGap
  wide_cap_wall_full : wideCap.reach + cap.space + far + 1 ≤ machine.spatial.outerMargin
  wide_cap_clearance_full : 2 * wideCap.reach + 2 * cap.space + 2 * lookReach + wideCap.pairGap + runExpansion ≤
    machine.schedule.clearanceFloor
  wide_cap_crossing_clearance : machine.schedule.maxWidth K B0 + machine.schedule.collar K +
    U.floor.bottom + (U.floor.top + (M : ℕ)) ≤ machine.schedule.clearanceFloor
  wide_cap_ambient_full : 2 * (wideCap.reach + lookReach) + B0 + runExpansion + wideCap.spacing + 2 * cap.space ≤
    machine.ambient
  wide_cap_bank_margin : wideCap.reach + 1 ≤ machine.spatial.bankMargin
  wide_cap_bank_gap : 2 * wideCap.reach + max cap.space wideCap.pairGap + lookReach ≤ machine.spatial.bankGap
  wide_cap_lane_side : capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet ≤
    rooms.laneSide
  wide_cap_shoulder : max (capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos
    U.primitive_cap_outlet) lookReach ≤ wideCap.collarMargin
  wide_cap_core_pad : U.cap.capPad ≤ wideCap.coreWidth
  wide_cap_core_window : 2 * max U.cap.aperture wideCap.pairGap + 2 * U.cap.aperture + (M : ℕ) +
    endpointAvoidanceWidth D.capPorts M (wideCap.pairGap + U.cap.aperture + (M : ℕ)) ≤ wideCap.coreWidth
  wide_cap_collar_stock : 3 * max (max wideCap.pairGap cap.space) U.cap.aperture + 4 * U.cap.aperture +
    4 * (M : ℕ) ≤ wideCap.collarMargin
  wide_cap_array_pair : 2 * wideCap.reach + max cap.space wideCap.pairGap ≤ wideCap.arrayGap
  wide_cap_pair_legacy : lookReach ≤ wideCap.pairGap
  wide_cap_far_reach : 3 * far + 4 * (M : ℕ) ≤ wideCap.reach
  cap_side : capFarRoom ≤ machine.side
  cap_side_base : cap.roomSideFloor U.cap D.capCoarse ≤ machine.side
  ordinary_side : ordinary.roomWidth (machine.schedule.maxWidth K B0) stationWidth stationCount
    (rooms.roomMarginNeed machine.arrayGap) ≤ machine.side
  ordinary_array_native_gap : cap.nativeGuard ≤ ordinary.arrayGap
  ordinary_cap_array_gap : ordinary.arrayGap ≤ cap.arrayGap
  ordinary_room_gap : machine.arrayGap ≤ ordinary.arrayGap
  ordinary_inset : ordinary.inset ≤ (machine.spatial.outerMargin : ℤ)
  cap_room_margin : 4 * D.capCoarse ≤ machine.spatial.outerMargin
  cap_far_margin : far ≤ machine.spatial.outerMargin
  cap_ambient : cap.ambientFloorWithFar U.cap D.capCoarse far B0 capWidth runExpansion ≤ machine.ambient
  cap_event_margin : cap.eventMargin D.capCoarse ≤ rooms.roomMarginNeed machine.arrayGap
  cap_bank_margin : 4 * D.capCoarse + 1 ≤ machine.spatial.bankMargin
  cap_macro_margin : 4 * D.capCoarse + 1 + 5 * (bankMesh : ℕ) ≤ machine.spatial.bankMargin
  cap_macro_gap : 6 * D.capCoarse + 1 + max (capWidth + 4 * D.capCoarse + runExpansion)
    (max (B0 + 2 * lookWidth + (M : ℕ)) (runExpansion + lookWidth + 4 * D.capCoarse)) +
      2 * (5 * (bankMesh : ℕ)) ≤ machine.spatial.bankGap
  cap_macro_raw_clear : 1 + 4 * ordinary.mesh ≤ 5 * (bankMesh : ℕ)
  cap_space_floor : max (max U.cap.attachedTop U.cap.standaloneTop) (max U.cap.capPad D.capCoarse) ≤ cap.space
  cap_native_wall : cap.nativeGuard ≤ machine.spatial.outerMargin
  cap_native_reserve : cap.nativeGuard ≤ machine.spatial.reserveGap
  cap_run_pair_clear : U.cap.separation + 2 * runExpansion ≤ machine.schedule.clearanceFloor
  cap_run_native_clear : cap.sourceGap + runExpansion ≤ machine.schedule.clearanceFloor
  cap_native_clear : cap.nativeGuard ≤ machine.schedule.clearanceFloor
  cap_clear_bank : U.cap.clearance ≤ machine.spatial.bankMargin
  bank_stock_margin : max U.bankMinimum (max U.cap.clearance U.machine.clearance) ≤ machine.spatial.bankMargin
  physicalB0 : B0 ≤ runExpansion
  cap_space_reserve : 2 * cap.space ≤ machine.spatial.reserveGap
  cap_local_gap : cap.sourceGap ≤ rooms.laneGap
  cap_bank_gap : 6 * D.capCoarse + 1 ≤ machine.spatial.bankGap
  cap_placement_gap : cap.arrayGap ≤ rooms.roomMarginNeed machine.arrayGap
  native_clearance : capClearance ≤ machine.schedule.clearanceFloor
  native_ambient : capAmbient ≤ machine.schedule.sizeFloor
  ordinary_clearance : ordinary.physicalClearanceFloor (machine.schedule.maxWidth K B0) stationWidth stationCount
    (machine.schedule.maxWidth K B0) ≤ machine.schedule.clearanceFloor
  ordinary_ambient : ordinary.ambientWidthFloor (machine.schedule.maxWidth K B0) stationWidth stationCount ≤ machine.schedule.sizeFloor
  registry_clearance : ordinary.registryPhysicalClearance U.registryMinimum runExpansion storedWidth
    (machine.spatial.bankSide + 2) (machine.schedule.maxWidth K B0) stationCount (machine.schedule.maxWidth K B0)
    U.floor.bottom (U.floor.top + (M : ℕ)) ≤ machine.schedule.clearanceFloor
  registry_ambient : ordinary.registryAmbientWidth U.registryMinimum runExpansion storedWidth
    (machine.spatial.bankSide + 2) (machine.schedule.maxWidth K B0) stationCount ≤ machine.schedule.sizeFloor
  registry_reserve_gap : max (1 + ordinary.registryGrowth U.registryMinimum runExpansion)
    (ordinary.physicalNativeGap (machine.schedule.maxWidth K B0) stationWidth stationCount) ≤ machine.spatial.reserveGap
  registry_bank_gap : max (1 + ordinary.registryGrowth U.registryMinimum runExpansion)
    (ordinary.physicalNativeGap (machine.schedule.maxWidth K B0) stationWidth stationCount) ≤ machine.spatial.bankGap
  registry_gap : ordinary.physicalNativeGap (machine.schedule.maxWidth K B0) stationWidth stationCount + 2 ≤
    machine.spatial.reserveGap
  bootstrap_compile :
    (∃ S : RealizedMovieSizing U.early, baseMinimum ≤ S.basePadding ∧
      S.FillsScheduledMovie P movie K B0 U.runSideBound U.runPairGap U.runGroupBound runGuard runBuffer) →
    ∃ G L : ℕ, U.early.minimum ≤ G ∧ 0 < L ∧ DirectionalFillerAt P M movie U.early.minimum K B0 G L








end ContinuousRectangleTilings


