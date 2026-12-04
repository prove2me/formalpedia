-- Prove2me | Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
-- name    : RectangleTilingsActualMovieMachinePlan
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:22:05.899375+00:00
-- url     : https://prove2.me/theorems/9ca67214-95a4-53e2-9a76-c546132be786
-- title:
--   RectangleTilingsActualMovieMachinePlan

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
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_fc.hex_e9.Def_RectangleTilingsActualMachineStartupContracts
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank

/-! Collect the actual post-count machine choices in scheduler order.
The ambient box and literal outside sources are supplied only after all
compile, parking and clock thresholds have been fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

def ActualMovieBankCompilerAt
    (M mesh : ℕ+) (events K bankCount physicalBound side width depth machineFloor
      roomMargin outerMargin reserveGap bankSide bankGap bankMargin ambientNeed : ℕ) : Prop :=
  ∀ {ι τ : Type} [DecidableEq ι] [Fintype τ] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
    (W : ScheduledMovieRealization S) (phase : Site 3) (g0 B0 G₀ : ℕ),
  Fintype.card τ ≤ bankCount → I.card ≤ K → max B0 W.expansion ≤ physicalBound →
  (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G₀ (kind p)) →
  (∀ j, (ambientNeed : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) →
  let base := projectedLatticeBox A movie
  let physical (p : ι) := projectedLatticeBox (W.physicalBox p) movie
  let bankRoom := (bankCount + 1) * (bankSide + (mesh : ℕ) * bankGap)
  let machineBound := ((M : ℕ) + 1) * width + depth
  ∃ G : SharedMovieEndpointGrid M events base I physical side width depth roomMargin outerMargin reserveGap,
  ∃ outerBank : PreselectedTransverseLanes mesh phase base (Finset.univ : Finset Unit)
    (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle G.machine) bankRoom bankGap bankMargin,
  ∃ fineBank : PreselectedTransverseLanes mesh phase base (Finset.univ : Finset τ)
    (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin,
    (∀ p, (fineBank.box p).IsNestedIn (outerBank.box ((), p.2))) ∧
    ∀ j, (machineFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j ∧
      G.machine.upper j - G.machine.lower j ≤ (machineBound : ℤ)

structure ActualMovieMachinePlan (P : Finset (Box 4)) (M mesh : ℕ+) (movie : Fin 4)
    {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (E : ActualMachineEarlyScalars) (F : ActualOutsideMovieScalars) (rooms : ActualOutsideRoomFloors)
    (K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap : ℕ) (kb oldFat oldClear : Fin 3 → ℕ) where
  trackCount : ℕ
  exportBound : ℕ
  budget : ParkedCollectorCenterBudget P M movie cutoff E.terminalWidth capMinimum a E.rawBound E.phasePad
    (max B0 (scale * (M : ℕ))) E.rawBound (K + trackCount) (F.collectorSourceCount early K exportBound) kb oldFat oldClear
  clock : ActualMachineTiming M E exportBound budget.numerics.movieMinimum
  collars : ActualMachineCollarScalars
  collarGuardPos : 0 < collars.guard
  collarWidthPos : 0 < collars.width
  collarHeightPos : 0 < collars.height
  collarSourceGap : collars.sourceGap =
    max (collars.guard + (E.rodMinimum + 2 * (E.fine : ℕ) : ℕ)) (E.separation : ℤ)
  trackSpace : ℕ
  sourceSpace : requestedSpace ≤ trackSpace
  centerSpace : budget.numerics.sourceGuard ≤ trackSpace
  collarSpace : collars.sourceGap ≤ (trackSpace : ℤ)
  zeroPortGap : collars.roomGap ≤ trackSpace
  arrayGap : ℕ
  arrayRoom : ℕ
  buildMachine : OwnedMachineCompilerAt P M movie E.aperture E.stageHeight scale (F.arrayCount K) trackCount exportBound
    trackSpace arrayGap arrayRoom (E.originalGuard : ℤ)
  solveCollars : RegisteredMachineCollarCompilerAt P M movie E.minimumPort E.minimumPhysical E.rodMinimum
    E.rawBound E.terminalWidth E.phasePad E.clearance E.separation E.collarNeeds E.fine
    scale (max B0 (scale * (M : ℕ))) (K + trackCount) (F.collectorSourceCount early K exportBound)
    trackCount collars.roomGap collars.roomFloor collars.guard collars.width collars.height collars.sourceGap
  exteriorFat : ℕ
  exteriorClearance : ℕ
  exteriorFatPos : 0 < exteriorFat
  exteriorClearancePos : 0 < exteriorClearance
  solveExterior : BankedMachineExteriorCompilerAt P M movie E.exteriorMinimum (F.bankCount early K) K B0
    exteriorFat exteriorClearance
  side : ℕ
  width : ℕ
  depth : ℕ
  sidePos : 0 < side
  widthPos : 0 < width
  depthPos : 0 < depth
  sidePeriod : (M : ℕ) ∣ side
  widthPeriod : (M : ℕ) ∣ width
  depthPeriod : (M : ℕ) ∣ depth
  sideLarge : rooms.endpointNeed M scale arrayGap ≤ side
  widthLarge : rooms.machineNeed M E collars scale arrayGap arrayRoom trackCount ≤ width
  depthLarge : rooms.machineNeed M E collars scale arrayGap arrayRoom trackCount ≤ depth
  spatial : ActualMachineGridBankScalars
  spatial_eq : spatial = ActualMachineGridBankScalars.choose M mesh E collars rooms B0 width depth
    exteriorFat exteriorClearance budget.numerics.sourceGuard budget.numerics.ambientMinimum
  faceRoom : ℕ
  faceRoomPos : 0 < faceRoom
  bankRoom : ℕ
  bankRoomPos : 0 < bankRoom
  ambient : ℕ
  ambient_pos : 0 < ambient
  ambientBank : bankRoom ≤ ambient
  ambientFace : faceRoom ≤ ambient
  ambientGeometry : spatial.ambient ≤ ambient
  schedule : RealizedMovieSizing early
  scheduleWork : schedule.work = F.work
  scheduleClock : schedule.length = E.fullMovieLength clock.middle
  schedulePadding : schedule.basePadding = max early.padding (max baseMinimum F.basePadding)
  scheduleGap : additionalGap ≤ schedule.gap K
  scheduleSources : F.portsPerCell early K = schedule.localCount K
  scheduleClearance : spatial.clearance ≤ schedule.clearanceFloor
  scheduleAmbient : ambient ≤ schedule.sizeFloor
  buildGridAndBank : ActualMovieBankCompilerAt M mesh (ActualOutsideMovieScalars.eventSlots K) K (F.bankCount early K)
    (max B0 (schedule.expansion B0)) side width depth (rooms.machineNeed M E collars scale arrayGap arrayRoom trackCount)
    (rooms.roomMarginNeed arrayGap) spatial.outerMargin spatial.reserveGap spatial.bankSide spatial.bankGap spatial.bankMargin bankRoom
  buildFaces : MachineCollectorFaceCompilerAt P M movie E.terminalWidth E.slotNeed E.transverse E.slot E.aperture
    exportBound (K + 1 + F.bankCount early K) E.rawBound
    (max (max B0 (schedule.expansion B0)) (max (((M : ℕ) + 1) * width + depth) E.rawBound))
    spatial.bankGap spatial.bankMargin faceRoom







end ContinuousRectangleTilings


