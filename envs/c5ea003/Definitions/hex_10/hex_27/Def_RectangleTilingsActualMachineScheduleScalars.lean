-- Prove2me | Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
-- name    : RectangleTilingsActualMachineScheduleScalars
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:19:37.472212+00:00
-- url     : https://prove2.me/theorems/10270c35-3f37-501a-9b14-519e1f6b81e2
-- title:
--   RectangleTilingsActualMachineScheduleScalars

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
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_57.hex_8b.Def_RectangleTilingsRealizedMovieRoomBank

/-! Read the count-first machine and the outside bounds into the
width-first scheduler without inspecting any actual event sources. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

structure ActualOutsideMovieScalars where
  ordinaryPorts : ℕ
  lowerPorts : ℕ
  upperPorts : ℕ
  ordinaryArrays : ℕ
  lowerArrays : ℕ
  upperArrays : ℕ
  collectorGap : ℕ
  basePadding : ℕ
  clearanceFloor : ℕ
  sizeFloor : ℕ
  work : ℕ → ℕ
  work_mono : Monotone work

namespace ActualOutsideMovieScalars

def eventSlots (K : ℕ) : ℕ := 6 * K + 1

def capPorts (F : ActualOutsideMovieScalars) : ℕ := F.lowerPorts + F.upperPorts

def portsPerCell {M : ℕ+} {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (F : ActualOutsideMovieScalars) (K : ℕ) : ℕ :=
  F.ordinaryPorts + K * early.runCount + F.lowerPorts + F.upperPorts

def arrayCount (F : ActualOutsideMovieScalars) (K : ℕ) : ℕ :=
  max F.lowerArrays F.upperArrays + eventSlots K * F.ordinaryArrays

def bankCount {M : ℕ+} {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (F : ActualOutsideMovieScalars) (K : ℕ) : ℕ :=
  2 * (eventSlots K * F.portsPerCell early K) + F.capPorts



theorem bankCount_exact {M : ℕ+} {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (F : ActualOutsideMovieScalars) (K : ℕ) :
    Fintype.card (ScheduledMovieBankKey (eventSlots K) (F.portsPerCell early K) F.capPorts) = F.bankCount early K :=
  scheduledMovieBankKey_card _ _ _

def collectorSourceCount {M : ℕ+} {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (F : ActualOutsideMovieScalars) (K exportBound : ℕ) : ℕ :=
  F.bankCount early K + 2 * ActualMachineEarlyScalars.machineExportCount M exportBound



end ActualOutsideMovieScalars

structure ActualMachineTiming (M : ℕ+) (E : ActualMachineEarlyScalars)
    (exportBound phaseFloor : ℕ) where
  middle : ℕ
  collar : ℕ
  center : ℕ
  middleLarge : E.stageHeight ≤ middle
  collarLarge : (M : ℕ) ≤ collar
  collarPeriod : (M : ℕ) ∣ collar
  middlePeriod : (M : ℕ) ∣ middle
  portsFit : ActualMachineEarlyScalars.machineExportCount M exportBound * E.slot ≤ collar
  clock : ∀ start : ℤ, ∃ T : MachineRecodingTiming M start E.stageHeight middle collar center,
    ∃ C : LiteralMovieChronology T.left.upper T.right.lower M,
      let finish := start + (E.fullMovieLength middle : ℤ)
      C.count = 3 * (M : ℕ) ∧ C.height = center ∧
      start ≤ T.left.upper ∧ start ≡ T.left.upper [ZMOD (M : ℤ)] ∧
      -finish ≤ -T.right.lower ∧ -finish ≡ -T.right.lower [ZMOD (M : ℤ)] ∧
      ∀ k < C.count, max phaseFloor (E.terminalWidth + (M : ℕ)) ≤ (C.cell k).width



/-- Supply only the actual side-specific schedule budgets and the chosen
machine clock. The scheduler's native collar still depends on its own counts. -/
def ActualMachineTiming.realizedMovieSizing
    {M : ℕ+} (E : ActualMachineEarlyScalars) {exportBound phaseFloor : ℕ}
    (T : ActualMachineTiming M E exportBound phaseFloor) (hH : 0 < E.stageHeight) (hPeriod : (M : ℕ) ∣ E.stageHeight)
    (F : ActualOutsideMovieScalars) (baseMinimum additionalGap clearanceNeed ambientNeed : ℕ)
    {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor) : RealizedMovieSizing early where
  basePadding := max early.padding (max baseMinimum F.basePadding)
  length := E.fullMovieLength T.middle
  collectorGap := max F.collectorGap additionalGap
  ordinaryCap := F.ordinaryPorts
  lowerCap := F.lowerPorts
  upperCap := F.upperPorts
  work := F.work
  clearanceFloor := max F.clearanceFloor clearanceNeed
  sizeFloor := max F.sizeFloor ambientNeed
  padding_le := le_max_left _ _
  length_pos := by unfold ActualMachineEarlyScalars.fullMovieLength; omega
  length_period := dvd_add (dvd_add hPeriod T.middlePeriod) hPeriod
  work_mono := F.work_mono



end ContinuousRectangleTilings


