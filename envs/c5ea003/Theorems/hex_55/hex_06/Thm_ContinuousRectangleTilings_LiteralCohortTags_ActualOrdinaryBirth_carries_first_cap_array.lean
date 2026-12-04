-- Prove2me | Theorems.hex_55.hex_06.Thm_ContinuousRectangleTilings_LiteralCohortTags_ActualOrdinaryBirth_carries_first_cap_array
-- name    : ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth.carries_first_cap_array
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T14:17:28.929489+00:00
-- url     : https://prove2.me/theorems/5506b447-0f33-5b41-8cf4-3e985cb0f6da
-- title:
--   Carrying the cap array through the first reflected birth
-- statement:
--   Given the actual first backward birth band and the stated hold, phase, and disjointness conditions, the cap array can be carried through that band. There is a positive stage whose outer array matches the cap phase and whose inner carrier set is the union of the cap and the newly born carriers. The inner waiting dual carries the corresponding chronological array state.
-- source:
--   Lean project Theorems/RectangleTilingsActualAttachedArrayState.lean, lines 46–156. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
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
import Definitions.hex_19.hex_9e.Def_RectangleTilingsActualAttachedArrayState
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Preserve the actual cap inventory and the first ordinary cohort
through the cap-adjacent birth and its reflected waiting representative. -/

set_option autoImplicit false
set_option maxHeartbeats 16500000
set_option maxRecDepth 13000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.CausalOrdinaryArrayState

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
  {mesh gap slotsPerBirth arraysPerSlot : ℕ} {cap held next : ArrayBoundary P movie scale} {k : ℕ}



end ContinuousRectangleTilings.ProjectedArray.CausalOrdinaryArrayState

section
namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth
end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray
open scoped Classical

theorem ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth.carries_first_cap_array {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {V : EventInterval} {events : ℕ}
    {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {native : Finset (Site 4)} {capLanes : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3} (cap : ArrayBoundary P movie scale)
    (Q : ActualOrdinaryBirth P M movie B V true room event mesh scale arrayGap width sourceBound
      arrayBound maxCuts reserve stationGuard guard native (cap.footprintSupport ∪ capLanes) boxes exitKeys exitBoxes)
    (initial : CausalOrdinaryArrayState room true mesh arrayGap maxCuts arrayBound
      (cap.waitingDual M) 0 (cap.waitingDual M))
    (hIndex : event.val = 0) (hScale : 0 < scale) (hPeriod : (M : ℕ) ∣ V.width)
    (hWidth : (M : ℕ) ≤ V.width)
    (hRoom : Pairwise fun a b => (room a).SeparatedBy (room b) 1)
    (hArrayInside : cap.footprintSupport ⊆ B.finsetCells)
    (hApart : Disjoint cap.footprintSupport Q.born.footprintSupport)
    (runPorts : Finset (Site 4))
    (hRun : runPorts ⊆ native ∩ extrudedRegion movie V.lower V.width B.finsetCells)
    (hClear : Disjoint (reflectRegion movie 0
      ((native ∩ extrudedRegion movie V.lower V.width B.finsetCells) ∪
        ((Q.ports ∪ runPorts) ∪ extrudedRegion movie V.lower V.width capLanes)))
      (extrudedRegion movie (-V.upper) V.width (cap.waitingDual M).footprintSupport)) :
    let reserveCells := (native ∩ extrudedRegion movie V.lower V.width B.finsetCells) ∪
        ((Q.ports ∪ runPorts) ∪ extrudedRegion movie V.lower V.width capLanes)
    ∃ input output : ArrayBoundary P movie scale,
      PositiveArrayStage B.finsetCells input output reserveCells V.lower V.width ∧
      output.PhaseMatched M cap ∧
      input.carriers = cap.carriers ∪ Q.born.carriers ∧
      Nonempty (CausalOrdinaryArrayState room true mesh arrayGap maxCuts arrayBound
        (cap.waitingDual M) 1 (input.waitingDual M)) := by sorry
