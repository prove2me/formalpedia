-- Prove2me | Theorems.hex_62.hex_ea.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_actualOrdinaryBirth_with_externalBank
-- name    : ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_actualOrdinaryBirth_with_externalBank
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:30:00.158634+00:00
-- url     : https://prove2.me/theorems/62ea049f-2865-53d5-82a6-5066c7da74e7
-- title:
--   An ordinary event with external bank and held array atlases
-- statement:
--   Given a prepared schedule, the selected event band, and separate certified atlases for held array stock and bank lanes, the theorem constructs the actual positive ordinary birth in the chosen orientation. The atlas boxes remain literal in the combined registry, and each source clears the stored boxes, bank boxes and actual assigned run bases.
-- source:
--   Lean project Theorems/RectangleTilingsPreparedExternalOrdinaryBirth.lean, lines 26–160. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and count-first bounds (lines 194–204).

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_17.hex_c0.Def_RectangleTilingsPreparedOrdinaryBirth
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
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
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Use the same ordinary registry for an attached cap cut. The external
bank atlas can include the exact still-moving cap pipes in addition to the
literal reserved parking slots. -/
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 19500
noncomputable section

section
namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ActualDirectionalMoviePlan
open ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

theorem ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_actualOrdinaryBirth_with_externalBank (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRegistry : (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose = U.registryMinimum)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (reverse : Bool)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) (held : ArrayBoundary P movie U.scale)
    {σ τ κ : Type} [Fintype σ] [Fintype τ] (clips : Finset κ) (clip : κ → PeriodicMovieClip M movie)
    (storedActual : σ → Finset (Site 3)) (storedNormal : σ → Fin 3)
    (occupied : τ → Option (PeriodicMovieClip M movie)) (bankNormal : τ → Fin 3) (address : κ → τ) :
    let base := projectedLatticeBox A movie
    let birthBand := S.band c
    let regular := regularPhysicalMovieBandInventory I B movie kind birthBand
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := if reverse then birthBand.lower + birthBand.upper - ((B p).lower movie + (len p : ℤ)) else (B p).lower movie
    let run := ↥(W.eventAssignedRuns c)
    let bankActual := fun p : τ => PreselectedTransverseLanes.occupiedFootprint (occupied p)
    let near := L.ordinary.physicalNativeGap (L.machine.schedule.maxWidth K B0) L.stationWidth L.stationCount
    let grow := L.ordinary.registryGrowth U.registryMinimum L.runExpansion
    ∀ (storedAtlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) base 0 L.ordinary.mesh L.ordinary.chartFat
        L.storedWidth storedActual storedNormal)
      (bankAtlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) base 0 L.ordinary.mesh L.ordinary.chartFat
        (L.machine.spatial.bankSide + 2) bankActual bankNormal),
    (∀ p : σ, (storedAtlas.box p).IsNestedIn V.grid.machine) →
    (∀ p q, (storedAtlas.box p).SeparatedBy (bankAtlas.box q) 1) →
    (∀ (p : run) (q : τ), (W.eventRunBase p.val).SeparatedBy (bankAtlas.box q) (1 + (grow : ℤ))) →
    (∀ p ∈ regular, ∀ q : τ, (projectedLatticeBox (B p) movie).SeparatedBy (bankAtlas.box q) (near : ℤ)) →
    Finset.univ.biUnion storedActual = held.footprintSupport →
    Finset.univ.biUnion bankActual = clips.biUnion (fun p => (clip p).footprint.finsetCells) →
    (∀ p ∈ clips, occupied (address p) = some (clip p)) → (clips : Set κ).InjOn address →
    I.card + Fintype.card σ + Fintype.card τ ≤ L.stationCount →
    ∃ boxes : (run ⊕ (σ ⊕ τ)) → HalfOpenLatticeBox 3,
    ∃ birth : ActualOrdinaryBirth P M movie base birthBand reverse V.grid.room event L.ordinary.mesh U.scale
      L.ordinary.arrayGap U.ordinaryWidth (4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2)
      L.D.ordinary.arrayBound (2 * L.D.ordinary.maxPorts) L.D.ordinary.reserve L.stationGuard L.D.ordinary.guard
      W.wrappedPhysical (held.footprintSupport ∪ clips.biUnion (fun p => (clip p).footprint.finsetCells)) boxes
      (parkedBandPorts regular birthBand.lower birthBand.width level len) (fun p => projectedLatticeBox (B p) movie),
    (∀ p : σ, boxes (.inr (.inl p)) = storedAtlas.box p) ∧
    (∀ p : τ, boxes (.inr (.inr p)) = bankAtlas.box p) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (bankAtlas.box q) (L.stationGuard : ℤ)) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (storedAtlas.box q) (L.stationGuard : ℤ)) ∧
    (∀ p (q : run), (birth.sources.footprint p).SeparatedBy (W.eventRunBase q.val) (L.stationGuard : ℤ)) := by sorry
