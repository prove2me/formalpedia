-- Prove2me | Definitions.hex_99.hex_60.Def_RectangleTilingsStandaloneCapParkingAtFace
-- name    : RectangleTilingsStandaloneCapParkingAtFace
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:29:59.033577+00:00
-- url     : https://prove2.me/theorems/99605c73-0d61-5b5a-89fd-030d6abd24eb
-- title:
--   RectangleTilingsStandaloneCapParkingAtFace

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Definitions.hex_30.hex_89.Def_RectangleTilingsUnaryParkingWaitingSeed
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_ed.hex_72.Def_RectangleTilingsBackwardEventUnaryParkingJoin
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
import Definitions.hex_cb.hex_3e.Def_RectangleTilingsScheduledCapWrapReadback
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_91.hex_d3.Def_RectangleTilingsGenuineUpperCapBootstrap
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_76.hex_0d.Def_RectangleTilingsThreeStageArrayMovie
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_22.hex_68.Def_RectangleTilingsCapBackwardEventParkingAssembly
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Join the actual upper cap at a standalone recoding face without a global empty-event hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 10200000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

/-- The standalone upper collar starts at the actual cap face and uses
its original literal outgoing rectangles. The held array is the
canonical reflected phase of that same actual cap array. -/
theorem cap_with_actual_parking_at_literal_face
    {ζ : Type} {J : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3} {parkingGap parkingMargin minWidth : ℕ}
    (parking : FixedRunParking M movie (projectedLatticeBox A movie) (Finset.univ : Finset (Fin Z.ports.count))
      Z.ports.orientedParkingClip J obstacle parkingGap parkingMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M)
    (hCount : C.count = (Finset.univ : Finset (Fin Z.ports.count)).card)
    (D : parking.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth)
    (hFace : Rcap.window.upper = A.upper movie - (top : ℤ)) (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ))
    (physical : Finset (Site 3)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let held := Z.array.waitingDual M
    let streams := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => -Rcap.window.upper ≤ u movie ∧ u movie < -Rcap.window.lower
    let outgoing := held.reflectHeight C.height
    PositiveArrayStage base held held
      (extrudedRegion movie (-Rcap.window.upper) C.height physical ∪ reserve) (-Rcap.window.upper) C.height →
    outgoing.PhaseMatched M Z.array ∧
    PositiveArrayStage base outgoing (ArrayBoundary.empty P movie scale)
      ((extrudedRegion movie Rcap.window.lower C.height physical ∪ Z.literalCapPhysical) ∪
        reflectRegion movie 0 (streams.filter (fun u => u movie < -Rcap.window.lower)))
      Rcap.window.lower (C.height + top) := by
  intro base held streams reserve outgoing hPark
  have hPhase : held.PhaseMatched M (Z.array.waitingDual M) :=
    ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
  have hPeriod : (M : ℕ) ∣ C.height :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd (Finset.mem_range.mp hk))
  have hJoin := ArrayBoundary.phaseMatched_trans
    (hPhase.reflect_periodic_to_waitingDual M hPark.inputFits hPeriod) (Z.array.waitingDual_twice_phase M)
  have hTime : A.upper movie - (top : ℤ) = -(-Rcap.window.upper) := by rw [neg_neg, hFace]
  have hSource :
      reflectRegion movie 0 ((Finset.univ : Finset (Fin Z.ports.count)).biUnion
        (fun p => (Z.ports.orientedParkingClip p).movieCells)) = Z.channels := by
    simp only [Z.ports.orientedParkingClip_familyCover, Bool.false_eq_true, if_false, reflectRegion_involutive]
  have hAt (p : Fin Z.ports.count) (_ : p ∈ (Finset.univ : Finset (Fin Z.ports.count))) :
      (Z.ports.orientedParkingClip p).start + ((Z.ports.orientedParkingClip p).width : ℤ) = -Rcap.window.upper := by
    simp only [Z.ports.orientedParkingClip_end p, Bool.false_eq_true, if_false, hFace]
  have hResult := D.prepend_reflectedParking_before_literal_emission held Z.array (ArrayBoundary.empty P movie scale)
    (A.upper movie - (top : ℤ)) top hTime hM hJoin Z.literalCapPhysical Z.channels physical hSource hAt Z.stage hPark
  have hEmpty : (ArrayBoundary.empty P movie scale).carriers = ∅ := rfl
  refine ⟨hJoin, ?_⟩
  rw [neg_neg] at hResult
  apply hResult.emptyOutput_of_fullHeight
  intro p hp
  exact (Finset.notMem_empty p (hEmpty ▸ hp)).elim

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput


