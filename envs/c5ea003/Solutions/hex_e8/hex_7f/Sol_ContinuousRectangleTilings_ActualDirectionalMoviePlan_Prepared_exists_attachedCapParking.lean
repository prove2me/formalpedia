-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_attachedCapParking
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:34:12.597882+00:00
-- url     : https://prove2.me/submissions/98d0a5a2-81b6-45e8-b427-8f82678b6294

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_63.hex_a6.Def_RectangleTilingsActualAttachedStableParking
import Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_d8.hex_8c.Def_RectangleTilingsActualPreparedAttachedCap
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
import Definitions.hex_1d.hex_71.Def_RectangleTilingsPreparedRightChronologyAddress
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_13.hex_cd.Def_RectangleTilingsCapEventOriginalSourceJoin
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_7f.Def_RectangleTilingsAttachedCapTimedSources
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_2c.hex_8c.Def_RectangleTilingsActualScheduledParkingConnectors
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_b1.hex_c2.Def_RectangleTilingsUnifiedOutsideStock
import Definitions.hex_ba.hex_f3.Def_RectangleTilingsActualGuardedCapBank
import Definitions.hex_ad.hex_2a.Def_RectangleTilingsUpperCapParkingReadback
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Theorems.hex_73.hex_a2.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_UpperCapMachineOutput_actualAttachedStableParking

/-! Choose the early source dimensions and cap height before the physical
minimum and run bound. Choose the recoding time from the port counts,
then select the positive collar's guards and geometric room sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualCapStartupScalars

variable {M : ℕ+} (E : ActualCapStartupScalars M)









end ActualCapStartupScalars



namespace ActualCapLateScalars

variable {M : ℕ+} (L : ActualCapLateScalars M)









theorem ambientFloorWithFar_bounds (E : ActualCapStartupScalars M) (coarse far physicalBound capWidth runWidth : ℕ) :
    L.ambientFloor E coarse ≤ L.ambientFloorWithFar E coarse far physicalBound capWidth runWidth ∧
    2 * far + 2 * max E.capPad far + (M : ℕ) ≤ L.ambientFloorWithFar E coarse far physicalBound capWidth runWidth ∧
    2 * far + physicalBound + 2 * (capWidth + 4 * coarse + runWidth) ≤
      L.ambientFloorWithFar E coarse far physicalBound capWidth runWidth := by
  unfold ambientFloorWithFar
  omega

theorem ambientFloor_bounds (E : ActualCapStartupScalars M) (coarse : ℕ) :
    L.positiveRoom ≤ L.ambientFloor E coarse ∧
      4 * E.capPad + (M : ℕ) ≤ L.ambientFloor E coarse ∧
      max (max E.attachedTop E.standaloneTop) (max E.capPad coarse) ≤ L.ambientFloor E coarse ∧
      2 * L.space ≤ L.ambientFloor E coarse := by
  unfold ambientFloor
  omega



end ActualCapLateScalars













end ContinuousRectangleTilings

end

/-! Keep both literal short-side margins of every occupied parking slot
and tile its positive projected complement around the actual clip. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings







namespace PreselectedTransverseLanes

open LiteralCohortTags
open scoped Classical

theorem parked_transverseInset_of_selected_shift
    {τ κ ν : Type} [Fintype ν] {M : ℕ+} {movie : Fin 4}
    {mesh : ℕ+} {phase : Site 3} {B : HalfOpenLatticeBox 3}
    {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
    (key : ν ↪ τ) (source : ν → PeriodicMovieClip M movie) (hKey : ∀ p, key p ∈ I)
    (F : FixedRunParking M movie B (Finset.univ : Finset ν) source J O gap margin)
    (slack width : ℕ) (hRoom : width + (M : ℕ) + 2 * slack ≤ side)
    (hNest : ∀ p, (source p).footprint.IsNestedIn B)
    (hWidth : ∀ p j, j ≠ (source p).normal →
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (width : ℤ))
    (hShift : ∀ p, F.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p)
    (p : ν) : (F.parked p).BankInset (L.box (key p, (F.parked p).normal)) slack := by
  let pull := L.pullbackKeys Finset.univ key (fun q _ => hKey q)
  intro j hj
  have h := (pull.sourceShift_geometry slack width source hRoom (fun q _ => hNest q)
    (fun q _ => hWidth q) p (Finset.mem_univ _)).2 j hj
  change (L.box (key p, (source p).normal)).lower j + (slack : ℤ) ≤
    ((source p).translateFootprint (F.shift p)).footprint.lower j ∧
    ((source p).translateFootprint (F.shift p)).footprint.upper j + (slack : ℤ) ≤
      (L.box (key p, (source p).normal)).upper j
  rw [hShift]
  exact h





end PreselectedTransverseLanes

namespace FixedRunParking.UnaryParkingConnectors



end FixedRunParking.UnaryParkingConnectors

namespace ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan



end ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan
end ContinuousRectangleTilings

end

/-! Raw outlets carry one inventory certificate. Each consumer reads its
own lower thresholds while retaining the selected original footprint. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  (L : ActualDirectionalMoviePlan U R K B0)









theorem sourceStock_for_collar {bankMinimum : ℕ} {A : HalfOpenLatticeBox 3} {clip : PeriodicMovieClip M movie}
    (hRaw : U.machine.rawBound ≤ U.cap.rawBound) (G : L.sourceStock bankMinimum A clip) :
    StationaryUnaryRod A clip U.cap.rodMinimum U.cap.rawBound U.cap.clearance :=
  G.rod.weaken_thresholds ((le_max_left _ _).trans (le_max_right _ _)) hRaw
    ((le_max_left _ _).trans (le_max_right _ _))

theorem sourceStock_for_collar_contact {bankMinimum : ℕ}
    {A : HalfOpenLatticeBox 3} {clip : PeriodicMovieClip M movie}
    (G : L.sourceStock bankMinimum A clip) :
    clip.footprint.NormalContactWidth A clip.normal (U.cap.phasePad + (M : ℕ)) :=
  G.normal_contact



end ContinuousRectangleTilings.ActualDirectionalMoviePlan

end

/-! The actual cap and first ordinary event park together at distinct,
preassigned bank addresses. Both native source times stay literal. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical



namespace ScheduledMovieRealization.UpperCapMachineOutput

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S}

theorem actualCapStartupPortGeometry (E : ActualCapStartupScalars M)
    {coarse capWidth : ℕ} {space : ℤ}
    {X : UpperCapCollars W E.capPad coarse capWidth E.radius space} {T : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    {Y : UpperCapLookahead X T regularGuard lookWidth lookReach}
    {scale arrayBound portBound rows cols width depth side margin arrayGap reserveGap n : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {row : Fin n → Fin rows} {col : Fin n → Fin cols}
    (Z : UpperCapMachineOutput Y scale E.aperture arrayBound portBound (E.capGuard : ℤ) obstacle J
      rows cols width depth side margin arrayGap reserveGap n row col)
    (hAperture : 0 < E.aperture) (hRodWidth : E.rodMinimum ≤ E.aperture)
    (hWidths : max E.transverse E.minimumPort ≤ E.aperture)
    (hPad : max E.aperture (max E.clearance (E.phasePad + (M : ℕ))) ≤ E.capPad)
    (hGuard : E.clearance ≤ E.capGuard) (hRaw : E.aperture + (M : ℕ) ≤ E.rawBound) :
    ActualStartupPortGeometry E (projectedLatticeBox A movie) Z.ports.orientedParkingClip := by
  have hA := (le_max_left _ _).trans hPad
  have hClear := ((le_max_left _ _).trans (le_max_right _ _)).trans hPad
  have hP := ((le_max_right _ _).trans (le_max_right _ _)).trans hPad
  obtain ⟨hNest, hMin, hContact, hShort, hTrans, hNormal, hSpan, _⟩ :=
    Z.oriented_parking_geometry E.rodMinimum (max E.transverse E.minimumPort) E.rawBound E.clearance E.phasePad 0
      hRodWidth hWidths hRaw (hRodWidth.trans hA) hP hClear (Int.ofNat_le.mpr hGuard) (Int.natCast_nonneg _)
      (hAperture.trans_le hA)
  exact ⟨fun p => ⟨hNest p, hMin p, fun j hj => (hShort p j hj).2, hTrans p, hNormal p, hSpan p⟩,
    fun p j hj => (hShort p j hj).1, hContact⟩



end ScheduledMovieRealization.UpperCapMachineOutput
end ContinuousRectangleTilings

end

/-! The first right event and the cap use the same actual recoding bay but
distinct literal source faces and distinct stable bank addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests}
  {K B0 : ℕ} {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)









variable {T : UpperCapRecodingWindow S} {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event))
  {eventWidth eventBound : ℕ} {eventCells : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie T.window.upper eventWidth eventBound false eventCells)







private theorem castParking_shift {J J' : Finset (AttachedKey V E ordinary)} (h : J = J')
    (F : FixedRunParking M movie (projectedLatticeBox A movie) J (attachedSource V E ordinary)
      (bankObstacleKeys I) (W.bankObstacle V.grid.machine) L.rooms.laneGap L.machine.spatial.bankMargin)
    (p : AttachedKey V E ordinary) :
    ((h ▸ F : FixedRunParking M movie (projectedLatticeBox A movie) J' (attachedSource V E ordinary)
      (bankObstacleKeys I) (W.bankObstacle V.grid.machine) L.rooms.laneGap L.machine.spatial.bankMargin)).shift p =
      F.shift p := by
  subst J'
  rfl



theorem exists_attachedCapParking_p2mProof_9be539cbf9cb
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hBound : L.D.capPorts + eventBound ≤ backwardPorts (L := L))
    (I₀ : V.AttachedNative (T := T)) (held : ArrayBoundary P movie U.scale)
    (hStock : ∀ p, L.sourceStock U.bankMinimum (projectedLatticeBox A movie) (ordinary.orientedParkingClip p))
    (hEventPair : Pairwise fun p q => (ordinary.footprint p).SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ))
    (hCross : ∀ p q, (E.source p).footprint.SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ))
    (hEventBank : ∀ p (q : L.BankKey) j,
      Disjoint (V.bank.box (q, j)).finsetCells (ordinary.footprint p).finsetCells)
    (hHeldHeight : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ))
    (hHeldCount : held.carriers.card ≤ (L.D.sizing R K).arrayCount K)
    (hHeldNest : ∀ p ∈ held.carriers, (arrayFootprint movie (held.atom p) U.scale).IsNestedIn V.grid.machine)
    (hHeldPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) U.scale).SeparatedBy
        (arrayFootprint movie (held.atom q) U.scale) (L.cap.nativeGuard : ℤ))
    (hCapHeld : ∀ p q, q ∈ held.carriers →
      (E.source p).footprint.SeparatedBy (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ))
    (hEventHeld : ∀ p q, q ∈ held.carriers →
      (ordinary.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ))
    (hNative : ∀ p q, q ∈ I₀.active →
      (ordinary.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (L.cap.sourceGap : ℤ)) :
    Nonempty (V.AttachedCapParking E ordinary ((Nat.le_add_left _ _).trans hBound) I₀ held) := by
  let key := attachedKey V E ordinary ((Nat.le_add_left _ _).trans hBound)
  have hTop : top + 1 < U.early.minimum := by
    have h := V.top_lt
    have h' := U.top_successor_le
    omega
  have hKey (p) : key p ∈ (Finset.univ : Finset L.BankKey) := Finset.mem_univ _
  have hOrd : ActualStartupPortGeometry U.cap (projectedLatticeBox A movie) ordinary.orientedParkingClip := by
    refine ⟨fun p => L.sourceStock_for_collar U.raw_agree.le (hStock p), ?_, fun p => L.sourceStock_for_collar_contact (hStock p)⟩
    intro p j hj
    exact (Int.ofNat_le.mpr ((max_le U.cap_transverse U.cap_terminal_port).trans (le_max_right _ _))).trans
      ((hStock p).collector.short_widths j hj).1
  have hCap := E.output.actualCapStartupPortGeometry U.cap U.cap_aperture_pos U.cap_rod_aperture
    (by simpa only [max_comm U.cap.transverse U.cap.minimumPort] using U.cap_short) U.cap_recoding_pad
    ((le_max_left _ _).trans U.cap_guard) U.cap_raw_aperture
  have hAvoid (p : AttachedKey V E ordinary) (q : L.BankKey) (_ : q ∈ Finset.univ) (j : Fin 3) :
      Disjoint (V.localBank.box (q, j)).finsetCells ((attachedSource V E ordinary) p).footprint.finsetCells := by
    rcases p with p | p
    · have h := V.macroBank.clearFine_of_clearCompartments V.bank V.bank_nested (E.sourceBank p) (q, j)
      exact (h.disjoint_finsetCells le_rfl).symm
    · exact hEventBank p q j
  have hSpace : (L.cap.sourceGap : ℤ) ≤ min (L.cap.space : ℤ) (L.lookWidth : ℤ) := by
    have hs := Int.ofNat_le.mpr L.capGapSpace
    have hw := L.lookWidth_space
    have h0 := Int.natCast_nonneg L.cap.space
    exact le_min hs (by omega)
  have hTime : (E.output.ports.count + ordinary.count) * U.cap.slot ≤ T.window.width := by
    rw [T.width, recoding_eq V]
    exact Nat.mul_le_mul ((Nat.add_le_add E.output.ports.count_le ordinary.count_le).trans
      (hBound.trans (le_max_right _ _))) U.cap_slot
  have hPeriod : (M : ℕ) ∣ T.window.width := by
    rw [T.width, recoding_eq V]
    exact U.early.slot_period.trans (dvd_mul_left _ _)
  have hCount : L.D.capPorts + eventBound ≤ (L.D.sizing R K).bankCount U.early K := by
    apply hBound.trans
    let F := L.D.sizing R K
    change F.portsPerCell U.early K ≤ F.bankCount U.early K
    have hSlot : 0 < ActualOutsideMovieScalars.eventSlots K := by
      unfold ActualOutsideMovieScalars.eventSlots
      omega
    have hMul := Nat.le_mul_of_pos_left (F.portsPerCell U.early K) hSlot
    unfold ActualOutsideMovieScalars.bankCount
    omega
  have hRoom (j : Fin 3) : (L.cap.positiveRoom : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j :=
    (Int.ofNat_le.mpr ((L.cap.ambientFloor_bounds U.cap L.D.capCoarse).1.trans
      ((L.cap.ambientFloorWithFar_bounds U.cap L.D.capCoarse L.far B0 L.capWidth L.runExpansion).1.trans
        (L.cap_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))))).trans (V.ambient (movie.succAbove j))
  have hSide : U.cap.rawBound + (M : ℕ) + 2 * L.machine.spatial.slack ≤ L.machine.spatial.bankSide :=
    (Nat.add_le_add_right (Nat.add_le_add_right U.cap_raw_machine _) _).trans L.park_width
  have hWall (j : Fin 3) :
      (projectedLatticeBox A movie).lower j + (L.cap.nativeGuard : ℤ) ≤ E.output.machine.lower j ∧
      E.output.machine.upper j + (L.cap.nativeGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j := by
    rw [E.machine]
    have h := V.grid.wall j
    have hm := Int.ofNat_le.mpr L.cap_native_wall
    exact ⟨by omega, by omega⟩
  obtain ⟨F, C, hC, D, hPos, hNest, hShift, _, hRead, hStage⟩ :=
    E.output.actualAttachedStableParking U.cap L.cap U.cap_timed L.capPark U.early.minimum B0 clearance hM
      V.recoding_pos hTop V.geom I₀ ordinary hCap hOrd ((le_max_right _ _).trans U.cap_guard) hEventPair hCross
      V.localBank key hKey L.machine.spatial.slack hAvoid E.positive hCount U.cap_rod_pos U.cap_needs
      U.cap_slot_period_floor hTime hPeriod hSide L.park_slack L.cap_clear_bank L.cap_local_gap held hHeldHeight
      (le_min U.min_cap U.scale_cap) (max_le_max L.physicalB0 le_rfl)
      (by have hi := V.card_le; omega) (L.cap_native_clear.trans V.clear) hSpace (E.machine.symm ▸ V.grid.nested)
      hWall (fun p hp => E.machine.symm ▸ ((V.grid.originalAvoid p (I₀.subset hp)).lower_gap (Int.ofNat_le.mpr L.cap_native_reserve)))
      (fun p hp => E.machine.symm ▸ hHeldNest p hp) hHeldPair hCapHeld hEventHeld hNative hRoom E.machine
  have hAll := backwardCapEventKeys_eq_univ E.output.ports ordinary
  let Fu : FixedRunParking M movie (projectedLatticeBox A movie) (Finset.univ : Finset (AttachedKey V E ordinary))
      (attachedSource V E ordinary) (bankObstacleKeys I) (W.bankObstacle V.grid.machine)
      L.rooms.laneGap L.machine.spatial.bankMargin := hAll ▸ F
  have hFu : ∀ p, Fu.parked p = F.parked p := by
    intro p
    exact congrArg (((attachedSource V E ordinary) p).translateFootprint)
      (castParking_shift V E ordinary hAll F p)
  have hIn (p : AttachedKey V E ordinary) :
      ((attachedSource V E ordinary) p).footprint.IsNestedIn (projectedLatticeBox A movie) := by
    rcases p with p | p
    · exact E.sourceNested p
    · exact (hStock p).rod.nested
  have hWide (p : AttachedKey V E ordinary) (j : Fin 3) (hj : j ≠ ((attachedSource V E ordinary) p).normal) :
      ((attachedSource V E ordinary) p).footprint.upper j - ((attachedSource V E ordinary) p).footprint.lower j ≤
        (U.cap.rawBound : ℤ) := by
    rcases p with p | p
    · exact (E.output.ports.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr U.cap_raw_aperture)
    · exact ((hStock p).rod.maxWidth j hj).trans (Int.ofNat_le.mpr U.raw_agree.le)
  have hFuShift : ∀ p, Fu.shift p = (V.localBank.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift
      L.machine.spatial.slack (attachedSource V E ordinary) p := by
    intro p
    exact (castParking_shift V E ordinary hAll F p).trans (hShift p)
  refine ⟨⟨F, C, hC, D, hPos, hNest, ?_, hRead, hStage⟩⟩
  intro p
  rw [← hFu p]
  exact V.localBank.parked_transverseInset_of_selected_shift key (attachedSource V E ordinary) hKey Fu
    L.machine.spatial.slack U.cap.rawBound hSide hIn hWide hFuShift p

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_attachedCapParking_p2mProof_9be539cbf9cb := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_attachedCapParking_p2mProof_9be539cbf9cb
