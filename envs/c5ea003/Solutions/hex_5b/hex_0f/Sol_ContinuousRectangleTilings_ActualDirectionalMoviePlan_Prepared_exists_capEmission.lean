-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_capEmission
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:30:05.538326+00:00
-- url     : https://prove2.me/submissions/fdabdb47-f31e-4a44-92a3-968bee8afd25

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_3b.hex_84.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_UpperCapLookahead_emitWithActualEndpointGrid

/-! The actual machine dimensions determine the late room and bank
thresholds. The width-first scheduler can choose an ambient box only
after those thresholds have been computed. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualOutsideRoomFloors







end ActualOutsideRoomFloors



namespace ActualMachineGridBankScalars







theorem choose_bank_bounds (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    (bankMesh : ℕ) ∣ B.bankSide ∧ 0 < B.bankSide ∧ E.rawBound + (M : ℕ) + 2 * B.slack ≤ B.bankSide ∧
      F.laneGap ≤ B.slack ∧ B.reserveGap ≤ B.bankGap ∧
      2 * B.grow + 1 ≤ B.reserveGap ∧ 4 * B.exteriorMesh + B.grow + 1 ≤ B.reserveGap ∧
      centerGuard ≤ B.reserveGap ∧ L.sourceGap ≤ (B.reserveGap : ℤ) ∧
      4 * B.exteriorMesh ≤ B.bankMargin ∧ centerGuard ≤ B.bankMargin ∧ E.clearance ≤ B.bankMargin ∧
      4 * B.exteriorMesh ≤ B.outerMargin ∧ centerGuard ≤ B.outerMargin ∧
      max L.guard (E.clearance : ℤ) ≤ (B.outerMargin : ℤ) := by
  intro B
  have hSupport : max F.laneSide (E.rawBound + (M : ℕ) + 2 * B.slack) + 1 ≤ B.bankSide :=
    Nat.le_mul_of_pos_left _ bankMesh.pos
  have hGapL : L.sourceGap.toNat ≤ B.reserveGap :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hWallL : L.guard.toNat ≤ B.outerMargin :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hWallEarly : E.clearance ≤ B.outerMargin :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨dvd_mul_right _ _, (Nat.succ_pos _).trans_le hSupport,
    (le_max_right _ _).trans ((Nat.le_succ _).trans hSupport), le_max_right _ _, le_max_right _ _,
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_left _ _).trans (le_max_right _ _), ?_,
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  · have h := Int.ofNat_le.mpr hGapL
    omega
  · exact max_le (by have h := Int.ofNat_le.mpr hWallL; omega) (Int.ofNat_le.mpr hWallEarly)





end ActualMachineGridBankScalars



end ContinuousRectangleTilings

end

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

theorem roomSideFloor_bounds (E : ActualCapStartupScalars M) (coarse : ℕ) :
    L.roomFloor ≤ L.roomSideFloor E coarse ∧
      max E.attachedTop (max E.capPad coarse) ≤ L.roomSideFloor E coarse ∧
      2 * L.space ≤ L.roomSideFloor E coarse := by
  unfold roomSideFloor
  omega

end ActualCapLateScalars













end ContinuousRectangleTilings

end

/-! The actual cap and its standalone parking start from the same protected
schedule, endpoint grid and bank used by the ordinary and central stages. -/

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 22000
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


















theorem exists_capEmission_p2mProof_406ba68080c1 (T : UpperCapRecodingWindow S) (attached : Option (Fin (events V))) :
    Nonempty (V.CapEmission T attached) := by
  obtain ⟨Y⟩ := V.lookahead T
  have hExpansion := V.expansion.trans L.expansion_eq
  have hWide (j : Fin 3) : (L.machine.ambient : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j :=
    (Int.ofNat_le.mpr (L.machine.scheduleAmbient.trans V.size_le)).trans (V.ambient (movie.succAbove j))
  obtain ⟨hBase, hSpan, hNative⟩ :=
    L.cap.ambientFloorWithFar_bounds U.cap L.D.capCoarse L.far B0 L.capWidth L.runExpansion
  obtain ⟨_, _, hCut, hSpace⟩ := L.cap.ambientFloor_bounds U.cap L.D.capCoarse
  have hCapExtent : ∀ j, (L.cap.ambientFloor U.cap L.D.capCoarse : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j :=
    fun j => (Int.ofNat_le.mpr (hBase.trans L.cap_ambient)).trans (hWide j)
  have hb := ActualMachineGridBankScalars.choose_bank_bounds M L.bankMesh U.machine L.machine.collars L.rooms B0
    L.machine.width L.machine.depth L.machine.exteriorFat L.machine.exteriorClearance
    L.machine.budget.numerics.sourceGuard L.machine.budget.numerics.ambientMinimum
  rw [← L.machine.spatial_eq] at hb
  obtain ⟨hBankDvd, _, _, _, hReserveBank, _⟩ := hb
  have hBankSpace := L.cap_space_reserve.trans hReserveBank
  let macroSide := ((L.D.sizing R K).bankCount U.early K + 1) *
    (L.machine.spatial.bankSide + (L.bankMesh : ℕ) * L.machine.spatial.bankGap)
  have hBankMacro : L.machine.spatial.bankGap ≤ macroSide :=
    ((Nat.le_mul_of_pos_left _ L.bankMesh.pos).trans (Nat.le_add_left _ _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hMacroPhase : (M : ℕ) ∣ macroSide :=
    (dvd_add (L.ordinary.hMeshM.trans (L.bank_period_ordinary.trans hBankDvd))
      (L.ordinary.hMeshM.trans (L.bank_period_ordinary.trans (dvd_mul_right _ _)))).trans (dvd_mul_left _ _)
  have hCutSpace : max (max U.cap.standaloneTop U.cap.attachedTop) (max U.cap.capPad L.D.capCoarse) ≤ L.cap.space :=
    by simpa only [max_comm U.cap.attachedTop U.cap.standaloneTop] using L.cap_space_floor
  have hCutSide : max (max U.cap.standaloneTop U.cap.attachedTop) (max U.cap.capPad L.D.capCoarse) ≤ L.machine.side :=
    hCutSpace.trans ((Nat.le_mul_of_pos_left L.cap.space (by decide : 0 < 2)).trans
      ((L.cap.roomSideFloor_bounds U.cap L.D.capCoarse).2.2.trans L.cap_side_base))
  let grow := max (L.capWidth + 4 * L.D.capCoarse + W.expansion)
    (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse))
  have hGrow : 2 * grow + 6 * L.D.capCoarse + 1 ≤ L.machine.spatial.reserveGap := by
    simpa only [grow, hExpansion] using L.cap_look_reach
  have hReserveGrow : 6 * L.D.capCoarse + 1 + grow ≤ L.machine.spatial.reserveGap := by omega
  obtain ⟨Z, hMachine, hPorts, hHeld, hPair, hSrcHeld, hSrcBank, hSrcEvent, hSrcFar⟩ :=
    Y.emitWithActualEndpointGrid U.cap L.cap V.capGrid attached V.macroBank L.capFarEmit U.cap_standalone U.cap_attached
      V.geom (fun p hp => (V.geom p hp).nested) (fun p hp => ⟨.inr p, Finset.inr_mem_disjSum.mpr hp, rfl⟩)
      (by have h := V.card_le; omega) (U.cap_top.trans V.top_le) L.capCoarse_pos
      L.machine.sidePos L.cap_side hCutSide L.machine.sidePeriod L.cap_event_margin L.capPadding L.capPaddingPeriod
      L.cap_room_margin L.cap_far_margin (hCutSpace.trans (by have h := hBankSpace.trans hBankMacro; omega))
      (hBankSpace.trans hBankMacro) hMacroPhase (by have h := L.cap_bank_margin; omega)
      (by have h := L.cap_bank_margin; omega)
      (hReserveGrow.trans hReserveBank) hReserveGrow
      (fun j => ⟨(Int.ofNat_le.mpr (by simpa only [max_comm U.cap.attachedTop U.cap.standaloneTop] using hCut)).trans
          (hCapExtent j), (by exact_mod_cast hSpace : 2 * (L.cap.space : ℤ) ≤ (L.cap.ambientFloor U.cap L.D.capCoarse : ℤ)).trans
          (hCapExtent j)⟩)
      (fun j => (by exact_mod_cast hSpan.trans L.cap_ambient : 2 * (L.far : ℤ) + 2 * ((max U.cap.capPad L.far : ℕ) : ℤ) +
        (M : ℤ) ≤ (L.machine.ambient : ℤ)).trans (hWide j))
      (fun j => (by rw [hExpansion]; exact_mod_cast hNative.trans L.cap_ambient : 2 * (L.far : ℤ) + (B0 : ℤ) +
        2 * ((L.capWidth + 4 * L.D.capCoarse + W.expansion : ℕ) : ℤ) ≤ (L.machine.ambient : ℤ)).trans (hWide j))
  exact ⟨⟨Y, Z, hMachine, hPorts, hHeld, hPair, hSrcHeld, hSrcBank, hSrcEvent, hSrcFar⟩⟩

namespace CapEmission

variable {V} {T : UpperCapRecodingWindow S} {attached : Option (Fin (events V))}
  (E : V.CapEmission T attached)















end CapEmission







namespace StandaloneCap

variable {T : UpperCapRecodingWindow S} {E : V.CapEmission T none} (Z : V.StandaloneCap E)





end StandaloneCap

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_capEmission_p2mProof_406ba68080c1 := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_capEmission_p2mProof_406ba68080c1
