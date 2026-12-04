-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMovieStartup.choose_actualPlan
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:27:08.860897+00:00
-- url     : https://prove2.me/submissions/c2409b8f-679a-4b41-b69a-8ca9d9f678ca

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
import Definitions.hex_b4.hex_c9.Def_RectangleTilingsActualCapEmitterCountWeakening
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_0e.hex_28.Def_RectangleTilingsWideCapBudget
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_db.hex_4f.Def_RectangleTilingsSelectedCapArrayStock
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_a3.hex_3c.Def_RectangleTilingsCollectedOrdinaryBirthDriver
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_eb.hex_cc.Def_RectangleTilingsCapWideEarlyCutoff
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_4c.hex_10.Def_RectangleTilingsActualRawCapLookahead
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_fc.hex_e9.Def_RectangleTilingsActualMachineStartupContracts
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_10.hex_ef.Thm_ContinuousRectangleTilings_ActualMovieMachinePlan_choose_with_selectedStages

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



/-- The lane interior uses the local parking gap. The larger projected
exterior separation affects placement of the boxes, and may be chosen
after their transverse widths. -/
theorem choose_lane_width (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    B.slack = max F.bankSlack F.laneGap ∧
      B.bankSide = (bankMesh : ℕ) *
        (max F.laneSide (E.rawBound + (M : ℕ) + 2 * max F.bankSlack F.laneGap) + 1) :=
  ⟨rfl, rfl⟩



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

theorem choose_ambient_bounds (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    F.ambient ≤ B.ambient ∧ centerAmbient ≤ B.ambient ∧
      (((M : ℕ) + 1) * width + depth + 2 * centerGuard) ≤ B.ambient ∧
      2 * B.reach + 4 * B.exteriorMesh + exteriorFat ≤ B.ambient ∧
      oldBound + 8 * B.exteriorMesh < B.ambient ∧ B.bound + 2 * B.grow < B.ambient ∧
      F.clearance ≤ B.clearance ∧ centerGuard ≤ B.clearance ∧
      exteriorClearance ≤ B.clearance ∧ 8 * B.exteriorMesh + 1 ≤ B.clearance := by
  intro B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩ <;>
    dsimp only [B, choose] <;> omega



end ActualMachineGridBankScalars



end ContinuousRectangleTilings

end

/-! Include a second cap compiler's count in the early room budget
without moving the actual outlets of the existing compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ScheduledMovieRealization



theorem ActualCapEmitterFarCompiler.weakenBounds
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {aperture pad : ℕ} {guard : ℤ}
    {capHeight : ℕ} {radius : ℤ} {scale capCount coarse arrayBound portBound arrayBound' portBound' arrayGap : ℕ}
    {space : ℤ} {far roomFloor : ℕ}
    (emit : ActualCapEmitterFarCompiler P M movie aperture pad guard capHeight radius scale capCount
      coarse arrayBound portBound arrayGap space far roomFloor)
    (hArrays : arrayBound ≤ arrayBound') (hPorts : portBound ≤ portBound') :
    ActualCapEmitterFarCompiler P M movie aperture pad guard capHeight radius scale capCount
      coarse arrayBound' portBound' arrayGap space far roomFloor := by
  intro ι κ ζ _ A I B kind bottom top length gap countBound maxWidth expansion a K S W T capWidth X
    regularGuard lookWidth lookReach Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
    base tag n e row col hCount hSide hRoom hTop hRead hOld hOldZero hBankZero hOuter hBase hOuterFar hSpan hCollarFar hClear
  obtain ⟨Z, hMachine, hPos, hHeld, hPair, hSeparation, hAvoid, hFar⟩ :=
    emit W T X Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
      hCount hSide hRoom hTop hRead hOld hOldZero hBankZero hOuter hBase hOuterFar hSpan hCollarFar hClear
  exact ⟨Z.weakenBounds hArrays hPorts, hMachine, hPos, hHeld, hPair, hSeparation, hAvoid, hFar⟩



end ContinuousRectangleTilings

end

/-! Capacities precede the ordinary mesh. The late spatial budget uses
only fixed counts and widths from the common outside plan. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray


















theorem CapWideLayout.choose_interface_bounds (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    let L := CapWideLayout.choose M cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor
    far ≤ L.coreWidth ∧
      2 * max cutoff L.pairGap + 2 * cutoff + (M : ℕ) +
        endpointAvoidanceWidth portCount M (L.pairGap + cutoff + (M : ℕ)) ≤ L.coreWidth ∧
      shoulderFloor ≤ L.collarMargin ∧
      3 * max (max L.pairGap space) cutoff + 4 * cutoff + 4 * (M : ℕ) ≤ L.collarMargin := by
  intro L
  exact ⟨le_max_left _ _, le_max_right _ _, le_max_left _ _,
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (le_max_left _ _)) _) _).trans
      (le_max_right _ _)⟩

theorem CapWideLayout.choose_array_pair (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    let L := CapWideLayout.choose M cutoff guard mesh space far capCount arrayCount portCount
      (max baseArrayGap space) shoulderFloor
    2 * L.reach + max space L.pairGap ≤ L.arrayGap := by
  intro L
  apply Nat.add_le_add_left
  exact max_le ((le_max_right _ _).trans (le_max_left _ _))
    ((Nat.le_succ _).trans (le_max_right _ _))

theorem CapWideLayout.choose_reach_bounds (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    let L := CapWideLayout.choose M cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor
    shoulderFloor ≤ L.pairGap ∧ 3 * far + 4 * (M : ℕ) ≤ L.reach := by
  intro L
  refine ⟨le_max_right _ _, ?_⟩
  let k := max (max (max L.pairGap space) cutoff) far
  have hk : far ≤ k := le_max_right _ _
  have hMargin : 3 * k + 4 * cutoff + 4 * (M : ℕ) ≤ L.collarMargin := le_max_right _ _
  exact (show 3 * far + 4 * (M : ℕ) ≤ 3 * k + 4 * cutoff + 4 * (M : ℕ) by omega).trans
    (hMargin.trans (Nat.le_add_right _ _))

end ContinuousRectangleTilings

end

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












theorem ActualDirectionalMovieStartup.choose_actualPlan_p2mProof_7ae2ecdda18c
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (U : ActualDirectionalMovieStartup P M movie) (R : ActualDirectionalPlanRequests) (K B0 : ℕ) :
    Nonempty (ActualDirectionalMoviePlan U R K B0) := by
  obtain ⟨E, ordinaryBound, hPhysical, hPeriod, hScale, hReserve, hCount, hMinimum, hAperture,
    hRadius, hCutoff, hNeed, hGuard, selectOrdinary⟩ := U.ordinary_counted K
  let capCount := 2 * K + 3 + (M : ℕ)
  obtain ⟨capCoarse, originalArrays, originalPorts, hCoarse, selectCap⟩ := U.cap_counted capCount
  let capArrays := max originalArrays (capArraySelectionBound M movie U.palette_period capCount)
  let capPorts := max originalPorts (capWidePortCount M capCount capArrays)
  let D : ActualDirectionalCountedSources M := ⟨E, ordinaryBound, capCoarse, capArrays, capPorts⟩
  let F := D.sizing R K
  let physicalBound := max B0 (U.scale * (M : ℕ))
  obtain ⟨tracks, exports, selectOwned⟩ := U.machine_owned (F.arrayCount K)
  let centerSources := F.collectorSourceCount U.early K exports
  obtain ⟨center, hSpine⟩ := U.machine_center physicalBound U.machine.rawBound (K + tracks) centerSources
  let guard := center.numerics.sourceGuard
  let runGuard := max U.sourceGuard R.runGuard
  let runBuffer := max 1 (max R.runBuffer (max U.sourceGuard guard))
  have hRunBuffer : 0 < runBuffer := Nat.zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨baseMinimum, compile⟩ := U.compile K B0 runGuard runBuffer hRunBuffer
  let reserveWidth := B0 + 2 * max U.early.padding (max baseMinimum R.basePadding) + (M : ℕ)
  let sourceSpace := max R.sourceSpace guard
  obtain ⟨collars, hCG, hCW, hCH, hCS, solveCollars⟩ := U.machine_collars physicalBound (K + tracks) centerSources tracks
  let trackSpace := max sourceSpace (max guard (max collars.sourceGap.toNat collars.roomGap))
  have hGuardSpace : guard ≤ trackSpace := (le_max_left _ _).trans (le_max_right _ _)
  have hZero : collars.roomGap ≤ trackSpace :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCollarSpace : collars.sourceGap ≤ (trackSpace : ℤ) := by
    have hh : collars.sourceGap.toNat ≤ trackSpace :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact by omega
  obtain ⟨arrayGap, arrayRoom, solveOwned⟩ := selectOwned trackSpace
  let capNativeCount := K + F.arrayCount K + R.extraCapNative
  let capPhysical := max reserveWidth (U.scale * (M : ℕ))
  obtain ⟨capNativeGuard, capSourceGap, _, _, _, _, selectCap⟩ :=
    selectCap capPhysical capNativeCount (F.bankCount U.early K)
  let stationCount := K + F.arrayCount K + ActualOutsideMovieScalars.eventSlots K * (2 * K) +
    3 * F.bankCount U.early K + capPorts + R.extraStationary
  let stationMinimum := max U.registryMinimum (max R.stationaryMinimum (max U.machine.exteriorMinimum
    (max (R.ordinaryHeldDepth E.arrayBound) R.capAtlasDepth)))
  let stationGuard := max R.stationaryGuard (max capSourceGap (max U.sourceGuard guard))
  let ordinaryArrayRequest := max arrayGap (max capNativeGuard (R.ordinaryHeldGap E.arrayBound))
  obtain ⟨ofat, oclear, hOF, hOC, selectOrdinary⟩ := selectOrdinary stationCount
  obtain ⟨Lo, solveOrdinary⟩ := selectOrdinary ordinaryArrayRequest stationMinimum stationGuard
  have hMeshPos : 0 < Lo.mesh := hOF.trans_le (Lo.hChart.trans Lo.hMeshChart)
  let bankMesh : ℕ+ := ⟨(R.bankMesh : ℕ) * Lo.mesh * capCoarse,
    Nat.mul_pos (Nat.mul_pos R.bankMesh.pos hMeshPos) hCoarse⟩
  have hBankOrdinary : Lo.mesh ∣ (bankMesh : ℕ) :=
    (dvd_mul_left Lo.mesh (R.bankMesh : ℕ)).trans (dvd_mul_right _ _)
  have hBankCap : capCoarse ∣ (bankMesh : ℕ) := dvd_mul_left _ _
  let localGap := max R.room.laneGap (max capSourceGap stationGuard)
  let localSlack := max R.room.bankSlack U.bankMinimum
  let earlyCutoff := capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet
  let laneSide := max (max R.room.laneSide earlyCutoff) (U.machine.rawBound + 8)
  let bankSide := (bankMesh : ℕ) * (max laneSide (U.machine.rawBound + (M : ℕ) +
    2 * max localSlack localGap) + 1)
  let capHeldGap := max R.capAtlasGap (max capNativeGuard Lo.arrayGap)
  let capHeldInset := max capHeldGap Lo.mesh + Lo.mesh
  let storedWidth := max R.stationaryWidth (max (Lo.mesh + 2) (U.scale * (M : ℕ) + 2 * capHeldInset + 2))
  let stationWidth := Lo.registryStationaryWidth U.registryMinimum reserveWidth storedWidth (bankSide + 2)
  let maxWidth := eventClusterWorkBound B0
    (U.early.padding + max 1 (F.portsPerCell U.early K) * U.early.slot) M R.work (3 * K)
  let nativeGap := Lo.physicalNativeGap maxWidth stationWidth stationCount
  let capGapRequest := max arrayGap (2 * capHeldInset + 1)
  let registryRunGap := 1 + Lo.registryGrowth U.registryMinimum reserveWidth
  let capSpaceRequest := max sourceSpace
    (max (max (max U.cap.attachedTop U.cap.standaloneTop) (max U.cap.capPad capCoarse))
      (max (nativeGap + capHeldInset + 2) (nativeGap + 4 * Lo.mesh)))
  let capAtlasRequest := max (registryRunGap + 4 * Lo.mesh) (1 + 4 * Lo.mesh + capHeldInset)
  obtain ⟨Lc, hCNativeEq, hCSourceEq, _, hCng, hCsg, hCroom, hCArr, hCnative, hCspaceCombined, hCsource, hCpad, hCpadPer,
    _, hCPark, hCParkFixed, selectFar⟩ := selectCap capGapRequest (max capSpaceRequest capAtlasRequest)
  have hCspace : capSpaceRequest ≤ Lc.space := (le_max_left _ _).trans hCspaceCombined
  let far := max U.cap.capPad (max R.far guard)
  have hCapFar : U.cap.capPad ≤ far := le_max_left _ _
  obtain ⟨farRoom, solveFar⟩ := selectFar far hCapFar
  obtain ⟨capWidth, capClear, capAmb, hCapWidth, _, _, solveNative⟩ :=
    U.cap_native U.early.minimum B0 reserveWidth capCoarse (Lc.space : ℤ) (Int.natCast_nonneg _)
  let recodingHeight := max 1 (F.portsPerCell U.early K) * U.early.slot
  obtain ⟨lookWidth, lookClear, lookAmb, hLookWidth, hLookSpace, _, _, solveLookahead⟩ :=
    U.cap_raw_lookahead U.cap Lc U.early.minimum B0 reserveWidth capCoarse capWidth maxWidth recodingHeight
      U.floor.bottom (U.floor.top + (M : ℕ))
  let lookReach := max (capWidth + 4 * capCoarse + reserveWidth)
    (max (B0 + 2 * lookWidth + (M : ℕ)) (reserveWidth + lookWidth + 4 * capCoarse))
  let wideCap := CapWideLayout.choose M U.cap.aperture U.cap.capGuard Lo.mesh Lc.space far capCount capArrays capPorts
    (max Lc.arrayGap Lc.space) (max earlyCutoff lookReach)
  let wideArrayRoom := footprintPackingWidth M U.scale wideCap.arrayGap capArrays
  let wideRoomMargin := 2 * wideCap.reach + max Lc.space wideCap.pairGap + 2 * Lc.eventPadding
  let wideReserve := 2 * wideCap.reach + 2 * Lc.space + 2 * lookReach + wideCap.pairGap
  let wideWall := wideCap.reach + Lc.space + far + 1
  let wideCrossClear := maxWidth + recodingHeight + U.floor.bottom + (U.floor.top + (M : ℕ))
  let wideClear := max (wideReserve + reserveWidth) wideCrossClear
  let wideAmbient := 2 * (wideCap.reach + lookReach) + B0 + reserveWidth + wideCap.spacing + 2 * Lc.space
  let capAmbient := Lc.ambientFloorWithFar U.cap capCoarse far B0 capWidth reserveWidth
  let ordinaryAmbient := Lo.registryAmbientWidth U.registryMinimum reserveWidth storedWidth (bankSide + 2) maxWidth stationCount
  let ordinaryClearance := Lo.registryPhysicalClearance U.registryMinimum reserveWidth storedWidth
    (bankSide + 2) maxWidth stationCount maxWidth U.floor.bottom (U.floor.top + (M : ℕ))
  let additionalGap := max R.topGap
    (max (Lc.eventMargin capCoarse) (U.cap.recodingHeight capPorts (F.portsPerCell U.early K)))
  let margin := max (max R.room.roomMargin wideRoomMargin) (max (Lc.eventMargin capCoarse) (max Lc.arrayGap (max Lo.arrayGap stationGuard)))
  let registryNeed := max registryRunGap (nativeGap + 2)
  let reserveLocal := max Lc.nativeGuard (max (2 * Lc.space) (max stationGuard registryNeed))
  let macroPad := 5 * (bankMesh : ℕ)
  let reservePolicy := max (2 * lookReach + 6 * capCoarse + 1 + 2 * macroPad)
    (max (6 * capCoarse + 1) reserveLocal)
  let reserveGap := max (max R.room.reserveGap wideReserve) reservePolicy
  let outer := max (max R.room.outerMargin wideWall) (max far (max (4 * capCoarse) (max Lc.nativeGuard Lo.inset.toNat)))
  let runClear := max (U.cap.separation + 2 * reserveWidth) (Lc.sourceGap + reserveWidth)
  let laneMargin := max (max R.room.laneMargin (wideCap.reach + 1)) (max (max U.bankMinimum (max U.cap.clearance U.machine.clearance))
    (max (4 * Lo.mesh + stationGuard) (4 * capCoarse + 1)))
  let room : ActualOutsideRoomFloors := {
    endpointSide := max (max R.room.endpointSide wideArrayRoom)
      (max (max farRoom (Lc.roomSideFloor U.cap capCoarse)) (Lo.roomWidth maxWidth stationWidth stationCount margin))
    machineSide := R.room.machineSide
    roomMargin := margin
    laneSide := laneSide
    laneGap := localGap
    laneMargin := laneMargin + macroPad
    outerMargin := outer
    reserveGap := reserveGap
    ambient := max (max (max (max R.room.ambient wideAmbient) U.bankMinimum) (U.machine.rawBound + 8 * Lo.mesh + 1)) (max (max capAmbient (max capAmb lookAmb)) ordinaryAmbient)
    clearance := max (max (max R.room.clearance wideClear) runClear) (max (max (max capClear lookClear) ordinaryClearance) (max Lc.nativeGuard stationGuard))
    bankSlack := localSlack }
  obtain ⟨machine, _, _, hGap, _, hBudgetGuard, hBudgetSpine⟩ :=
    ActualMovieMachinePlan.choose_with_selectedStages bankMesh U.early U.machine F room K B0 U.scale U.cutoff
      U.capMinimum U.workingScale baseMinimum sourceSpace additionalGap U.kAxis U.oldFat U.oldClear
      U.stage_pos U.stage_period tracks exports U.machine_faces U.machine_exterior center collars hCG hCW hCH hCS
      solveCollars trackSpace arrayGap arrayRoom (le_max_left _ _) hGuardSpace hCollarSpace hZero solveOwned
  have hWidthEq : machine.schedule.maxWidth K B0 = maxWidth := by
    unfold RealizedMovieSizing.maxWidth RealizedMovieSizing.collar
    rw [← machine.scheduleSources, machine.scheduleWork]
    rfl
  have hRecodingEq : machine.schedule.collar K = recodingHeight := by
    unfold RealizedMovieSizing.collar
    rw [← machine.scheduleSources]
  have hExpansionEq : machine.schedule.expansion B0 = reserveWidth := by
    unfold RealizedMovieSizing.expansion
    rw [machine.schedulePadding]
    rfl
  have hRoomMargin : room.roomMarginNeed machine.arrayGap = margin := by
    unfold ActualOutsideRoomFloors.roomMarginNeed
    rw [hGap]
    exact max_eq_left (((le_max_left _ _).trans hCArr).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hOut : outer ≤ machine.spatial.outerMargin := by
    rw [machine.spatial_eq]
    exact le_max_left _ _
  have hRoomSide : room.endpointSide ≤ machine.side :=
    (le_max_left _ _).trans machine.sideLarge
  have hRoomFloors := ActualMachineGridBankScalars.choose_ambient_bounds M bankMesh U.machine machine.collars room
    B0 machine.width machine.depth machine.exteriorFat machine.exteriorClearance machine.budget.numerics.sourceGuard
    machine.budget.numerics.ambientMinimum
  rw [← machine.spatial_eq] at hRoomFloors
  have hRoomAmbient := hRoomFloors.1.trans machine.ambientGeometry
  have hRoomClear := hRoomFloors.2.2.2.2.2.2.1.trans machine.scheduleClearance
  have hInset : Lo.inset ≤ (machine.spatial.outerMargin : ℤ) := by
    have h : Lo.inset.toNat ≤ machine.spatial.outerMargin :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hOut)))
    have h' := Int.ofNat_le.mpr h
    omega
  have hBankWidth := ActualMachineGridBankScalars.choose_lane_width M bankMesh U.machine machine.collars room B0
    machine.width machine.depth machine.exteriorFat machine.exteriorClearance machine.budget.numerics.sourceGuard
    machine.budget.numerics.ambientMinimum
  have hBankBounds := ActualMachineGridBankScalars.choose_bank_bounds M bankMesh U.machine machine.collars room B0
    machine.width machine.depth machine.exteriorFat machine.exteriorClearance machine.budget.numerics.sourceGuard
    machine.budget.numerics.ambientMinimum
  rw [← machine.spatial_eq] at hBankWidth hBankBounds
  have hBankWidth' : machine.spatial.bankSide = bankSide := hBankWidth.2
  have hRawCapWidth : U.machine.rawBound + 8 * Lo.mesh ≤ bankSide := by
    have hMeshBank : Lo.mesh ≤ (bankMesh : ℕ) := Nat.le_of_dvd bankMesh.pos hBankOrdinary
    have hLaneSide : U.machine.rawBound + 8 ≤ laneSide := le_max_right _ _
    have hIn : U.machine.rawBound + 8 ≤ max laneSide
        (U.machine.rawBound + (M : ℕ) + 2 * max localSlack localGap) + 1 :=
      hLaneSide.trans ((le_max_left _ _).trans (Nat.le_succ _))
    calc
      U.machine.rawBound + 8 * Lo.mesh ≤ Lo.mesh * (U.machine.rawBound + 8) := by
        rw [Nat.mul_add, Nat.mul_comm Lo.mesh 8]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hMeshPos) _
      _ ≤ bankSide := Nat.mul_le_mul hMeshBank hIn
  have hReservePolicy : reservePolicy ≤ machine.spatial.reserveGap := by
    rw [machine.spatial_eq]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hReserveLocal : reserveLocal ≤ machine.spatial.reserveGap :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hReservePolicy)
  have hRegistryNeed : registryNeed ≤ machine.spatial.reserveGap :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hReserveLocal))
  have hRegistryGap : nativeGap + 2 ≤ machine.spatial.reserveGap := (le_max_right _ _).trans hRegistryNeed
  have hFullRegistryGap : max registryRunGap nativeGap ≤ machine.spatial.reserveGap :=
    (max_le_max le_rfl (Nat.le_add_right _ _)).trans hRegistryNeed
  have hRegistryClearance : ordinaryClearance ≤ machine.schedule.clearanceFloor :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hRoomClear))
  have hRegistryAmbient : ordinaryAmbient ≤ machine.schedule.sizeFloor :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hRoomAmbient.trans machine.scheduleAmbient))
  have hLocalGap : localGap ≤ machine.spatial.bankGap := by
    rw [machine.spatial_eq]
    exact le_max_left _ _
  have hMinSlack : U.bankMinimum ≤ machine.spatial.slack :=
    by rw [hBankWidth.1]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hSlackSize : machine.spatial.slack ≤ machine.spatial.bankSide :=
    (by omega : machine.spatial.slack ≤ U.machine.rawBound + (M : ℕ) + 2 * machine.spatial.slack).trans hBankBounds.2.2.1
  have hChartMesh : Lo.chartFat ≤ Lo.mesh := Lo.hMeshChart
  have hChartMargin : Lo.chartFat ≤ machine.spatial.bankMargin := by
    rw [machine.spatial_eq]
    have hLane : 4 * Lo.mesh + stationGuard ≤ laneMargin :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (hChartMesh.trans (by omega : Lo.mesh ≤ 4 * Lo.mesh + stationGuard)).trans
      (hLane.trans ((Nat.le_add_right _ _).trans (le_max_left _ _)))
  have hStockMargin : max U.bankMinimum (max U.cap.clearance U.machine.clearance) ≤ machine.spatial.bankMargin := by
    rw [machine.spatial_eq]
    have hLane : max U.bankMinimum (max U.cap.clearance U.machine.clearance) ≤ laneMargin :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact hLane.trans ((Nat.le_add_right _ _).trans (le_max_left _ _))
  have hMacroMargin : 4 * capCoarse + 1 + macroPad ≤ machine.spatial.bankMargin := by
    rw [machine.spatial_eq]
    have hLane : 4 * capCoarse + 1 ≤ laneMargin :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (Nat.add_le_add_right hLane _).trans (le_max_left _ _)
  have hWideRoom : wideRoomMargin ≤ room.roomMarginNeed machine.arrayGap := by
    rw [hRoomMargin]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hWideReserve : wideReserve ≤ machine.spatial.reserveGap := by
    rw [machine.spatial_eq]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hWideWall : wideWall ≤ machine.spatial.outerMargin :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hOut)
  have hWideClear : wideClear ≤ machine.schedule.clearanceFloor :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hRoomClear))
  have hWideAmbient : wideAmbient ≤ machine.ambient :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans hRoomAmbient)))
  have hWideInterfaces := CapWideLayout.choose_interface_bounds M U.cap.aperture U.cap.capGuard Lo.mesh Lc.space far
    capCount capArrays capPorts (max Lc.arrayGap Lc.space) (max earlyCutoff lookReach)
  have hWideReach := CapWideLayout.choose_reach_bounds M U.cap.aperture U.cap.capGuard Lo.mesh Lc.space far
    capCount capArrays capPorts (max Lc.arrayGap Lc.space) (max earlyCutoff lookReach)
  exact ⟨{
    D := D
    ordinaryPhysical := hPhysical
    ordinaryPeriod := hPeriod
    ordinaryScale := hScale
    ordinaryReserve := hReserve
    ordinaryCount := hCount
    ordinaryMinimum := hMinimum
    ordinaryAperture := hAperture
    ordinaryRadius := hRadius
    ordinaryCutoff := hCutoff
    ordinaryNeed := hNeed
    ordinaryGuard := hGuard
    capCoarse_pos := hCoarse
    cap_array_budget := le_max_right _ _
    cap_port_budget := le_max_right _ _
    runGuard := runGuard
    runBuffer := runBuffer
    runBuffer_pos := hRunBuffer
    baseMinimum := baseMinimum
    runExpansion := reserveWidth
    stationCount := stationCount
    stationWidth := stationWidth
    stationMinimum := stationMinimum
    stationGuard := stationGuard
    sourceSpace := sourceSpace
    additionalGap := additionalGap
    machineArrayGap := arrayGap
    cap := Lc
    capNativeGuard := hCng
    capSourceGap := hCsg
    capPositiveRoom := hCroom
    capArrayGap := (le_max_left _ _).trans hCArr
    capNativeGap := hCnative
    capSpace := (le_max_left _ _).trans hCspace
    capGapSpace := hCsource
    capPadding := hCpad
    capPaddingPeriod := hCpadPer
    capWidth := capWidth
    capWidthPeriod := hCapWidth
    capClearance := capClear
    capAmbient := capAmb
    lookWidth := lookWidth
    lookWidth_period := hLookWidth
    lookWidth_space := hLookSpace
    lookReach := lookReach
    lookReach_eq := rfl
    lookClearance := lookClear
    lookAmbient := lookAmb
    capNative := solveNative
    far := far
    farCap := hCapFar
    wideCap := wideCap
    capFarRoom := farRoom
    capFarEmit := solveFar.weakenBounds (le_max_left _ _) (le_max_left _ _)
    capPark := hCPark
    capParkFixed := hCParkFixed
    ordinaryFat := ofat
    ordinaryClear := oclear
    ordinaryFat_pos := hOF
    ordinaryClear_pos := hOC
    ordinaryArrayRequest := ordinaryArrayRequest
    ordinary := Lo
    wideCap_eq := rfl
    ordinaryCompile := solveOrdinary
    rooms := room
    bankMesh := bankMesh
    bank_period_ordinary := hBankOrdinary
    bank_period_cap := hBankCap
    storedWidth := storedWidth
    capHeldGap := capHeldGap
    cap_held_spacing := (le_max_right _ _).trans hCArr
    machine := machine
    lookahead := by rw [hWidthEq, hRecodingEq]; exact solveLookahead
    look_clearance := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans hRoomClear)))
    look_ambient := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (hRoomAmbient.trans machine.scheduleAmbient))))
    cap_look_reach := (Nat.le_add_right _ _).trans ((le_max_left _ _).trans hReservePolicy)
    cap_held_atlas_gap := (le_max_right _ _).trans ((le_max_right _ _).trans hCspaceCombined)
    cap_run_atlas_gap := (le_max_left _ _).trans ((le_max_right _ _).trans hCspaceCombined)
    cap_native_gap := by
      rw [hWidthEq]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hCspace))
    bank_local_gap := hLocalGap
    park_slack := hBankBounds.2.2.2.1
    park_width := hBankBounds.2.2.1
    raw_atlas_width := hBankWidth'.symm ▸ hRawCapWidth
    raw_atlas_ambient := (le_max_right _ _).trans ((le_max_left _ _).trans hRoomAmbient)
    station_count := rfl
    station_width := by rw [hBankWidth']
    station_mesh := (le_max_left _ _).trans Lo.hMeshStationary
    held_ordinary_gap := (le_max_right _ _).trans ((le_max_right _ _).trans Lo.hRequestedGap)
    held_ordinary_depth := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans Lo.hMeshStationary)))
    held_cap_gap := le_max_left _ _
    held_cap_depth := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans Lo.hMeshStationary)))
    held_ordinary_width := (le_max_left _ _).trans (le_max_right _ _)
    held_cap_width := (le_max_right _ _).trans (le_max_right _ _)
    held_cap_margin := by
      rw [hRoomMargin]
      exact (by omega : capHeldInset ≤ 2 * capHeldInset + 1).trans
        ((le_max_right _ _).trans (hCArr.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    bank_minimum_slack := hMinSlack
    bank_minimum_side := hMinSlack.trans hSlackSize
    bank_minimum_ambient := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hRoomAmbient))
    bank_fat_margin := hChartMargin
    ordinary_cap_source_gap := by rw [hCSourceEq]; exact (le_max_left _ _).trans (le_max_right _ _)
    machine_gap := hGap
    machine_spine := hBudgetSpine.trans_le hSpine
    guard_buffer := hBudgetGuard.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    early_guard_buffer := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    early_guard_station := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    guard_far := hBudgetGuard.trans_le ((le_max_right _ _).trans (le_max_right _ _))
    guard_stock := hBudgetGuard.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    expansion_eq := hExpansionEq
    cap_event_gap := (le_max_left _ _).trans ((le_max_right _ _).trans machine.scheduleGap)
    cap_time_gap := (le_max_right _ _).trans ((le_max_right _ _).trans machine.scheduleGap)
    cap_array_room := (le_max_right _ _).trans ((le_max_left _ _).trans hRoomSide)
    wide_cap_room_margin :=
      (show 2 * wideCap.reach + Lc.space ≤ wideRoomMargin from by
        have hs : Lc.space ≤ max Lc.space wideCap.pairGap := le_max_left _ _
        dsimp only [wideRoomMargin]
        omega).trans hWideRoom
    wide_cap_reserve := (show 2 * wideCap.reach + 2 * Lc.space ≤ wideReserve from by
      dsimp only [wideReserve]; omega).trans hWideReserve
    wide_cap_wall := (Nat.le_succ _).trans hWideWall
    wide_cap_clearance := (show 2 * wideCap.reach + 2 * Lc.space + reserveWidth ≤ wideReserve + reserveWidth from by
      dsimp only [wideReserve]; omega).trans ((le_max_left _ _).trans hWideClear)
    wide_cap_ambient := (show wideCap.spacing + 2 * wideCap.reach + 2 * Lc.space ≤ wideAmbient from by
      dsimp only [wideAmbient]; omega).trans hWideAmbient
    wide_cap_room_margin_full := hWideRoom
    wide_cap_reserve_full := hWideReserve
    wide_cap_wall_full := hWideWall
    wide_cap_clearance_full := (le_max_left _ _).trans hWideClear
    wide_cap_crossing_clearance := by
      rw [hWidthEq, hRecodingEq]
      exact (le_max_right _ _).trans hWideClear
    wide_cap_ambient_full := hWideAmbient
    wide_cap_bank_margin := by
      rw [machine.spatial_eq]
      exact (le_max_right _ _).trans ((le_max_left _ _).trans ((Nat.le_add_right _ _).trans (le_max_left _ _)))
    wide_cap_bank_gap := by
      have hs : max Lc.space wideCap.pairGap ≤ Lc.space + wideCap.pairGap :=
        max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      exact (show 2 * wideCap.reach + max Lc.space wideCap.pairGap + lookReach ≤ wideReserve from by
        dsimp only [wideReserve]; omega).trans (hWideReserve.trans hBankBounds.2.2.2.2.1)
    wide_cap_lane_side := (le_max_right _ _).trans (le_max_left _ _)
    wide_cap_shoulder := hWideInterfaces.2.2.1
    wide_cap_core_pad := hCapFar.trans hWideInterfaces.1
    wide_cap_core_window := hWideInterfaces.2.1
    wide_cap_collar_stock := hWideInterfaces.2.2.2
    wide_cap_array_pair := CapWideLayout.choose_array_pair M U.cap.aperture U.cap.capGuard Lo.mesh Lc.space far
      capCount capArrays capPorts Lc.arrayGap (max earlyCutoff lookReach)
    wide_cap_pair_legacy := (le_max_right _ _).trans hWideReach.1
    wide_cap_far_reach := hWideReach.2
    cap_side := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hRoomSide))
    cap_side_base := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hRoomSide))
    ordinary_side := by
      rw [hWidthEq, hRoomMargin]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hRoomSide)
    ordinary_array_native_gap := by
      rw [hCNativeEq]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans Lo.hRequestedGap)
    ordinary_cap_array_gap := by
      have hLo : Lo.arrayGap ≤ capHeldGap := (le_max_right _ _).trans (le_max_right _ _)
      exact hLo.trans ((le_max_left _ _).trans ((Nat.le_add_right _ _).trans
        ((by omega : capHeldInset ≤ 2 * capHeldInset + 1).trans ((le_max_right _ _).trans hCArr))))
    ordinary_room_gap := hGap.trans_le ((le_max_left _ _).trans Lo.hRequestedGap)
    ordinary_inset := hInset
    cap_room_margin := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hOut))
    cap_far_margin := (le_max_left _ _).trans ((le_max_right _ _).trans hOut)
    cap_ambient := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hRoomAmbient))
    cap_event_margin := hRoomMargin.symm ▸ (le_max_left _ _).trans (le_max_right _ _)
    cap_bank_margin := (Nat.le_add_right _ _).trans hMacroMargin
    cap_macro_margin := hMacroMargin
    cap_macro_gap := by
      have hr : 6 * capCoarse + 1 + lookReach + 2 * macroPad ≤
          2 * lookReach + 6 * capCoarse + 1 + 2 * macroPad := by omega
      exact hr.trans ((le_max_left _ _).trans (hReservePolicy.trans hBankBounds.2.2.2.2.1))
    cap_macro_raw_clear := by
      have hm := Nat.le_of_dvd bankMesh.pos hBankOrdinary
      have hb := bankMesh.pos
      omega
    cap_space_floor := (le_max_left _ _).trans ((le_max_right _ _).trans hCspace)
    cap_native_wall := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hOut)))
    cap_native_reserve := (le_max_left _ _).trans hReserveLocal
    cap_run_pair_clear := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hRoomClear))
    cap_run_native_clear := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hRoomClear))
    cap_native_clear := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRoomClear))
    cap_clear_bank := (le_max_left _ _).trans ((le_max_right _ _).trans hStockMargin)
    bank_stock_margin := hStockMargin
    physicalB0 := by dsimp only [reserveWidth]; omega
    cap_space_reserve := (le_max_left _ _).trans ((le_max_right _ _).trans hReserveLocal)
    cap_local_gap := by
      rw [hCSourceEq]
      exact (le_max_left _ _).trans (le_max_right _ _)
    cap_bank_gap := (le_max_left _ _).trans ((le_max_right _ _).trans (hReservePolicy.trans hBankBounds.2.2.2.2.1))
    cap_placement_gap := hRoomMargin.symm ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    native_clearance := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans hRoomClear)))
    native_ambient := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (hRoomAmbient.trans machine.scheduleAmbient))))
    ordinary_clearance := by
      rw [hWidthEq]
      apply le_trans _ hRegistryClearance
      exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    ordinary_ambient := by
      rw [hWidthEq]
      apply le_trans _ hRegistryAmbient
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    registry_clearance := by rwa [hBankWidth', hWidthEq]
    registry_ambient := by rwa [hBankWidth', hWidthEq]
    registry_reserve_gap := by rw [hWidthEq]; exact hFullRegistryGap
    registry_bank_gap := by
      rw [hWidthEq]
      exact hFullRegistryGap.trans hBankBounds.2.2.2.2.1
    registry_gap := by rwa [hWidthEq]
    bootstrap_compile := compile }⟩





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMovieStartup.choose_actualPlan_p2mProof_7ae2ecdda18c := @ContinuousRectangleTilings.ActualDirectionalMovieStartup.choose_actualPlan_p2mProof_7ae2ecdda18c
