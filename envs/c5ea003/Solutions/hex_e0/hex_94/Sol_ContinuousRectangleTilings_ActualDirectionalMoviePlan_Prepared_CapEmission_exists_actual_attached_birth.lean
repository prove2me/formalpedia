-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission.exists_actual_attached_birth
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:34:07.580831+00:00
-- url     : https://prove2.me/submissions/28a26dc9-508d-462f-a59e-5b9a48d0c211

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_78.hex_4d.Def_RectangleTilingsActualCapCrossingGuards
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_7b.hex_4d.Def_RectangleTilingsActualDirectionalHeldSolvers
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_69.hex_28.Def_RectangleTilingsActualPriorOrdinaryAtlas
import Definitions.hex_b4.hex_de.Def_RectangleTilingsAttachedRawCapBankAtlas
import Definitions.hex_17.hex_c0.Def_RectangleTilingsPreparedOrdinaryBirth
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_57.hex_8b.Def_RectangleTilingsRealizedMovieRoomBank
import Definitions.hex_31.hex_d2.Def_RectangleTilingsRawCapOrdinaryAtlas
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_d0.hex_b8.Def_RectangleTilingsOrdinaryBankPhysicalAvoidance
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_f5.hex_e4.Def_RectangleTilingsForwardPrefixAtlases
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_a3.hex_3c.Def_RectangleTilingsCollectedOrdinaryBirthDriver
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_46.hex_69.Def_RectangleTilingsOrdinaryBirthAtlas
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Theorems.hex_62.hex_ea.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_actualOrdinaryBirth_with_externalBank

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









end ActualMachineGridBankScalars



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
















theorem ActualDirectionalMoviePlan.atlas_inventory_bound_with_rawCap
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
    (L : ActualDirectionalMoviePlan U R K B0) {native cap ordinary bank rawCap : ℕ}
    (hNative : native ≤ K) (hCap : cap ≤ (L.D.sizing R K).arrayCount K)
    (hOrdinary : ordinary ≤ ActualOutsideMovieScalars.eventSlots K * (2 * K))
    (hBank : bank ≤ 3 * (L.D.sizing R K).bankCount U.early K) (hRawCap : rawCap ≤ L.D.capPorts) :
    native + (cap + ordinary) + bank + rawCap ≤ L.stationCount := by
  rw [L.station_count, ← Nat.add_assoc native cap ordinary]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hNative hCap) hOrdinary) hBank) hRawCap).trans
    (Nat.le_add_right _ _)

end ContinuousRectangleTilings

end

/-! Build the finer ordinary atlas from the actual occupied addresses of
the common staged bank. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray LiteralCohortTags
open scoped Classical

theorem bank_side_period
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
    (L : ActualDirectionalMoviePlan U R K B0) :
    (M : ℕ) ∣ L.machine.spatial.bankSide := by
  have hMesh := L.ordinary.hMeshM.trans L.bank_period_ordinary
  have hWidth := ActualMachineGridBankScalars.choose_lane_width M L.bankMesh U.machine L.machine.collars L.rooms
    B0 L.machine.width L.machine.depth L.machine.exteriorFat L.machine.exteriorClearance
    L.machine.budget.numerics.sourceGuard L.machine.budget.numerics.ambientMinimum
  rw [← L.machine.spatial_eq] at hWidth
  rw [hWidth.2]
  exact hMesh.trans (dvd_mul_right _ _)

theorem exists_preparedPriorBankAtlas_three {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    minimum = (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose ∧
    ∀ (M : ℕ+) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
      {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
      {L : ActualDirectionalMoviePlan U R K B0},
    minimum = U.bankMinimum →
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
        U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {clearance size : ℕ}
      (V : L.Prepared W 0 clearance size) (physical : Finset (Site 3))
      (X : PriorBankStock V.localBank L.machine.spatial.slack
        (L.sourceStock U.bankMinimum (projectedLatticeBox A movie)) physical),
    let slots := ↥((Finset.univ : Finset L.BankKey).product (Finset.univ : Finset (Fin 3)))
    let addr (p : X.Key) : slots :=
      ⟨(X.address p, (X.parked p).normal), Finset.mem_product.mpr ⟨X.key_mem p, Finset.mem_univ _⟩⟩
    ∃ occupied : slots → Option (PeriodicMovieClip M movie),
      (∀ p : X.Key, occupied (addr p) = some (X.parked p)) ∧
      (∀ s Q, occupied s = some Q ↔ ∃ p : X.Key, s = addr p ∧ Q = X.parked p) ∧
      Finset.univ.biUnion (fun s => PreselectedTransverseLanes.occupiedFootprint (occupied s)) = physical ∧
      ∃ E : OrdinaryStationaryAtlas (deleteAxisPalette P movie) (projectedLatticeBox A movie) 0
        L.ordinary.mesh L.ordinary.chartFat (L.machine.spatial.bankSide + 2)
        (fun s => PreselectedTransverseLanes.occupiedFootprint (occupied s)) (fun s : slots => s.val.2),
        E.box = fun p => V.bank.box p.val := by
  let chooseBank := PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie
  let minimum := chooseBank.choose
  have make := chooseBank.choose_spec.2
  refine ⟨minimum, chooseBank.choose_spec.1, rfl, ?_⟩
  intro M hM U R K B0 L hMin ι _ A I B kind top S W clearance size V physical X
  have hSize (j : Fin 3) : (minimum : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j := by
    rw [hMin]
    exact (Int.ofNat_le.mpr (L.bank_minimum_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))).trans
      (V.ambient (movie.succAbove j))
  exact make M hM V.localBank _ _ physical X L.ordinary.mesh L.ordinary.chartFat
    (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
    L.bank_period_ordinary (fun j => Int.ModEq.refl 0) (by change minimum ≤ _; rw [hMin]; exact L.bank_minimum_side)
    (by change minimum ≤ _; rw [hMin]; exact L.bank_minimum_slack) L.bank_fat_margin ((Nat.succ_pos _).trans_le L.cap_bank_margin)
    (L.capSourceGap.trans_le L.cap_local_gap) L.bank_side_period hSize
    (by change minimum ≤ _; rw [hMin]; exact le_max_left _ _) (by change minimum ≤ _; rw [hMin]; exact le_max_left _ _) (fun p => (X.source p).rod)

end ContinuousRectangleTilings.ActualDirectionalMoviePlan

end

/-! The selected atlas recipes consume the exact stored arrays and their
certified placement in the common endpoint grid. -/

set_option autoImplicit false
set_option maxHeartbeats 14500000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray LiteralCohortTags
open scoped Classical

section

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {H : ActualDirectionalHeldSolvers P M movie U.scale}
  {L : ActualDirectionalMoviePlan U H.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}

theorem issuedChartOuterMargin :
    max L.ordinary.chartFat 1 ≤ L.machine.spatial.outerMargin := by
  have h := L.ordinary_inset
  unfold OrdinaryLateScalars.inset RectilinearNetworkSkeleton.gridPitch at h
  have hf := Int.natCast_pos.mpr (L.ordinaryFat_pos.trans_le L.ordinary.hChart)
  have ht : ((max L.ordinary.chartFat 1 : ℕ) : ℤ) = (L.ordinary.chartFat : ℤ) :=
    congrArg Nat.cast (max_eq_left (L.ordinaryFat_pos.trans_le L.ordinary.hChart))
  apply Int.ofNat_le.mp
  omega



theorem Prepared.capHeldAtlas_of_arrays (V : L.Prepared W phase clearance size)
    (tag : MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K))
    (held : ArrayBoundary P movie U.scale)
    (hHeld : ∀ p ∈ held.carriers,
      (arrayFootprint movie (held.atom p) U.scale).IsNestedIn (V.grid.room tag))
    (hPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) U.scale).SeparatedBy (arrayFootprint movie (held.atom q) U.scale)
        (L.cap.arrayGap : ℤ)) :
    let grow := max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh
    let actual (p : ↥held.carriers) := (arrayFootprint movie (held.atom p.val) U.scale).finsetCells
    ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) (projectedLatticeBox A movie)
      0 L.ordinary.mesh L.ordinary.chartFat L.storedWidth actual (fun _ => 0),
      Finset.univ.biUnion actual = held.footprintSupport ∧
      (∀ p, (atlas.box p).IsNestedIn V.grid.machine) ∧
      (∀ p t, t ≠ tag → ∀ δ : ℕ, δ + grow ≤ L.rooms.roomMarginNeed L.machine.arrayGap →
        (V.grid.room t).SeparatedBy (atlas.box p) (δ : ℤ)) ∧
      (∀ p (R : HalfOpenLatticeBox 3) (δ : ℕ),
        R.SeparatedBy (arrayFootprint movie (held.atom p.val) U.scale) ((δ + grow : ℕ) : ℤ) →
        R.SeparatedBy (atlas.box p) (δ : ℤ)) := by
  intro grow actual
  let mesh : ℕ+ := ⟨L.ordinary.mesh, L.ordinaryFat_pos.trans_le (L.ordinary.hChart.trans L.ordinary.hMeshChart)⟩
  let originalGrow := max H.capGap L.ordinary.mesh + L.ordinary.mesh
  have hGrow : originalGrow ≤ grow := Nat.add_le_add_right (max_le_max L.held_cap_gap le_rfl) _
  have hPair' (p : ArrayCarrier P) (hp : p ∈ held.carriers) (q : ArrayCarrier P)
      (hq : q ∈ held.carriers) (hne : p ≠ q) :
      (arrayFootprint movie (held.atom p) U.scale).SeparatedBy (arrayFootprint movie (held.atom q) U.scale)
        ((2 * originalGrow + 1 : ℕ) : ℤ) :=
    (hPair hp hq hne).lower_gap (Int.ofNat_le.mpr ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hGrow) 1).trans L.cap_held_spacing))
  obtain ⟨atlas, hMask, hMesh, hOther, hApart⟩ :=
    H.cap V.grid tag held mesh L.ordinary.chartFat L.ordinary.hMeshM L.ordinary.hMeshChart L.held_cap_depth
      (hGrow.trans L.held_cap_margin) (issuedChartOuterMargin (L := L)) hHeld hPair'
  have hWidth : U.scale * (M : ℕ) + 2 * originalGrow + 2 ≤ L.storedWidth :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hGrow) _) 2).trans L.held_cap_width
  refine ⟨atlas.weakenWidth hWidth, hMask, hMesh, ?_, ?_⟩
  · intro p t hne δ hδ
    exact hOther p t hne δ ((Nat.add_le_add_left hGrow _).trans hδ)
  · intro p R δ hs
    exact hApart p R δ (hs.lower_gap (Int.ofNat_le.mpr (Nat.add_le_add_left hGrow _)))

end

end ContinuousRectangleTilings.ActualDirectionalMoviePlan

end

/-! While the attached event is born, cap outlets are still at their
literal raw locations. Their positive shells and the empty fine slots
share one stationary registry. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray
open scoped Classical

variable {Q : Finset (Box 3)} {M : ℕ+} {movie : Fin 4} {α τ : Type}
  {base : HalfOpenLatticeBox 3} {phase : Site 3} {mesh fat width : ℕ}
  (clip : α → PeriodicMovieClip M movie) (normal : τ → Fin 3)





theorem rawCapBankOccupancy_union [Fintype α] [Fintype τ] :
    (Finset.univ : Finset (α ⊕ τ)).biUnion
      (fun p => PreselectedTransverseLanes.occupiedFootprint (rawCapBankOccupancy (τ := τ) clip p)) =
      Finset.univ.biUnion (fun p : α => (clip p).footprint.finsetCells) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | inl p => exact ⟨p, hp⟩
    | inr p => exact (Finset.notMem_empty _ hp).elim
  · rintro ⟨p, hp⟩
    exact ⟨Sum.inl p, hp⟩

end ContinuousRectangleTilings.LiteralCohortTags

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι α : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

theorem rawCapAtlas_avoids_fineBank
    (clip : α → PeriodicMovieClip M movie)
    (enclosure : α → HalfOpenLatticeBox 3)
    (hGrow : ∀ p j, (clip p).footprint.lower j - (enclosure p).lower j ≤ 4 * (L.ordinary.mesh : ℤ) ∧
      (enclosure p).upper j - (clip p).footprint.upper j ≤ 4 * (L.ordinary.mesh : ℤ))
    (hRaw : ∀ p j, (clip p).footprint.SeparatedBy (V.macroBank.box ((), j)) (1 + 4 * (L.ordinary.mesh : ℤ))) :
    ∀ p (q : L.BankKey × Fin 3), (enclosure p).SeparatedBy (V.bank.box q) 1 := by
  intro p q
  have hs : (enclosure p).SeparatedBy (V.macroBank.box ((), q.2)) 1 := by
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions
      (B := (clip p).footprint) (C := V.macroBank.box ((), q.2))
      (budgetB := 4 * (L.ordinary.mesh : ℤ)) (budgetC := 0) _ (hGrow p) (fun j => by simp)
    simpa only [add_zero] using hRaw p q.2
  exact (hs.symm.mono_endpoints (fun j => ⟨(V.bank_nested q j).1, (V.bank_nested q j).2.2⟩)).symm


theorem exists_attached_raw_bank_atlas
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (V : L.Prepared W 0 clearance size) [Fintype α]
    (hBank : (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose = U.bankMinimum)
    (clip : α → PeriodicMovieClip M movie) (helper : α → Fin 3)
    {ν : Type} (native : ν → HalfOpenLatticeBox 3) (nativeGap : ℤ) :
    let cutoff := (exists_rawCapOrdinaryAtlas_four hP movie).choose
    let base := projectedLatticeBox A movie
    let slots := ↥((Finset.univ : Finset L.BankKey).product (Finset.univ : Finset (Fin 3)))
    let occupied := rawCapBankOccupancy (τ := slots) clip
    cutoff ≤ (M : ℕ) →
    (∀ p, StationaryUnaryRod base (clip p) cutoff U.machine.rawBound cutoff) →
    (∀ p, 4 * (L.ordinary.mesh : ℤ) ≤ (clip p).footprint.lower (helper p) - base.lower (helper p) ∧
      4 * (L.ordinary.mesh : ℤ) ≤ base.upper (helper p) - (clip p).footprint.upper (helper p)) →
    (Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (1 + 8 * (L.ordinary.mesh : ℤ))) →
    (∀ q p, (native q).SeparatedBy (clip p).footprint (nativeGap + 4 * (L.ordinary.mesh : ℤ))) →
    (∀ p j, (clip p).footprint.SeparatedBy (V.macroBank.box ((), j)) (1 + 4 * (L.ordinary.mesh : ℤ))) →
    ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) base 0 L.ordinary.mesh L.ordinary.chartFat
        (L.machine.spatial.bankSide + 2) (fun p => PreselectedTransverseLanes.occupiedFootprint (occupied p))
        (Sum.elim (fun p => (clip p).normal) (fun s => s.val.2)),
      (∀ p, (clip p).footprint.IsNestedIn (atlas.box (.inl p))) ∧
      (∀ q : slots, atlas.box (.inr q) = V.bank.box q.val) ∧
      (∀ p j, (clip p).footprint.lower j - (atlas.box (.inl p)).lower j ≤ 4 * (L.ordinary.mesh : ℤ) ∧
        (atlas.box (.inl p)).upper j - (clip p).footprint.upper j ≤ 4 * (L.ordinary.mesh : ℤ)) ∧
      (∀ q p, (native q).SeparatedBy (atlas.box (.inl p)) nativeGap) ∧
      Finset.univ.biUnion (fun p => PreselectedTransverseLanes.occupiedFootprint (occupied p)) =
        Finset.univ.biUnion fun p => (clip p).footprint.finsetCells := by
  classical
  intro cutoff base slots occupied hCutoff hRod hHelp hPair hNative hMacro
  let emptyStock : PriorBankStock V.localBank L.machine.spatial.slack (L.sourceStock U.bankMinimum base) ∅ :=
    PriorBankStock.empty
  obtain ⟨minimum, _, hFixed, select⟩ := exists_preparedPriorBankAtlas_three hP movie
  obtain ⟨fixed, _, hOccupied, _, emptyFine, hFine⟩ :=
    select M hM (hFixed.trans hBank) V ∅ emptyStock
  have hNone (p : slots) : fixed p = none := by
    cases hp : fixed p with
    | none => rfl
    | some X => obtain ⟨empty, _⟩ := (hOccupied p X).mp hp; exact Empty.elim empty
  let emptyAtlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) base 0 L.ordinary.mesh L.ordinary.chartFat
      (L.machine.spatial.bankSide + 2) (fun _ : slots => ∅) (fun s => s.val.2) :=
    { emptyFine with
      contains := fun _ => Finset.empty_subset _
      tiling := fun p => by simpa only [hNone, PreselectedTransverseLanes.occupiedFootprint] using emptyFine.tiling p }
  have hRoom (j : Fin 3) : (U.machine.rawBound : ℤ) + 8 * (L.ordinary.mesh : ℤ) < base.upper j - base.lower j := by
    have hAvail := (Int.ofNat_le.mpr (L.raw_atlas_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))).trans
      (V.ambient (movie.succAbove j))
    push_cast at hAvail
    exact lt_of_lt_of_le (Int.lt_add_one_iff.mpr le_rfl) hAvail
  have hMesh : cutoff ≤ L.ordinary.mesh :=
    hCutoff.trans (Nat.le_of_dvd (L.ordinaryFat_pos.trans_le (L.ordinary.hChart.trans L.ordinary.hMeshChart))
      L.ordinary.hMeshM)
  have make := (exists_rawCapOrdinaryAtlas_four hP movie).choose_spec.2
  obtain ⟨cap, hNest, hGrow, hClear⟩ :=
    make M hM base L.ordinary.mesh L.ordinary.chartFat U.machine.rawBound cutoff cutoff clip helper native nativeGap
      hMesh L.ordinary.hMeshChart L.ordinary.hMeshM le_rfl le_rfl hRoom hRod hHelp hPair hNative
  let capAtlas := cap.weakenWidth (Nat.add_le_add_right L.raw_atlas_width 2)
  have hApart (p : α) (q : slots) : (capAtlas.box p).SeparatedBy (emptyAtlas.box q) 1 := by
    change (cap.box p).SeparatedBy (emptyFine.box q) 1
    rw [hFine]
    exact V.rawCapAtlas_avoids_fineBank clip cap.box hGrow hMacro p q.val
  let atlas := OrdinaryStationaryAtlas.with_rawCap clip (fun s : slots => s.val.2) capAtlas emptyAtlas hApart
  exact ⟨atlas, hNest, congrFun hFine, hGrow, hClear, rawCapBankOccupancy_union clip⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

/-! The cap clears every original event column and complete protected run,
and the ordinary array rooms are protected to their full collar depth. -/

set_option autoImplicit false
set_option maxHeartbeats 12500000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission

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
  {V : L.Prepared W phase clearance size} {T : UpperCapRecodingWindow S}
  {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event))





theorem clears_crossing (p : E.Key) (q : ι) (hq : q ∈ physicalMovieBandInventory I B movie T.crossing) :
    (E.source p).footprint.SeparatedBy (projectedLatticeBox (W.physicalBox q) movie) (L.cap.space : ℤ) := by
  have hWidth := L.lookWidth_space
  have hNonneg := Int.natCast_nonneg L.cap.space
  exact (E.output.clear_crossing_physical_inventory p q hq).lower_gap (le_min le_rfl (by omega))

theorem clears_attached_band
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hFace : T.window.upper = (S.band c).lower)
    (p : E.Key) (q : ι) (hq : q ∈ physicalMovieBandInventory I B movie (S.band c)) :
    (E.source p).footprint.SeparatedBy (projectedLatticeBox (W.physicalBox q) movie) (L.cap.space : ℤ) := by
  obtain ⟨hI, z, hz, hq⟩ := (mem_physicalMovieBandInventory I B movie (S.band c) q).mp hq
  apply E.clears_crossing
  exact (mem_physicalMovieBandInventory I B movie T.crossing q).mpr ⟨hI, z,
    ⟨by change T.window.upper ≤ z; rw [hFace]; exact hz.1, hz.2.trans_le (S.band_bounds c hc).2.2.1⟩, hq⟩

theorem clears_attached_run
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hFace : T.window.upper = (S.band c).lower)
    (p : E.Key) (r : ↥(W.eventAssignedRuns c)) :
    (E.source p).footprint.SeparatedBy (W.eventRunBase r.val) (L.cap.space : ℤ) := by
  let q := r.val.val
  have hAssign : S.assign r.val = c := (Finset.mem_filter.mp r.property).2
  have hI : q ∈ I := r.val.property.1
  have hP (j : Fin 4) : (B q).lower j < (B q).upper j :=
    sub_pos.mp ((Int.ofNat_lt.mpr U.early.minimum_pos).trans_le ((V.geom q hI).minimum_width j))
  change (E.source p).footprint.SeparatedBy (projectedLatticeBox (W.packet r.val).reserve movie) (L.cap.space : ℤ)
  rw [← W.physicalBox_eq_run]
  by_cases hTop : (B q).upper movie = A.upper movie
  · exact E.output.clear_cap_physical_inventory p q
      ((mem_physicalCapInventory I A B movie true q).mpr ⟨hI, hTop⟩)
  apply E.clears_attached_band c hc hFace p q
  apply (mem_physicalMovieBandInventory I B movie (S.band c) q).mpr
  let D := W.packet r.val
  have hLo : runBandLower A movie U.floor.bottom (S.band c) ≤ D.reserve.lower movie :=
    (congrArg (fun b => runBandLower A movie U.floor.bottom (S.band b)) hAssign).symm.le.trans D.geometry.in_band.1
  have hUp : D.reserve.upper movie = directionalRunWindowUpper A (B q) movie (S.band c) :=
    D.geometry.movie_window.2.trans (congrArg (fun b => directionalRunWindowUpper A (B q) movie (S.band b)) hAssign)
  have hLength : (0 : ℤ) < L.ScheduledLength := by
    apply Int.natCast_pos.mpr
    have hp := U.stage_pos
    unfold ScheduledLength
    omega
  have hBandStart : (S.band c).lower ≠ A.lower movie + (U.floor.bottom : ℤ) := by
    have hColl := T.after_collector
    have hLower := S.time.within.1
    have hOrder := T.window.ordered
    omega
  have hLow : (S.band c).lower ≤ (B q).lower movie := by
    rw [runBandLower, if_neg hBandStart] at hLo
    exact hLo.trans (D.geometry.contains_hole movie).1
  have hHigh : (B q).upper movie ≤ (S.band c).upper := by
    rw [directionalRunWindowUpper, if_neg hTop] at hUp
    exact (D.geometry.contains_hole movie).2.2.trans_eq hUp
  exact ⟨hI, (B q).lower movie, ⟨hLow, (hP movie).trans_le hHigh⟩, ⟨le_rfl, hP movie⟩⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission

end

/-! Compile the attached ordinary band with the literal cap arrays and
the original cap outlet footprints present throughout its birth. -/
set_option autoImplicit false
set_option maxHeartbeats 17500000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission

open ProjectedArray LiteralCohortTags ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {solver : ActualDirectionalHeldSolvers P M movie U.scale} {L : ActualDirectionalMoviePlan U solver.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {clearance size : ℕ}
  {V : L.Prepared W 0 clearance size} {T : UpperCapRecodingWindow S} {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event))

theorem exists_actual_attached_birth_p2mProof_f8e2cd05f66a (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hRegistry : (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose = U.registryMinimum)
    (hBank : (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose = U.bankMinimum)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hFace : T.window.upper = (S.band c).lower)
    (helper : E.Key → Fin 3)
    (hCutoff : (exists_rawCapOrdinaryAtlas_four hP movie).choose ≤ (M : ℕ))
    (hRod : ∀ p, StationaryUnaryRod (projectedLatticeBox A movie) (E.source p)
      (exists_rawCapOrdinaryAtlas_four hP movie).choose U.machine.rawBound (exists_rawCapOrdinaryAtlas_four hP movie).choose)
    (hHelp : ∀ p, 4 * (L.ordinary.mesh : ℤ) ≤ (E.source p).footprint.lower (helper p) - (projectedLatticeBox A movie).lower (helper p) ∧
      4 * (L.ordinary.mesh : ℤ) ≤ (projectedLatticeBox A movie).upper (helper p) - (E.source p).footprint.upper (helper p))
    (hPair : Pairwise fun p q => (E.source p).footprint.SeparatedBy (E.source q).footprint (1 + 8 * (L.ordinary.mesh : ℤ)))
    (hMacro : ∀ p j, (E.source p).footprint.SeparatedBy (V.macroBank.box ((), j)) (1 + 4 * (L.ordinary.mesh : ℤ)))
    (hHeldSpace : 1 + 4 * L.ordinary.mesh + (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) ≤ L.cap.space) :
    let base := projectedLatticeBox A movie
    let birthBand := S.band c
    let regular := regularPhysicalMovieBandInventory I B movie kind birthBand
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := birthBand.lower + birthBand.upper - ((B p).lower movie + (len p : ℤ))
    let run := ↥(W.eventAssignedRuns c)
    let slots := ForwardBankSlot (L := L)
    let stored := ↥E.initialArray.carriers
    let actual := fun p : stored => (arrayFootprint movie (E.initialArray.atom p.val) U.scale).finsetCells
    let capLanes := (Finset.univ : Finset E.Key).biUnion (fun p => (E.source p).footprint.finsetCells)
    ∃ boxes : (run ⊕ (stored ⊕ (E.Key ⊕ slots))) → HalfOpenLatticeBox 3,
    ∃ birth : ActualOrdinaryBirth P M movie base birthBand true V.grid.room event L.ordinary.mesh U.scale
      L.ordinary.arrayGap U.ordinaryWidth (4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2)
      L.D.ordinary.arrayBound (2 * L.D.ordinary.maxPorts) L.D.ordinary.reserve L.stationGuard L.D.ordinary.guard
      W.wrappedPhysical (E.initialArray.footprintSupport ∪ capLanes) boxes
      (parkedBandPorts regular birthBand.lower birthBand.width level len) (fun p => projectedLatticeBox (B p) movie),
    (∀ p (q : slots), (birth.sources.footprint p).SeparatedBy (V.bank.box q.val) (L.stationGuard : ℤ)) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (E.source q).footprint (L.stationGuard : ℤ)) ∧
    (∀ p (q : stored), (birth.sources.footprint p).SeparatedBy (arrayFootprint movie (E.initialArray.atom q.val) U.scale) (L.stationGuard : ℤ)) ∧
    (∀ p (q : run), (birth.sources.footprint p).SeparatedBy (W.eventRunBase q.val) (L.stationGuard : ℤ)) := by
  intro base birthBand regular len level run slots stored actual capLanes
  let near := L.ordinary.physicalNativeGap (L.machine.schedule.maxWidth K B0) L.stationWidth L.stationCount
  let grow := L.ordinary.registryGrowth U.registryMinimum L.runExpansion
  let native : (↥regular ⊕ run) → HalfOpenLatticeBox 3 :=
    Sum.elim (fun p => projectedLatticeBox (B p.val) movie) (fun p => W.eventRunBase p.val)
  let common := max near (1 + grow)
  have hRawClear (q : ↥regular ⊕ run) (p : E.Key) :
      (native q).SeparatedBy (E.source p).footprint ((common : ℤ) + 4 * (L.ordinary.mesh : ℤ)) := by
    have hCommon : common + 4 * L.ordinary.mesh ≤ L.cap.space := by
      dsimp only [common]
      rcases le_total near (1 + grow) with h | h
      · rw [max_eq_right h]
        exact L.cap_run_atlas_gap
      · rw [max_eq_left h]
        exact L.cap_native_gap
    have he : ((common : ℤ) + 4 * (L.ordinary.mesh : ℤ)) ≤ L.cap.space := by exact_mod_cast hCommon
    cases q with
    | inl q =>
      obtain ⟨hq, hn⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind birthBand q.val).mp q.property
      have h := E.clears_attached_band c hc hFace p q.val ((mem_physicalMovieBandInventory I B movie (S.band c) q.val).mpr hq)
      rw [W.physicalBox_eq_native q.val hn] at h
      exact (h.symm).lower_gap he
    | inr q => exact (E.clears_attached_run c hc hFace p q).symm.lower_gap he
  obtain ⟨bankAtlas, hRawNest, hFine, hGrow, hBankNative, hBankRead⟩ :=
    exists_attached_raw_bank_atlas hP hM V hBank E.source helper native (common : ℤ)
      hCutoff hRod hHelp hPair hRawClear hMacro
  obtain ⟨storedAtlas, hStoreRead, hStoreNest, _, hStoreAvoid⟩ :=
    V.capHeldAtlas_of_arrays (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)
      E.initialArray E.held E.heldPair
  have hStoreBank (p : stored) (q : E.Key ⊕ slots) : (storedAtlas.box p).SeparatedBy (bankAtlas.box q) 1 := by
    cases q with
    | inl q =>
      have hCap := E.sourceHeld q p.val p.property
      have hCap' : (E.source q).footprint.SeparatedBy (arrayFootprint movie (E.initialArray.atom p.val) U.scale)
          ((1 + 4 * L.ordinary.mesh + (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) : ℕ) : ℤ) :=
        hCap.lower_gap (Int.ofNat_le.mpr hHeldSpace)
      have h := hStoreAvoid p (E.source q).footprint (1 + 4 * L.ordinary.mesh) hCap'
      exact (HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := 4 * (L.ordinary.mesh : ℤ))
        (budgetC := 0) (E := bankAtlas.box (.inl q)) (F := storedAtlas.box p) (margin := 1)
        (by simpa using h) (hGrow q) (fun j => by simp)).symm
    | inr q =>
      rw [hFine]
      have h := W.bankFootprint_separated_machine V.bank (Finset.mem_product.mp q.property).1 (V.bank.box q.val)
        (fun j => ⟨le_rfl, (V.bank.nested q.val (Finset.mem_product.mp q.property).1 j).2.1, le_rfl⟩)
      have hPositive : 1 ≤ L.machine.spatial.bankGap := (Nat.le_add_left 1 _).trans L.cap_bank_gap
      exact (h.mono_endpoints (fun j => ⟨(hStoreNest p j).1, (hStoreNest p j).2.2⟩)).lower_gap
        (by exact_mod_cast hPositive)
  have hRunBank (p : run) (q : E.Key ⊕ slots) : (W.eventRunBase p.val).SeparatedBy (bankAtlas.box q) (1 + (grow : ℤ)) := by
    cases q with
    | inl q => exact (hBankNative (.inr p) q).lower_gap (by exact_mod_cast le_max_right near (1 + grow))
    | inr q =>
      have hRaw : W.eventRunBase p.val = projectedLatticeBox (W.physicalBox p.val.val) movie := by rw [W.physicalBox_eq_run]; rfl
      rw [hRaw, hFine]
      exact ((V.bank.clears_obstacles q.val (Finset.mem_product.mp q.property).1 (.inl p.val.val)
        (Finset.inl_mem_disjSum.mpr p.val.property.1)).symm).lower_gap
        (by exact_mod_cast (le_max_left _ _).trans L.registry_bank_gap)
  have hNativeBank (p : ι) (hp : p ∈ regular) (q : E.Key ⊕ slots) :
      (projectedLatticeBox (B p) movie).SeparatedBy (bankAtlas.box q) (near : ℤ) := by
    cases q with
    | inl q => exact (hBankNative (.inl ⟨p, hp⟩) q).lower_gap (Int.ofNat_le.mpr (le_max_left _ _))
    | inr q =>
      obtain ⟨hpI, hn⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind birthBand p).mp hp
      rw [hFine]
      have h := V.bank.clears_obstacles q.val (Finset.mem_product.mp q.property).1 (.inl p)
        (Finset.inl_mem_disjSum.mpr hpI.1)
      change (V.bank.box q.val).SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) _ at h
      rw [W.physicalBox_eq_native p hn] at h
      exact h.symm.lower_gap (Int.ofNat_le.mpr ((le_max_right _ _).trans L.registry_bank_gap))
  have hSlots : Fintype.card slots = 3 * (L.D.sizing solver.requests K).bankCount U.early K := by
    dsimp only [slots, ForwardBankSlot]
    rw [Fintype.card_coe]
    change ((Finset.univ : Finset L.BankKey) ×ˢ (Finset.univ : Finset (Fin 3))).card = _
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      (L.D.sizing solver.requests K).bankCount_exact U.early K, Nat.mul_comm]
  have hStoredCount : Fintype.card stored ≤ (L.D.sizing solver.requests K).arrayCount K := by
    dsimp only [stored]
    rw [Fintype.card_coe]
    exact E.output.array_count.trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
  have hRawCount : Fintype.card E.Key ≤ L.D.capPorts := by
    simp only [CapEmission.Key, Fintype.card_fin]
    exact E.output.ports.count_le
  have hCount : I.card + Fintype.card stored + Fintype.card (E.Key ⊕ slots) ≤ L.stationCount := by
    rw [Fintype.card_sum]
    have h := L.atlas_inventory_bound_with_rawCap V.card_le hStoredCount (Nat.zero_le _) hSlots.le hRawCount
    omega
  obtain ⟨boxes, birth, _, _, hBankClear, hStoredClear, hRunClear⟩ := V.exists_actualOrdinaryBirth_with_externalBank hP hM hRegistry
    c hc true event E.initialArray Finset.univ E.source actual (fun _ => 0) (rawCapBankOccupancy E.source)
    (Sum.elim (fun p => (E.source p).normal) (fun s : slots => s.val.2)) Sum.inl storedAtlas bankAtlas
    hStoreNest hStoreBank hRunBank hNativeBank hStoreRead hBankRead (fun _ _ => rfl) (Sum.inl_injective.injOn) hCount
  refine ⟨boxes, birth, fun p q => hFine q ▸ hBankClear p (.inr q), ?_, ?_, hRunClear⟩
  · exact fun p q => ((hBankClear p (.inl q)).symm.mono_endpoints (fun j => ⟨(hRawNest q j).1, (hRawNest q j).2.2⟩)).symm
  · intro p q
    have hNest : (arrayFootprint movie (E.initialArray.atom q.val) U.scale).IsNestedIn (storedAtlas.box q) := by
      apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
      · intro j
        apply sub_pos.mp
        rw [arrayFootprint_width]
        exact Int.natCast_pos.mpr (Nat.mul_pos U.scale_pos (deleteAxisBox movie (E.initialArray.atom q.val).tile.val j).pos)
      · exact storedAtlas.contains q
    exact ((hStoredClear p q).symm.mono_endpoints (fun j => ⟨(hNest j).1, (hNest j).2.2⟩)).symm

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission.exists_actual_attached_birth_p2mProof_f8e2cd05f66a := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission.exists_actual_attached_birth_p2mProof_f8e2cd05f66a
