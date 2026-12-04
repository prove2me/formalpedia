-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_literalOrdinaryParking
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:34:27.832559+00:00
-- url     : https://prove2.me/submissions/28d2544e-3f83-4ed2-9c3b-114ebce30ef9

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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_36.hex_7e.Def_RectangleTilingsOutsideCellParkingMask
import Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_f7.hex_e9.Def_RectangleTilingsCompleteInwardOrdinaryCell
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_e8.hex_6c.Def_RectangleTilingsPositiveOrdinaryBankRegistry
import Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
import Definitions.hex_3c.hex_c7.Def_RectangleTilingsActualOrdinaryMixedSourceGeometry
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_d0.hex_b8.Def_RectangleTilingsOrdinaryBankPhysicalAvoidance
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_b1.hex_c2.Def_RectangleTilingsUnifiedOutsideStock
import Definitions.hex_30.hex_88.Def_RectangleTilingsPreparedOrdinarySourceBatch
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_e1.hex_0a.Def_RectangleTilingsPreparedForwardOrdinary
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_4b.hex_45.Def_RectangleTilingsExtendLocalParking
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
import Definitions.hex_2c.hex_8c.Def_RectangleTilingsActualScheduledParkingConnectors
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_85.hex_a1.Def_RectangleTilingsActualInwardOrdinaryCellShape
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Theorems.hex_51.hex_5b.Thm_ContinuousRectangleTilings_ProjectedArray_LiteralMoviePorts_OrientedUnaryParkingPlan_positive_withBankRecodingRegistry

/-! Read the exact normal intervals of movie clips into the phase processor. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings



namespace PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}













theorem normalLength_dvd (C : PeriodicMovieClip M movie) : (M : ℕ) ∣ C.normalLength := by
  apply Int.natCast_dvd_natCast.mp
  rw [C.normalLength_cast]
  exact C.periodic





end PeriodicMovieClip
end ContinuousRectangleTilings

end

/-! One simultaneous lane choice is reused by every chronological
batch. No previously parked lane is moved when a later batch is born. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







namespace FixedRunParking

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}











theorem parked_width (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ι) (j : Fin 3) :
    (R.parked p).footprint.upper j - (R.parked p).footprint.lower j =
      (source p).footprint.upper j - (source p).footprint.lower j := by
  change R.shift p j + (source p).footprint.upper j - (R.shift p j + (source p).footprint.lower j) = _
  ring





end FixedRunParking
end ContinuousRectangleTilings

end

/-! A gap between two exact source ports at the same movie face is a
genuine projected gap. A positive periodic support is at least one period. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
  {U : Finset (Site 4)}



theorem one_period_le_normalLength
    (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (M : ℕ) ≤ (S.asPeriodicMovieClip p).normalLength := by
  let C := S.asPeriodicMovieClip p
  have hPos : 0 < (C.normalLength : ℤ) := by
    rw [C.normalLength_cast]
    change (0 : ℤ) < (S.box p).upper (movie.succAbove (S.clipNormal p)) -
      (S.box p).lower (movie.succAbove (S.clipNormal p))
    rw [S.clipNormal_eq]
    exact sub_pos.mpr (S.normal_pos p)
  exact Nat.le_of_dvd (Int.natCast_pos.mp hPos) C.normalLength_dvd

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! The parking hypotheses follow from the unchanged exposed machine
ports and the actual margins of their shared room. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ}
  {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper countBound forward U)



theorem orientedParkingClip_normal_lower (p : Fin T.count) :
    (M : ℤ) ≤ (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal -
      (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal := by
  have h := Int.ofNat_le.mpr (T.one_period_le_normalLength p)
  change (M : ℤ) ≤ ((T.asPeriodicMovieClip p).normalLength : ℤ) at h
  rw [PeriodicMovieClip.normalLength_cast] at h
  exact h





end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Read the collector's true geometry from the fixed lane envelopes and
the original normal intervals of the completed outside batches. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







namespace PreselectedTransverseLanes

variable {ι κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)

theorem source_boxes_separated {x y : ι × Fin 3} (hx : x.1 ∈ I) (hy : y.1 ∈ I)
    (hxy : x ≠ y) {B C : HalfOpenLatticeBox 3}
    (hB : B.IsNestedIn (L.box x)) (hC : C.IsNestedIn (L.box y)) :
    B.SeparatedBy C (gap : ℤ) := by
  apply (((L.separated (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)
    (Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩) hxy).mono_endpoints
      (fun j => ⟨(hB j).1, (hB j).2.2⟩)).symm.mono_endpoints
      (fun j => ⟨(hC j).1, (hC j).2.2⟩)).symm



end PreselectedTransverseLanes

namespace ProjectedArray.OutsideCellBatch

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
    {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
    {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
    {side gap margin ports : ℕ} {P : Finset (Box 4)}
    {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
    {address : Fin C.count × Fin ports ↪ τ}
    {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
    (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))





end ProjectedArray.OutsideCellBatch

end ContinuousRectangleTilings

end

/-! Previously chosen holding rooms stay clear of later literal obstacles. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

variable {κ : Type} {M : ℕ+} {events : ℕ}
  {base : HalfOpenLatticeBox 3} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
  {side width depth margin outerMargin guard : ℕ}
  (G : SharedMovieEndpointGrid M events base J obs side width depth margin outerMargin guard)

theorem nested_room_avoids_original {R : HalfOpenLatticeBox 3} {t : MovieEndpointTag M events}
    (hR : R.IsNestedIn (G.room t)) (p : κ) (hp : p ∈ J) :
    R.SeparatedBy (obs p) (guard : ℤ) := by
  obtain ⟨j, h | h⟩ := G.originalAvoid p hp
  · exact ⟨j, Or.inl (by have a := (hR j).2.2; have b := (G.roomNested t j).2.2; omega)⟩
  · exact ⟨j, Or.inr (by have a := (hR j).1; have b := (G.roomNested t j).1; omega)⟩

theorem nested_rooms_separated {R S : HalfOpenLatticeBox 3} {t u : MovieEndpointTag M events}
    (hR : R.IsNestedIn (G.room t)) (hS : S.IsNestedIn (G.room u)) (h : t ≠ u) :
    R.SeparatedBy S (margin : ℤ) := by
  obtain ⟨j, h | h⟩ := G.roomPair h
  · exact ⟨j, Or.inl (by have a := (hR j).2.2; have b := (hS j).1; omega)⟩
  · exact ⟨j, Or.inr (by have a := (hS j).2.2; have b := (hR j).1; omega)⟩

theorem nested_room_margin {R : HalfOpenLatticeBox 3} {t : MovieEndpointTag M events}
    (hR : R.IsNestedIn (G.room t)) (j : Fin 3) :
    base.lower j + (outerMargin : ℤ) ≤ R.lower j ∧ R.upper j + (outerMargin : ℤ) ≤ base.upper j := by
  have h₁ := G.wall j
  have h₂ := G.roomNested t j
  have h₃ := hR j
  exact ⟨by omega, by omega⟩



end ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

end

/-! The grouped collar fills the exact window of the causal batch.
The previous lanes are constant on that window and the moving lanes retain
their original clip and arrival data. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}



end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open FixedRunParking OutsideCellBatch
open scoped Classical

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
  (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
  (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
  (hArrival : hi ≤ arrival)

theorem chronology_height_eq : Q.chronology.height = W.width := by
  apply Int.ofNat_inj.mp
  rw [Q.chronology.height_cast, W.width_cast]





end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

end

/-! Reveal the actual local event ports in their preselected parking bank. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace PreselectedTransverseLanes

variable {ι κ η : Type} {mesh : ℕ+} {phase : Site 3}
    {B : HalfOpenLatticeBox 3} {I : Finset ι} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}



variable (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)



end PreselectedTransverseLanes

namespace ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
    {U : Finset (Site 4)} (T : LiteralMoviePorts M movie face upper bound forward U)

theorem orientedParkingClip_positive (p : Fin T.count) (j : Fin 3) :
    (T.orientedParkingClip p).footprint.lower j < (T.orientedParkingClip p).footprint.upper j := by
  by_cases hj : j = (T.orientedParkingClip p).normal
  · subst j
    exact sub_pos.mp ((Int.natCast_pos.mpr M.pos).trans_le (T.orientedParkingClip_normal_lower p))
  · exact sub_pos.mp (T.orientedParkingClip_transverse p j hj).1





variable {ι κ : Type} {mesh : ℕ+} {phase : Site 3}
    {B : HalfOpenLatticeBox 3} {I : Finset ι} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
    (key : Fin T.count ↪ ι) (hKey : ∀ p, key p ∈ I)
    (slack rawBound : ℕ) (hRoom : rawBound + (M : ℕ) + 2 * slack ≤ side)
    (hSlack : gap ≤ slack) (hBound : upper ≤ rawBound)
    (hNest : ∀ p, (T.footprint p).IsNestedIn B)
    (hAvoid : ∀ p q, q.1 ∈ I → Disjoint (T.footprint p).finsetCells (L.box q).finsetCells)









end ProjectedArray.LiteralMoviePorts
end ContinuousRectangleTilings

end

/-! Full-normal bank envelopes are separated from every original physical
wrapper. All later retimings of an occupied lane use the same footprint. -/
set_option autoImplicit false
set_option maxHeartbeats 7800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {phase : Site 3} {keys : Finset τ} {room : HalfOpenLatticeBox 3} {side bankGap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
    (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle room) side bankGap margin)

theorem bankFootprint_separated_native {v : τ} {n : Fin 3} (hv : v ∈ keys)
    (X : HalfOpenLatticeBox 3) (hX : X.IsNestedIn (L.box (v, n))) (p : ι) (hp : p ∈ I)
    (hNative : (kind p).isBaseRun = false) :
    X.SeparatedBy (projectedLatticeBox (B p) movie) (bankGap : ℤ) := by
  have h := L.clears_obstacles (v, n) hv (.inl p) (Finset.inl_mem_disjSum.mpr hp)
  rw [show W.bankObstacle room (.inl p) = projectedLatticeBox (W.physicalBox p) movie from rfl,
    W.physicalBox_eq_native p hNative] at h
  exact h.mono_endpoints (fun j => ⟨(hX j).1, (hX j).2.2⟩)









end ContinuousRectangleTilings.ScheduledMovieRealization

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

/-! Ordinary outlets use the exact same timed bank compiler as the cap.
Their common literal face simply specializes its mixed-time input. -/
set_option autoImplicit false
set_option maxHeartbeats 8100000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ActualCapTimedBankCompiler.short_ordinaryPlan_withInset
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {terminal slot transverse slotNeed : ℕ}
    (build : ActualCapTimedBankCompiler P M movie terminal slot transverse) (hSlotNeed : slotNeed ≤ slot)
    {κ τ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper countBound forward U)
    {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} {ports : ℕ}
    (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
    (hCount : T.count ≤ ports)
    (hKey : ∀ p : Fin T.count, address (k, p.castLE hCount) ∈ I)
    (park : EventInterval) (slack : ℕ)
    (hSome : 0 < T.count) (hTime : T.count * slot ≤ park.width)
    (hFace : park.lower = if forward then face else -face) (hPeriod : (M : ℕ) ∣ park.width)
    (hSide : upper + (M : ℕ) + 2 * slack ≤ side) (hGap : gap ≤ slack)
    (hNest : ∀ p, (T.orientedParkingClip p).footprint.IsNestedIn A)
    (hWide : ∀ p j, j ≠ (T.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j)
    (hAway : ∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells) :
    ∃ plan : T.OrientedUnaryParkingPlan (P := P) A J O park park.upper gap margin terminal slotNeed,
      (∀ p : Fin T.count, (plan.parking.parked p).footprint.IsNestedIn
        (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal))) ∧
      (∀ p : Fin T.count, (plan.parking.parked p).BankInset
        (L.box (address (k, p.castLE hCount), (plan.parking.parked p).normal)) slack) := by
  let key : Fin T.count ↪ τ :=
    ⟨fun p => address (k, p.castLE hCount), fun p q h =>
      Fin.ext (congrArg (fun s : Fin C.count × Fin ports => s.2.val) (address.injective h))⟩
  have hEnd (p : Fin T.count) : (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) = park.lower :=
    (T.orientedParkingClip_end p).trans hFace.symm
  have hPhase (p : Fin T.count) :
      (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) ≤ park.lower ∧
      (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) ≡ park.lower [ZMOD (M : ℤ)] := by
    rw [hEnd p]
    exact ⟨le_rfl, Int.ModEq.refl _⟩
  obtain ⟨F, N, hN, ⟨steps⟩, hDest, hShift, hWidth⟩ := build L key T.orientedParkingClip hKey park park.upper slack upper
    (by simpa only [Fintype.card_fin] using hSome) (by simpa only [Fintype.card_fin] using hTime) hPeriod
    le_rfl (Int.ModEq.refl _) hSide hGap hPhase hNest T.orientedParkingClip_positive
    (fun p j hj => ⟨hWide p j hj, (T.orientedParkingClip_transverse p j hj).2⟩) hAway
  refine ⟨⟨F, N, hN, steps, fun i hi => hSlotNeed.trans (hWidth i hi), hEnd⟩, hDest, ?_⟩
  exact L.parked_transverseInset_of_selected_shift key T.orientedParkingClip hKey F slack upper hSide hNest
    (fun p j hj => (T.orientedParkingClip_transverse p j hj).2) hShift



end ContinuousRectangleTilings

end

/-! Select and extend the actual short plan before compiling its positive
native collar. Both operations use precisely the same original outlets and
preselected parking addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 8800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.InwardOrdinaryParkingSelection

open LiteralMoviePorts
open scoped Classical

variable {τ κ : Type} {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin ports : ℕ}
  (L : PreselectedTransverseLanes mesh phase A I J obs side gap margin)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M}
  (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper countBound forward U) (hCount : T.count ≤ ports)
  {birth park : EventInterval} {physical : Finset (Site 4)} {native prior released : Finset (Site 3)}
  (clock : InwardOrdinaryCellShape (movie := movie) C k A.finsetCells birth park physical native released)
  {scale : ℕ} (born held : ArrayBoundary P movie scale)

theorem exists_from_timedBank
    {terminal slot transverse slotNeed bridgeFloor : ℕ}
    (build : ActualCapTimedBankCompiler P M movie terminal slot transverse) (hSlot : slotNeed ≤ slot)
    (buildBridge : ∀ X : StraightMovieBridge M movie,
      (∀ j, j ≠ X.outgoing.normal →
        (bridgeFloor : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
      FiniteRegionTiling P X.cells)
    (hKey : ∀ p : Fin T.count, address (k, p.castLE hCount) ∈ I)
    (slack : ℕ) (hSome : 0 < T.count) (hTime : T.count * slot ≤ park.width)
    (hFace : park.lower = if forward then face else -face)
    (hSide : upper + (M : ℕ) + 2 * slack ≤ side) (hGap : gap ≤ slack)
    (hNest : ∀ p, (T.orientedParkingClip p).footprint.IsNestedIn A)
    (hWide : ∀ p j, j ≠ (T.orientedParkingClip p).normal →
      ((max transverse bridgeFloor : ℕ) : ℤ) ≤
        (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j)
    (hAway : ∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells)
    (avoidsPhysical : ∀ p : Fin T.count, ∀ X : StraightMovieBridge M movie,
      X.outgoing.footprint.IsNestedIn (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal)) →
      Disjoint X.cells physical)
    (positiveCollar : ∀ plan : T.OrientedUnaryParkingPlan (P := P) A J obs park park.upper gap margin terminal slotNeed,
      (∀ p : Fin T.count, (plan.parking.parked p).footprint.IsNestedIn
        (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal))) →
      ∀ store : ArrayBoundary P movie scale,
        store.carriers = held.carriers ∪ born.carriers →
        store.footprintSupport = held.footprintSupport ∪ born.footprintSupport →
        (∀ p ∈ store.carriers, store.height p ≤ (M : ℕ)) →
        finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ ((native ∪ prior) ∪ store.footprintSupport)) = 0 →
        PositiveArrayStage A.finsetCells store store
          (extrudedRegion movie park.lower plan.chronology.height (native ∪ prior) ∪
            plan.steps.literalBridgeCells.filter (fun u => park.lower ≤ u movie ∧ u movie < park.upper))
          park.lower plan.chronology.height) :
    Nonempty (InwardOrdinaryParkingSelection (P := P) L address k T hCount
      (prior := prior) (terminal := terminal) (slotNeed := slotNeed) (inset := slack) clock born held) := by
  have hTrans (p : Fin T.count) (j : Fin 3) (hj : j ≠ (T.orientedParkingClip p).normal) :
      (transverse : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hWide p j hj)
  obtain ⟨Q, hDest, hInset⟩ := build.short_ordinaryPlan_withInset hSlot L T address k hCount hKey park slack
    hSome hTime hFace clock.park_period hSide hGap hNest hTrans hAway
  refine ⟨⟨Q, hKey, hDest, hInset, ?_, ?_, positiveCollar Q hDest⟩⟩
  · intro p
    apply buildBridge
    intro j hj
    change j ≠ (Q.steps.Y p).outgoing.normal at hj
    change (bridgeFloor : ℤ) ≤ (Q.steps.Y p).outgoing.footprint.upper j - (Q.steps.Y p).outgoing.footprint.lower j
    rw [Q.steps.departingExact] at hj ⊢
    change j ≠ (T.orientedParkingClip p.val).normal at hj
    change (bridgeFloor : ℤ) ≤ (Q.parking.parked p.val).footprint.upper j - (Q.parking.parked p.val).footprint.lower j
    rw [Q.parking.parked_width]
    exact (Int.ofNat_le.mpr (le_max_right _ _)).trans (hWide p.val j hj)
  · intro p
    apply avoidsPhysical p.val
    change (Q.steps.Y p).outgoing.footprint.IsNestedIn _
    rw [Q.steps.departingExact]
    exact hDest p.val

end ContinuousRectangleTilings.ProjectedArray.InwardOrdinaryParkingSelection

end

/-! One original stock certificate suffices for ordinary recoding, the
positive bank atlas, and the final machine collector. -/
set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings





namespace ProjectedArray.PriorBankStock

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {τ κ : Type} {mesh : ℕ+}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  {L : PreselectedTransverseLanes mesh phase A I J obs side gap margin}
  {slack cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
  {physical : Finset (Site 3)}
  (X : PriorBankStock L slack (fun (c : PeriodicMovieClip M movie) => OutsidePortGeometry A c cutoff minimum pad rawBound sourceGuard
    rodMinimum rodClearance exteriorMinimum) physical)

theorem parked_geometry (hMargin : rodClearance ≤ margin) (p : X.Key) :
    OutsidePortGeometry A (X.parked p) cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  obtain ⟨shift, hFixed, hNormal, hFoot⟩ := X.literalShape p
  have hSlot := L.nested (X.address p, (X.parked p).normal) (X.key_mem p)
  have hPS := X.nested p
  have hNest : (X.parked p).footprint.IsNestedIn A := fun j =>
    ⟨(hSlot j).1.trans (hPS j).1, (hPS j).2.1, (hPS j).2.2.trans (hSlot j).2.2⟩
  refine (X.source p).transport shift hFixed hNormal hFoot hNest ?_
  intro j hj
  have h := L.transverse_margin (X.address p, (X.parked p).normal) (X.key_mem p) j hj
  have hp := hPS j
  have hc := Int.ofNat_le.mpr hMargin
  exact ⟨by have h' := h.1; have hp' := hp.1; omega, by have h' := h.2; have hp' := hp.2.2; omega⟩

theorem parked_pairwise :
    Pairwise fun p q : X.Key => (X.parked p).footprint.SeparatedBy (X.parked q).footprint (gap : ℤ) := by
  intro p q hne
  exact L.source_boxes_separated (X.key_mem p) (X.key_mem q)
    (fun h => hne (X.address.injective (congrArg Prod.fst h))) (X.nested p) (X.nested q)

end ProjectedArray.PriorBankStock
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

/-! The recoding array registry uses the union of the actual old and new
carriers. The geometry depends on the carriers and endpoint rooms, so it
applies to the periodic height representatives chosen by the recoder. -/
set_option autoImplicit false
set_option maxHeartbeats 8100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical



theorem OrdinaryRecodingActiveGeometry.of_taggedArrays
    {ι κ σ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale events : ℕ}
    {A : HalfOpenLatticeBox 3} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
    {side width depth margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events A J obs side width depth margin outerMargin guard)
    (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3) (store : ArrayBoundary P movie scale)
    (tag : ArrayCarrier P → MovieEndpointTag M events)
    (minimumPhysical physicalBound nativeGuard arrayGap : ℕ)
    (hScale : minimumPhysical ≤ scale) (hBound : scale * (M : ℕ) ≤ physicalBound)
    (hGuardWall : nativeGuard ≤ outerMargin) (hGuardNative : nativeGuard ≤ guard)
    (hGuardRooms : nativeGuard ≤ margin) (hGuardArray : nativeGuard ≤ arrayGap)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hNativeNest : ∀ i ∈ nativeKeys, (native i).IsNestedIn A)
    (hNativeWidth : ∀ i ∈ nativeKeys, ∀ j,
      (minimumPhysical : ℤ) ≤ (native i).upper j - (native i).lower j ∧
        (native i).upper j - (native i).lower j ≤ (physicalBound : ℤ))
    (hNativeWall : ∀ i ∈ nativeKeys, ∀ j,
      ((native i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (native i).lower j - A.lower j) ∧
        ((native i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (native i).upper j))
    (hNativePair : (nativeKeys : Set ι).Pairwise fun p q => (native p).SeparatedBy (native q) (nativeGuard : ℤ))
    (hNativeRegistry : ∀ i ∈ nativeKeys, ∃ q ∈ J, (native i).IsNestedIn (obs q))
    (hHeld : ∀ p ∈ store.carriers, (arrayFootprint movie (store.atom p) scale).IsNestedIn (G.room (tag p)))
    (hHeldPair : (store.carriers : Set (ArrayCarrier P)).Pairwise (fun p q => tag p = tag q →
      (arrayFootprint movie (store.atom p) scale).SeparatedBy (arrayFootprint movie (store.atom q) scale) (arrayGap : ℤ)))
    (fixed : Finset σ) (clip : σ → PeriodicMovieClip M movie) (sourceGap : ℕ)
    (hParked : ∀ p ∈ fixed, G.machine.SeparatedBy (clip p).footprint (sourceGap : ℤ)) :
    OrdinaryRecodingActiveGeometry A nativeKeys native store minimumPhysical physicalBound nativeGuard ∧
      ∀ p ∈ fixed, ∀ q ∈ store.carriers,
        (clip p).footprint.SeparatedBy (arrayFootprint movie (store.atom q) scale) (sourceGap : ℤ) := by
  have hMachine (p : ArrayCarrier P) (hp : p ∈ store.carriers) :
      (arrayFootprint movie (store.atom p) scale).IsNestedIn G.machine :=
    fun j => ⟨(G.roomNested (tag p) j).1.trans (hHeld p hp j).1,
      (hHeld p hp j).2.1, (hHeld p hp j).2.2.trans (G.roomNested (tag p) j).2.2⟩
  refine ⟨⟨hNativeNest, hNativeWidth, hNativeWall, hNativePair, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun p hp j => ⟨(G.nested j).1.trans (hMachine p hp j).1,
      (hMachine p hp j).2.1, (hMachine p hp j).2.2.trans (G.nested j).2.2⟩
  · intro p _ j
    rw [arrayFootprint_width]
    have hp : 0 < ((store.atom p).tile.val (movie.succAbove j) : ℕ) :=
      ((store.atom p).tile.val (movie.succAbove j)).pos
    have hm := Nat.le_of_dvd M.pos (hM p.1.val p.1.property (movie.succAbove j))
    exact ⟨Int.ofNat_le.mpr (hScale.trans (Nat.le_mul_of_pos_right _ hp)),
      Int.ofNat_le.mpr ((Nat.mul_le_mul_left _ hm).trans hBound)⟩
  · intro p hp j
    have h := G.nested_room_margin (hHeld p hp) j
    have hg := Int.ofNat_le.mpr hGuardWall
    exact ⟨by have h' := h.1; omega, by have h' := h.2; omega⟩
  · intro p hp q hq hn
    by_cases htag : tag p = tag q
    · exact (hHeldPair hp hq hn htag).lower_gap (Int.ofNat_le.mpr hGuardArray)
    · exact (G.nested_rooms_separated (hHeld p hp) (hHeld q hq) htag).lower_gap (Int.ofNat_le.mpr hGuardRooms)
  · intro i hi p hp
    obtain ⟨q, hq, hn⟩ := hNativeRegistry i hi
    exact (((G.nested_room_avoids_original (hHeld p hp) q hq).symm.mono_endpoints
      (fun j => ⟨(hn j).1, (hn j).2.2⟩)).lower_gap (Int.ofNat_le.mpr hGuardNative))
  · intro p hp q hq
    exact ((hParked p hp).mono_endpoints (fun j => ⟨(hMachine q hq j).1, (hMachine q hq j).2.2⟩)).symm

end ContinuousRectangleTilings.ProjectedArray

end

/-! Reveal the local geometry to the actual timed bank and positive
stationary-aware collar compilers. The collar receives the exact store
chosen by the birth stage and uses the already fixed shifts. -/
set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.InwardOrdinaryParkingSelection

open LiteralMoviePorts
open scoped Classical

variable {τ κ ι σ : Type} {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin ports : ℕ}
  (L : PreselectedTransverseLanes mesh phase A I J obs side gap margin)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M}
  (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper countBound forward U) (hCount : T.count ≤ ports)
  {birth park : EventInterval} {physical : Finset (Site 4)} {native prior released : Finset (Site 3)}
  (clock : InwardOrdinaryCellShape (movie := movie) C k A.finsetCells birth park physical native released)
  {scale : ℕ} (born held : ArrayBoundary P movie scale)

theorem exists_from_actual_nativeStock
    {terminal slot transverse slotNeed bridgeFloor minimumPort minimumPhysical rodMinimum rawBound
      pad clearance separation physicalBound nativeCount sourceCount nativeGuard sourceGap room far : ℕ}
    (build : ActualCapTimedBankCompiler P M movie terminal slot transverse) (hSlot : slotNeed ≤ slot)
    (fill : ActualCapPositiveParkingCompilerWithFixed P M movie minimumPort minimumPhysical rodMinimum rawBound
      terminal pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room)
    (buildBridge : ∀ X : StraightMovieBridge M movie,
      (∀ j, j ≠ X.outgoing.normal →
        (bridgeFloor : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
      FiniteRegionTiling P X.cells)
    (hKey : ∀ p : Fin T.count, address (k, p.castLE hCount) ∈ I)
    (slack : ℕ) (hSome : 0 < T.count) (hTime : T.count * slot ≤ park.width)
    (hFace : park.lower = if forward then face else -face)
    (hSide : upper + (M : ℕ) + 2 * slack ≤ side) (hGap : gap ≤ slack)
    (hWide : ∀ p j, j ≠ (T.orientedParkingClip p).normal →
      ((max transverse bridgeFloor : ℕ) : ℤ) ≤
        (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j)
    (hAway : ∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells)
    (avoidsPhysical : ∀ p : Fin T.count, ∀ X : StraightMovieBridge M movie,
      X.outgoing.footprint.IsNestedIn (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal)) →
      Disjoint X.cells physical)
    (residue : Site 3)
    (hMargin : clearance ≤ margin) (hSolverGap : sourceGap ≤ gap)
    (geometry : StationaryUnaryBatchGeometry A T.orientedParkingClip rodMinimum rawBound clearance pad minimumPort separation far)
    (nativeKeys : Finset ι) (nativeBox : ι → HalfOpenLatticeBox 3)
    (fixed : Finset σ) (clip : σ → PeriodicMovieClip M movie) (before : σ → τ)
    (hCountStock : T.count + fixed.card ≤ sourceCount)
    (hNative : ∀ q ∈ nativeKeys, ∃ j ∈ J, (nativeBox q).IsNestedIn (obs j))
    (hFixed : ∀ q ∈ fixed, before q ∈ I ∧ (clip q).footprint.IsNestedIn (L.box (before q, (clip q).normal)))
    (hCausal : ∀ (p : Fin T.count) (q : σ), q ∈ fixed → before q ≠ address (k, p.castLE hCount))
    (hNativeFixed : nativeKeys.biUnion (fun q => (nativeBox q).finsetCells) ∪
      fixed.biUnion (fun q => (clip q).footprint.finsetCells) = native ∪ prior)
    (hSourceNative : ∀ p q, q ∈ nativeKeys →
      (T.orientedParkingClip p).footprint.SeparatedBy (nativeBox q) (sourceGap : ℤ))
    (hSourceFixed : ∀ p q, q ∈ fixed →
      (T.orientedParkingClip p).footprint.SeparatedBy (clip q).footprint (sourceGap : ℤ))
    (hFixedRod : ∀ q ∈ fixed, StationaryUnaryRod A (clip q) rodMinimum rawBound clearance)
    (hFixedContact : ∀ q ∈ fixed, (clip q).footprint.NormalContactWidth A (clip q).normal (pad + (M : ℕ)))
    (hFixedPair : (fixed : Set σ).Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (sourceGap : ℤ))
    (hFixedNative : ∀ p ∈ fixed, ∀ q ∈ nativeKeys, (clip p).footprint.SeparatedBy (nativeBox q) (sourceGap : ℤ))
    (hRoom : ∀ j, (room : ℤ) ≤ A.upper j - A.lower j)
    (storeGeometry : ∀ store : ArrayBoundary P movie scale,
      store.carriers = held.carriers ∪ born.carriers →
      nativeKeys.card + store.carriers.card ≤ nativeCount ∧
      (∀ q ∈ store.carriers, ∃ j ∈ J, (arrayFootprint movie (store.atom q) scale).IsNestedIn (obs j)) ∧
      (∀ p q, q ∈ store.carriers → (T.orientedParkingClip p).footprint.SeparatedBy
        (arrayFootprint movie (store.atom q) scale) (sourceGap : ℤ)) ∧
      (∀ p ∈ fixed, ∀ q ∈ store.carriers,
        (clip p).footprint.SeparatedBy (arrayFootprint movie (store.atom q) scale) (sourceGap : ℤ)) ∧
      OrdinaryRecodingActiveGeometry A nativeKeys nativeBox store minimumPhysical physicalBound nativeGuard) :
    Nonempty (InwardOrdinaryParkingSelection (P := P) L address k T hCount (prior := prior)
      (terminal := terminal) (slotNeed := slotNeed) (inset := slack) clock born held) := by
  refine exists_from_timedBank L address k T hCount clock born held build hSlot buildBridge hKey slack hSome hTime hFace
    hSide hGap (fun p => (geometry.rod p).nested) hWide hAway avoidsPhysical ?_
  intro plan hDest store hStore _ hHeight hZero
  obtain ⟨hNativeCount, hHeld, hSourceHeld, hFixedHeld, hActive⟩ := storeGeometry store hStore
  have hClock : (M : ℕ) ≤ plan.chronology.height := by
    rw [plan.chronology_height_eq]
    exact Nat.le_of_dvd clock.park_pos clock.park_period
  have hFill := plan.positive_withBankRecodingRegistry L (fun p => address (k, p.castLE hCount)) hKey hDest
    nativeKeys nativeBox store fixed clip before hNative hHeld hFixed hCausal fill residue hMargin hSolverGap
    hCountStock hNativeCount geometry.rod geometry.contact geometry.width geometry.pair hSourceNative hSourceHeld
    hSourceFixed hFixedRod hFixedContact hFixedPair hFixedNative hFixedHeld hClock hHeight hRoom hActive
  dsimp only at hFill
  rw [hNativeFixed] at hFill
  exact hFill hZero

end ContinuousRectangleTilings.ProjectedArray.InwardOrdinaryParkingSelection

end

/-! Park the actual mixed source family at its fixed causal addresses and
fill the precise recoding mask against the actual native and held stock. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization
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

theorem exists_literalOrdinaryParking_p2mProof_3924cb0ce26e
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {lo hi : ℤ} {C : LiteralMovieChronology lo hi M}
    (address : Fin C.count × Fin (forwardPorts (L := L)) ↪ L.BankKey) (k : Fin C.count)
    {face : ℤ} {countBound : ℕ} {forward : Bool} {region : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face U.machine.rawBound countBound forward region)
    (hCount : T.count ≤ forwardPorts (L := L))
    {birth park : EventInterval} {physical : Finset (Site 4)} {prior native released fixedRegion : Finset (Site 3)}
    (clock : InwardOrdinaryCellShape (movie := movie) C k (projectedLatticeBox A movie).finsetCells
      birth park physical native released)
    {g0 : ℤ} (N : ScheduledWaitingInventory P A I B movie U.early.minimum B0 clearance kind g0 S.recodingHeight)
    (H : PriorBankStock V.localBank L.machine.spatial.slack (L.sourceStock U.bankMinimum (projectedLatticeBox A movie)) fixedRegion)
    (held born : ArrayBoundary P movie U.scale)
    (buildBridge : ∀ X : StraightMovieBridge M movie, (∀ j, j ≠ X.outgoing.normal →
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells)
    (hSome : 0 < T.count) (hHeight : park.width = S.recodingHeight)
    (hFace : park.lower = if forward then face else -face)
    (hAway : ∀ p q, q ∈ (Finset.univ : Finset L.BankKey) → ∀ n,
      Disjoint (V.localBank.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells)
    (hAvoid : ∀ p : Fin T.count, ∀ X : StraightMovieBridge M movie,
      X.outgoing.footprint.IsNestedIn (V.localBank.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal)) →
      Disjoint X.cells physical)
    (G : StationaryUnaryBatchGeometry (projectedLatticeBox A movie) T.orientedParkingClip
      (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
      U.cap.phasePad U.machine.terminalWidth U.cap.separation L.machine.budget.numerics.sourceGuard)
    (hCountStock : T.count + Fintype.card H.Key ≤ (L.D.sizing R K).bankCount U.early K)
    (hCausal : ∀ p : Fin T.count, ∀ q : H.Key, H.address q ≠ address (k, p.castLE hCount))
    (hNative : N.active.biUnion (fun q => (projectedLatticeBox (B q) movie).finsetCells) ∪ fixedRegion = native ∪ prior)
    (hSourceNative : ∀ p q, q ∈ N.active → (T.orientedParkingClip p).footprint.SeparatedBy
      (projectedLatticeBox (B q) movie) (L.cap.sourceGap : ℤ))
    (hSourceFixed : ∀ p (q : H.Key), (T.orientedParkingClip p).footprint.SeparatedBy (H.parked q).footprint (L.cap.sourceGap : ℤ))
    (hSourceHeld : ∀ p q, q ∈ held.carriers ∪ born.carriers → (T.orientedParkingClip p).footprint.SeparatedBy
      (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ))
    (hStockMargin : stockRodClearance U U.bankMinimum ≤ L.machine.spatial.bankMargin)
    (hMinPort : U.cap.minimumPort ≤ U.machine.terminalWidth)
    (hNativeMargin : L.cap.nativeGuard ≤ L.rooms.roomMarginNeed L.machine.arrayGap)
    (hArrayGuard : L.cap.nativeGuard ≤ L.ordinary.arrayGap)
    (hRoom : ∀ j, (L.cap.positiveRoom : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (tagStore : ∀ store : ArrayBoundary P movie U.scale, store.carriers = held.carriers ∪ born.carriers →
      store.carriers.card ≤ (L.D.sizing R K).arrayCount K + R.extraCapNative ∧
      ∃ tag : ArrayCarrier P → MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K),
        (∀ p ∈ store.carriers, (arrayFootprint movie (store.atom p) U.scale).IsNestedIn (V.grid.room (tag p))) ∧
        ((store.carriers : Set (ArrayCarrier P)).Pairwise fun p q => tag p = tag q →
          (arrayFootprint movie (store.atom p) U.scale).SeparatedBy (arrayFootprint movie (store.atom q) U.scale)
            (L.ordinary.arrayGap : ℤ))) :
    Nonempty (InwardOrdinaryParkingSelection (P := P) V.localBank address k T hCount (prior := prior)
      (terminal := U.machine.terminalWidth) (slotNeed := U.cap.slotNeed) (inset := L.machine.spatial.slack)
      clock born held) := by
  let base := projectedLatticeBox A movie
  let nativeBox (q : ι) := projectedLatticeBox (B q) movie
  let bound := max L.runExpansion (U.scale * (M : ℕ))
  have hRaw : U.machine.rawBound ≤ U.cap.rawBound := U.raw_agree.le
  have hTime : T.count * U.cap.slot ≤ park.width := by
    rw [hHeight, V.recoding, RealizedMovieSizing.collar, ← L.machine.scheduleSources]
    exact Nat.mul_le_mul (hCount.trans (le_max_right _ _)) U.cap_slot
  have hNativeOb (q : ι) (hq : q ∈ N.active) :
      (nativeBox q).IsNestedIn (W.bankObstacle V.grid.machine (.inl q)) := by
    change (nativeBox q).IsNestedIn (projectedLatticeBox (W.physicalBox q) movie)
    rw [W.physicalBox_eq_native q (N.nonrun q hq)]
    exact fun j => ⟨le_rfl, (N.nested q hq j).2.1, le_rfl⟩
  have hNativeReg (q : ι) (hq : q ∈ N.active) : ∃ p ∈ I,
      (nativeBox q).IsNestedIn (projectedLatticeBox (W.physicalBox p) movie) :=
    ⟨q, N.subset hq, hNativeOb q hq⟩
  have hGuard : L.cap.nativeGuard ≤ clearance := L.cap_native_clear.trans V.clear
  have hPort : StationaryUnaryBatchGeometry base T.orientedParkingClip U.cap.rodMinimum U.cap.rawBound
      U.cap.clearance U.cap.phasePad U.cap.minimumPort U.cap.separation L.machine.budget.numerics.sourceGuard :=
    ⟨fun p => (G.rod p).weaken_thresholds ((le_max_left _ _).trans (le_max_right _ _)) hRaw
        ((le_max_left _ _).trans (le_max_right _ _)), G.contact,
      fun p j hj => (Int.ofNat_le.mpr hMinPort).trans (G.width p j hj), G.pair, G.farEnd⟩
  have hTimed : ActualCapTimedBankCompiler P M movie U.machine.terminalWidth U.cap.slot U.cap.transverse := by
    rw [← U.terminal_cap]
    exact U.cap_timed
  have hFill : ActualCapPositiveParkingCompilerWithFixed P M movie U.cap.minimumPort U.cap.minimumPhysical U.cap.rodMinimum
      U.cap.rawBound U.machine.terminalWidth U.cap.phasePad U.cap.clearance U.cap.separation U.cap.slotNeed bound
      (K + (L.D.sizing R K).arrayCount K + R.extraCapNative) ((L.D.sizing R K).bankCount U.early K)
      L.cap.nativeGuard L.cap.sourceGap L.cap.positiveRoom := by
    rw [← U.terminal_cap]
    exact L.capParkFixed
  refine InwardOrdinaryParkingSelection.exists_from_actual_nativeStock V.localBank address k T hCount clock born held
    hTimed U.cap_needs hFill buildBridge (fun _ => Finset.mem_univ _) L.machine.spatial.slack hSome hTime hFace
    L.park_width L.park_slack (fun p j hj => (Int.ofNat_le.mpr (max_le U.cap_transverse U.bridge_terminal)).trans (G.width p j hj))
    hAway hAvoid phase L.cap_clear_bank L.cap_local_gap hPort N.active nativeBox Finset.univ H.parked H.address
    (by simpa only [Finset.card_univ] using hCountStock)
    (fun q hq => ⟨.inl q, Finset.inl_mem_disjSum.mpr (N.subset hq), hNativeOb q hq⟩)
    (fun q _ => ⟨H.key_mem q, H.nested q⟩) (fun p q _ => hCausal p q) (by rw [H.cover]; exact hNative)
    hSourceNative (fun p q _ => hSourceFixed p q)
    (fun q _ => L.sourceStock_for_collar hRaw (H.parked_geometry hStockMargin q))
    (fun q _ => L.sourceStock_for_collar_contact (H.parked_geometry hStockMargin q))
    (fun _ _ _ _ hn => (H.parked_pairwise hn).lower_gap (Int.ofNat_le.mpr L.cap_local_gap))
    (fun p _ q hq => (W.bankFootprint_separated_native V.localBank (H.key_mem p) (H.parked p).footprint
      (H.nested p) q (N.subset hq) (N.nonrun q hq)).lower_gap (Int.ofNat_le.mpr L.cap_local_gap)) hRoom ?_
  intro store hStore
  obtain ⟨hCount, tag, hTagged, hPair⟩ := tagStore store hStore
  have hNativeWidth (q : ι) (hq : q ∈ N.active) (j : Fin 3) :
      (U.cap.minimumPhysical : ℤ) ≤ (nativeBox q).upper j - (nativeBox q).lower j ∧
      (nativeBox q).upper j - (nativeBox q).lower j ≤ (bound : ℤ) :=
    ⟨(Int.ofNat_le.mpr U.min_cap).trans (N.width q hq j).1,
      (N.width q hq j).2.trans (Int.ofNat_le.mpr (L.physicalB0.trans (le_max_left _ _)))⟩
  have hNativeWall (q : ι) (hq : q ∈ N.active) (j : Fin 3) :
      ((nativeBox q).lower j = base.lower j ∨ (L.cap.nativeGuard : ℤ) ≤ (nativeBox q).lower j - base.lower j) ∧
      ((nativeBox q).upper j = base.upper j ∨ (L.cap.nativeGuard : ℤ) ≤ base.upper j - (nativeBox q).upper j) :=
    ⟨(N.lower q hq j).imp id (Int.ofNat_le.mpr hGuard).trans, (N.upper q hq j).imp id (Int.ofNat_le.mpr hGuard).trans⟩
  have hNativePair : (N.active : Set ι).Pairwise fun p q => (nativeBox p).SeparatedBy (nativeBox q) (L.cap.nativeGuard : ℤ) :=
    fun _ hp _ hq hn => (N.separated hp hq hn).lower_gap (Int.ofNat_le.mpr hGuard)
  obtain ⟨hActive, hFixedHeld⟩ := OrdinaryRecodingActiveGeometry.of_taggedArrays V.grid N.active nativeBox store tag
    U.cap.minimumPhysical bound L.cap.nativeGuard L.ordinary.arrayGap U.scale_cap (le_max_right _ _) L.cap_native_wall
    L.cap_native_reserve hNativeMargin hArrayGuard hM N.nested hNativeWidth hNativeWall hNativePair hNativeReg hTagged
    hPair Finset.univ H.parked L.cap.sourceGap (fun q _ =>
      (W.bankFootprint_separated_machine V.localBank (H.key_mem q) (H.parked q).footprint (H.nested q)).lower_gap
        (Int.ofNat_le.mpr L.cap_local_gap))
  refine ⟨?_, ?_, ?_, hFixedHeld, hActive⟩
  · have hNativeCount := N.count_le.trans V.card_le
    omega
  · exact fun q hq => ⟨.inr (), Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ()), fun j =>
      ⟨(V.grid.roomNested (tag q) j).1.trans (hTagged q hq j).1, (hTagged q hq j).2.1,
        (hTagged q hq j).2.2.trans (V.grid.roomNested (tag q) j).2.2⟩⟩
  · exact fun p q hq => hSourceHeld p q (hStore ▸ hq)

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_literalOrdinaryParking_p2mProof_3924cb0ce26e := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_literalOrdinaryParking_p2mProof_3924cb0ce26e
