-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_ordinarySourceBatch
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:34:18.280845+00:00
-- url     : https://prove2.me/submissions/73623cbb-b4f9-4bcc-9ec1-7e8111c5f4e9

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
import Definitions.hex_4b.hex_1b.Def_RectangleTilingsGlobalProtectedRunClips
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_a4.hex_4e.Def_RectangleTilingsProtectedRunBatchReadback
import Definitions.hex_97.hex_33.Def_RectangleTilingsProtectedRunBatchParkingKeys
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_b4.hex_03.Def_RectangleTilingsLiteralMoviePortAppend
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_3c.hex_c7.Def_RectangleTilingsActualOrdinaryMixedSourceGeometry
import Definitions.hex_30.hex_88.Def_RectangleTilingsPreparedOrdinarySourceBatch
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_55.hex_e9.Def_RectangleTilingsRealizedRunSourceBatches
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_a1.hex_35.Def_RectangleTilingsActualRunSourcePorts
import Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_e1.hex_0a.Def_RectangleTilingsPreparedForwardOrdinary
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Theorems.hex_c5.hex_49.Thm_ContinuousRectangleTilings_ProjectedArray_LiteralMoviePorts_orientedParkingClip_ordinaryRod
import Theorems.hex_85.hex_59.Thm_ContinuousRectangleTilings_ScheduledDirectionalMovie_protectedRunBatch_unary_geometry

/-! The checked ordinary birth and its actual inward source family. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton
open scoped Classical



namespace ActualOrdinaryBirth



theorem orientedSource_farMargin {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {V : EventInterval} {reverse : Bool} {events : ℕ}
    {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3}
    (R : ActualOrdinaryBirth P M movie B V reverse compartments event mesh scale arrayGap width sourceBound
      arrayBound maxCuts reserve stationGuard guard physical stationary boxes exitKeys exitBoxes)
    (p : Fin R.sources.count) :
    let C := R.sources.orientedParkingClip p
    (stationGuard : ℤ) ≤ C.footprint.lower C.normal - B.lower C.normal ∨
      (stationGuard : ℤ) ≤ B.upper C.normal - C.footprint.upper C.normal := by
  intro C
  have hAxis : movie.succAbove C.normal = R.sources.normal p := R.sources.clipNormal_eq p
  change (stationGuard : ℤ) ≤ (R.sources.box p).lower (movie.succAbove C.normal) - B.lower C.normal ∨
    (stationGuard : ℤ) ≤ B.upper C.normal - (R.sources.box p).upper (movie.succAbove C.normal)
  rw [hAxis]
  exact R.sourceFar p C.normal hAxis



end ActualOrdinaryBirth

namespace OrdinaryLateScalars


end OrdinaryLateScalars

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! A single global key for each real split-aware source, before any
parking.  The short-side bound is the actual export bound, rather than
the possibly much larger scheduled wrapper width. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace ContinuousRectangleTilings

open scoped Classical
open ProjectedArray



namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))







variable (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))



theorem protectedRunPortClip_axis (p : S.ProtectedRunPortKey direction Q) :
    (S.protectedRunPortClip direction Q ha upper hWidth p).axis = (physicalRunAxis p.1.val).val :=
  ((Q p.1.val).literalPorts_withBound ha (physicalRunAxis p.1.val).property upper (hWidth p.1.val)).clipNormal_eq p.2









theorem protectedRunPortClip_far_normal_endpoint (p : S.ProtectedRunPortKey direction Q) :
    let C := S.protectedRunPortClip direction Q ha upper hWidth p
    (buffer : ℤ) ≤ C.normalStart - A.lower C.axis ∨
      (buffer : ℤ) ≤ A.upper C.axis - (C.normalStart + (C.normalLength : ℤ)) := by
  intro C
  have hAxis : C.axis = (physicalRunAxis p.1.val).val := S.protectedRunPortClip_axis direction Q ha upper hWidth p
  have hLower : C.normalStart = ((Q p.1.val).packet.port p.2).lower C.axis := rfl
  have hUpper : C.normalStart + (C.normalLength : ℤ) = ((Q p.1.val).packet.port p.2).upper C.axis := by
    rw [C.normalLength_cast, add_sub_cancel]
    rfl
  rw [hUpper, hLower, hAxis]
  exact (Q p.1.val).far_port_end p.2





end ScheduledDirectionalMovie
end ContinuousRectangleTilings

end

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ContinuousRectangleTilings

theorem PeriodicMovieClip.eq_of_box_axis {M : ℕ+} {movie : Fin 4}
    {C D : PeriodicMovieClip M movie} (hBox : C.box = D.box) (hAxis : C.axis = D.axis) : C = D := by
  have hNormal : C.normal = D.normal := Fin.succAbove_right_injective hAxis
  have hStart : C.start = D.start := by
    simpa only [PeriodicMovieClip.box, extrudedBox_normal_lower] using congrArg (fun b => b.lower movie) hBox
  have hWidth : C.width = D.width := by
    have h := congrArg (fun b => b.upper movie) hBox
    simp only [PeriodicMovieClip.box, extrudedBox_normal_upper] at h
    omega
  have hFoot : C.footprint = D.footprint := by
    apply HalfOpenLatticeBox.ext
    · funext j
      simpa only [PeriodicMovieClip.box, extrudedBox_transverse_lower] using
        congrArg (fun b => b.lower (movie.succAbove j)) hBox
    · funext j
      simpa only [PeriodicMovieClip.box, extrudedBox_transverse_upper] using
        congrArg (fun b => b.upper (movie.succAbove j)) hBox
  rcases C with ⟨cf, cn, co, cp, cs, cw⟩
  rcases D with ⟨df, dn, dord, dp, ds, dw⟩
  change cf = df at hFoot
  change cn = dn at hNormal
  change cs = ds at hStart
  change cw = dw at hWidth
  subst df
  subst dn
  subst ds
  subst dw
  rfl

namespace ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))



variable (ha : 0 < a) (upper : ℕ)
    (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
      ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
    (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
    (b : Finset (PhysicalMovieEvent ι))



theorem protectedRunBatchGlobalKey_box (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    (S.protectedRunPortClip direction Q ha upper hWidth (S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p)).box =
      (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).box p := by
  let k := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  have hBox : (S.protectedRunPortClip direction Q ha upper hWidth k).box = (Q k.1.val).packet.port k.2 :=
    ((Q k.1.val).literalPorts_withBound ha (physicalRunAxis k.1.val).property upper (hWidth k.1.val)).asPeriodicMovieClip_box k.2
  exact hBox.trans ((S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose_spec p).1.symm

theorem protectedRunBatchGlobalKey_axis (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    (S.protectedRunPortClip direction Q ha upper hWidth (S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p)).axis =
      (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).normal p :=
  (S.protectedRunPortClip_axis direction Q ha upper hWidth _).trans
    ((S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose_spec p).2.1.symm

theorem protectedRunBatchGlobalKey_clip (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    S.protectedRunPortClip direction Q ha upper hWidth (S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p) =
      (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).asPeriodicMovieClip p := by
  apply PeriodicMovieClip.eq_of_box_axis
  · exact (S.protectedRunBatchGlobalKey_box direction Q ha upper hWidth hDis b p).trans
      ((S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).asPeriodicMovieClip_box p).symm
  · exact (S.protectedRunBatchGlobalKey_axis direction Q ha upper hWidth hDis b p).trans
      ((S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).clipNormal_eq p).symm

end ScheduledDirectionalMovie
end ContinuousRectangleTilings

end

/-! Same-face batches retain the exact original index and clip of each port. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (A : LiteralMoviePorts M movie face upper leftBound forward U)
  (B : LiteralMoviePorts M movie face upper rightBound forward V)







theorem append_box (hDis : Disjoint U V) (p : Fin (A.append B hDis).count) :
    (A.append B hDis).box p = Sum.elim A.box B.box (A.appendIndex B hDis p) := rfl

theorem append_normal (hDis : Disjoint U V) (p : Fin (A.append B hDis).count) :
    (A.append B hDis).normal p = Sum.elim A.normal B.normal (A.appendIndex B hDis p) := rfl



theorem append_periodicClip (hDis : Disjoint U V) (p : Fin (A.append B hDis).count) :
    (A.append B hDis).asPeriodicMovieClip p =
      Sum.elim A.asPeriodicMovieClip B.asPeriodicMovieClip (A.appendIndex B hDis p) := by
  have axisRead {bound : ℕ} {cells : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face upper bound forward cells) (q : Fin T.count) :
      (T.asPeriodicMovieClip q).axis = T.normal q := T.clipNormal_eq q
  cases h : A.appendIndex B hDis p <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    apply PeriodicMovieClip.eq_of_box_axis
  all_goals
    first
    | rw [asPeriodicMovieClip_box, asPeriodicMovieClip_box, A.append_box B hDis, h]
      rfl
    | simp only [axisRead, A.append_normal B hDis, h, Sum.elim_inl, Sum.elim_inr]

theorem append_orientedClip (hDis : Disjoint U V) (p : Fin (A.append B hDis).count) :
    (A.append B hDis).orientedParkingClip p =
      Sum.elim A.orientedParkingClip B.orientedParkingClip (A.appendIndex B hDis p) := by
  unfold orientedParkingClip
  rw [A.append_periodicClip B hDis]
  cases A.appendIndex B hDis p <;> rfl



theorem weakenBounds_orientedClip {upper' bound' : ℕ} (hUpper : upper ≤ upper')
    (hCount : leftBound ≤ bound') (p : Fin A.count) :
    (A.weakenBounds hUpper hCount).orientedParkingClip p = A.orientedParkingClip p := rfl

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Distinct original runs in one scheduled band have late separation
between their real reserves. Group hulls stay inside those reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))

theorem protectedRun_reserves_projected_separated_sameBand
    {clearance margin : ℕ} (hShort : maxWidth + bottom + top ≤ clearance)
    (hClear : margin + expansion + expansion ≤ clearance)
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (hApart : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    {r s : PhysicalRunIndex I kind} (hne : r ≠ s) (hSame : S.assign r = S.assign s) :
    (projectedLatticeBox (Q r).packet.reserve movie).SeparatedBy
      (projectedLatticeBox (Q s).packet.reserve movie) (margin : ℤ) := by
  have hOwn : S.assign r ∈ S.clusters := by
    rw [← S.order_cover]
    exact List.mem_toFinset.mpr (S.assigned r)
  have hb := (S.band_bounds _ hOwn).2.2.2
  have hWidth : (S.band (S.assign r)).width + bottom + top ≤ clearance := by omega
  have hT : ScheduledRunReserve A (B s.val) (Q s).packet.reserve movie
      (physicalRunAxis s).val bottom top expansion (S.band (S.assign r)) := by
    have h := (Q s).packet.geometry
    exact (congrArg (fun c => ScheduledRunReserve A (B s.val) (Q s).packet.reserve movie
      (physicalRunAxis s).val bottom top expansion (S.band c)) hSame.symm) ▸ h
  exact (Q r).packet.geometry.projected_separated_sameBand hT
    (hPos _ r.property.1) (hPos _ s.property.1) hWidth hClear
    (hApart r.property.1 s.property.1 (fun h => hne (Subtype.ext h)))







end ContinuousRectangleTilings.ScheduledDirectionalMovie

end

/-! The actual protected run outlets keep the registered full wrapper
of their own source, even after orientation and local batch reindexing. -/

set_option autoImplicit false
set_option maxHeartbeats 6100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
  {U : Finset (Site 4)} (T : LiteralMoviePorts M movie face upper bound forward U)

theorem orientedParkingClip_footprint (p : Fin T.count) :
    (T.orientedParkingClip p).footprint = projectedLatticeBox (T.box p) movie := rfl

theorem footprint_separated_from_same_face {p q : Fin T.count} {guard : ℤ}
    (hGuard : 0 ≤ guard) (h : (T.box p).SeparatedBy (T.box q) guard) :
    (T.orientedParkingClip p).footprint.SeparatedBy (T.orientedParkingClip q).footprint guard := by
  have hp := (T.transverse p movie (T.normal_ne p).symm).1
  have hq := (T.transverse q movie (T.normal_ne q).symm).1
  have hAxis : ¬ ((T.box p).upper movie + guard ≤ (T.box q).lower movie ∨
    (T.box q).upper movie + guard ≤ (T.box p).lower movie) := by
    have hP := T.on_face p
    have hQ := T.on_face q
    cases forward
    · simp only [Bool.false_eq_true, if_false] at hP hQ
      omega
    · simp only [if_true] at hP hQ
      omega
  obtain ⟨axis, hSep⟩ := h
  have hNe : axis ≠ movie := by
    rintro rfl
    exact hAxis hSep
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hNe
  exact ⟨j, hSep⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))
  (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
  (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
  (b : Finset (PhysicalMovieEvent ι))

theorem protectedRunBatch_nested_owner
    (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    let key := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
    (T.box p).IsNestedIn (W.physicalBox key.1.val.val) ∧
      (T.orientedParkingClip p).footprint.IsNestedIn (projectedLatticeBox (W.physicalBox key.1.val.val) movie) := by
  intro T key
  let r := key.1.val
  have hBox := S.protectedRunBatchGlobalKey_box direction Q ha upper hWidth hDis b p
  have hPort : (S.protectedRunPortClip direction Q ha upper hWidth key).box = (Q r).packet.port key.2 :=
    ((Q r).literalPorts_withBound ha (physicalRunAxis r).property upper (hWidth r)).asPeriodicMovieClip_box key.2
  have hOwner : W.physicalBox r.val = (Q r).packet.reserve :=
    (W.physicalBox_eq_run r).trans (hReserve r)
  have hPositive (j : Fin 4) : (T.box p).lower j < (T.box p).upper j := by
    by_cases h : j = T.normal p
    · subst j
      exact T.normal_pos p
    · exact sub_pos.mp (T.transverse p j h).1
  have hCells : (T.box p).finsetCells ⊆ (W.physicalBox r.val).finsetCells := by
    rw [← hBox, hPort, hOwner]
    exact (Q r).packet.port_in_reserve key.2
  have hNested : (T.box p).IsNestedIn (W.physicalBox r.val) := by
    intro j
    have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPositive hCells j
    exact ⟨h.1, (hPositive j).le, h.2⟩
  exact ⟨hNested, fun j => hNested (movie.succAbove j)⟩



theorem protectedRunBatch_pairwise_oriented_clear
    {clearance separation : ℕ} (hShort : maxWidth + bottom + top ≤ clearance)
    (hClear : separation + expansion + expansion ≤ clearance)
    (hPositive : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (hApart : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hSameRun : ∀ r : PhysicalRunIndex I kind,
      Pairwise fun p q => ((Q r).packet.port p).SeparatedBy ((Q r).packet.port q) (separation : ℤ)) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    Pairwise fun p q => (T.orientedParkingClip p).footprint.SeparatedBy
      (T.orientedParkingClip q).footprint (separation : ℤ) := by
  intro T
  let group := S.orientedSourceGroup b
  let ξ := Σ r : ↥group, Fin (Q r.val).packet.count
  obtain ⟨e, hRead⟩ := S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b
  let footprint (p : ξ) := projectedLatticeBox ((Q p.1.val).packet.port p.2) movie
  let outer (r : ↥group) := projectedLatticeBox (Q r.val).packet.reserve movie
  have nested (p : ξ) : (footprint p).IsNestedIn (outer p.1) := by
    have hPos (j : Fin 4) : ((Q p.1.val).packet.port p.2).lower j < ((Q p.1.val).packet.port p.2).upper j := by
      by_cases h : j = (physicalRunAxis p.1.val).val
      · subst j
        exact ((Q p.1.val).normal_periodic p.2).1
      · exact sub_pos.mp ((Int.natCast_pos.mpr ha).trans_le ((Q p.1.val).packet.port_minimum p.2 j h))
    intro j
    have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos
      ((Q p.1.val).packet.port_in_reserve p.2) (movie.succAbove j)
    exact ⟨h.1, (hPos (movie.succAbove j)).le, h.2⟩
  have hBoth : Pairwise fun p q : ξ => (footprint p).SeparatedBy (footprint q) (separation : ℤ) := by
    rintro ⟨r, p⟩ ⟨s, q⟩ hne
    by_cases he : r = s
    · subst s
      have hpq : p ≠ q := fun h => hne (by cases h; rfl)
      let V := (Q r.val).literalPorts_withBound ha (physicalRunAxis r.val).property upper (hWidth r.val)
      exact V.footprint_separated_from_same_face (Int.natCast_nonneg separation) (hSameRun r.val hpq)
    · have hOwner : S.assign r.val = S.assign s.val :=
        (Finset.mem_filter.mp r.property).2.trans (Finset.mem_filter.mp s.property).2.symm
      have hPair := S.protectedRun_reserves_projected_separated_sameBand direction Q hShort hClear
        hPositive hApart (fun h => he (Subtype.ext h)) hOwner
      have h₁ := hPair.mono_endpoints (A := footprint ⟨r, p⟩)
        (fun j => ⟨(nested ⟨r, p⟩ j).1, (nested ⟨r, p⟩ j).2.2⟩)
      exact (h₁.symm.mono_endpoints (A := footprint ⟨s, q⟩)
        (fun j => ⟨(nested ⟨s, q⟩ j).1, (nested ⟨s, q⟩ j).2.2⟩)).symm
  intro p q hne
  have hSep := hBoth (fun h => hne (e.injective h))
  change (projectedLatticeBox ((Q (e p).1.val).packet.port (e p).2) movie).SeparatedBy
    (projectedLatticeBox ((Q (e q).1.val).packet.port (e q).2) movie) (separation : ℤ) at hSep
  rw [← (hRead p).1, ← (hRead q).1] at hSep
  exact hSep





end ContinuousRectangleTilings.ScheduledDirectionalMovie

end

/-! Combine the actual ordinary and protected run sources at one band
face. Every geometric bound refers to the original port of its group. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (A : LiteralMoviePorts M movie face upper leftBound forward U)
  (B : LiteralMoviePorts M movie face upper rightBound forward V)

theorem disjoint_regions_of_orientedFootprints
    (hCross : ∀ p q, Disjoint (A.orientedParkingClip p).footprint.finsetCells
      (B.orientedParkingClip q).footprint.finsetCells) :
    Disjoint U V := by
  rw [← A.cover, ← B.cover]
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hv
  have hPA : movie.removeNth u ∈ (A.orientedParkingClip p).footprint.finsetCells := by
    rw [A.orientedParkingClip_footprint, HalfOpenLatticeBox.mem_finsetCells_iff]
    exact fun j => ((A.box p).mem_finsetCells_iff u).mp hp (movie.succAbove j)
  have hPB : movie.removeNth u ∈ (B.orientedParkingClip q).footprint.finsetCells := by
    rw [B.orientedParkingClip_footprint, HalfOpenLatticeBox.mem_finsetCells_iff]
    exact fun j => ((B.box q).mem_finsetCells_iff u).mp hq (movie.succAbove j)
  exact Finset.disjoint_left.mp (hCross p q) hPA hPB

theorem append_oriented_pairwise (hDis : Disjoint U V) (guard : ℤ)
    (hA : Pairwise fun p q => (A.orientedParkingClip p).footprint.SeparatedBy
      (A.orientedParkingClip q).footprint guard)
    (hB : Pairwise fun p q => (B.orientedParkingClip p).footprint.SeparatedBy
      (B.orientedParkingClip q).footprint guard)
    (hCross : ∀ p q, (A.orientedParkingClip p).footprint.SeparatedBy
      (B.orientedParkingClip q).footprint guard) :
    Pairwise fun p q => ((A.append B hDis).orientedParkingClip p).footprint.SeparatedBy
      ((A.append B hDis).orientedParkingClip q).footprint guard := by
  intro p q hne
  have hIndex : A.appendIndex B hDis p ≠ A.appendIndex B hDis q :=
    fun h => hne ((A.appendIndex B hDis).injective h)
  rw [A.append_orientedClip B hDis p, A.append_orientedClip B hDis q]
  cases hp : A.appendIndex B hDis p with
  | inl a =>
      cases hq : A.appendIndex B hDis q with
      | inl b => exact hA (fun h => hIndex (hp.trans ((congrArg Sum.inl h).trans hq.symm)))
      | inr b => exact hCross a b
  | inr a =>
      cases hq : A.appendIndex B hDis q with
      | inl b => exact (hCross b a).symm
      | inr b => exact hB (fun h => hIndex (hp.trans ((congrArg Sum.inr h).trans hq.symm)))

theorem append_oriented_geometry (hDis : Disjoint U V)
    (good : PeriodicMovieClip M movie → Prop)
    (hA : ∀ p, good (A.orientedParkingClip p)) (hB : ∀ p, good (B.orientedParkingClip p)) :
    ∀ p, good ((A.append B hDis).orientedParkingClip p) := by
  intro p
  rw [A.append_orientedClip B hDis p]
  cases A.appendIndex B hDis p with
  | inl q => exact hA q
  | inr q => exact hB q

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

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





theorem orientedParkingClip_contact_width (B : HalfOpenLatticeBox 3) (reserve pad : ℕ) (guard : ℤ)
    (hReserve : pad + (M : ℕ) ≤ reserve)
    (hProtect : ∀ p, EventStreamProtection B movie (T.box p) (T.normal p) reserve guard)
    (p : Fin T.count) :
    (T.orientedParkingClip p).footprint.NormalContactWidth B (T.orientedParkingClip p).normal (pad + (M : ℕ)) := by
  intro hContact
  exact (Int.ofNat_le.mpr hReserve).trans ((hProtect p).contactWidth _ (T.clipNormal_eq p) hContact)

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

/-! Check the ordinary and run source geometry on the exact clips
supplied to the same timed unary parking window. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray



namespace LiteralMoviePorts



theorem castFaceDirection_orientedClip {M : ℕ+} {movie : Fin 4} {face face' : ℤ} {upper bound : ℕ}
    {forward forward' : Bool} {U : Finset (Site 4)}
    (A : LiteralMoviePorts M movie face upper bound forward U)
    (hFace : face = face') (hDirection : forward = forward') (p : Fin A.count) :
    (A.castFaceDirection hFace hDirection).orientedParkingClip p = A.orientedParkingClip p := by
  subst forward'
  rfl

theorem append_unaryBatchGeometry {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper n m : ℕ}
    {forward : Bool} {U V : Finset (Site 4)}
    (A : LiteralMoviePorts M movie face upper n forward U)
    (R : LiteralMoviePorts M movie face upper m forward V) (hDis : Disjoint U V)
    {base : HalfOpenLatticeBox 3} {minimum rawBound clearance pad minimumPort separation far : ℕ}
    (hA : StationaryUnaryBatchGeometry base A.orientedParkingClip minimum rawBound clearance pad minimumPort separation far)
    (hR : StationaryUnaryBatchGeometry base R.orientedParkingClip minimum rawBound clearance pad minimumPort separation far)
    (hCross : ∀ p q, (A.orientedParkingClip p).footprint.SeparatedBy
      (R.orientedParkingClip q).footprint (separation : ℤ)) :
    StationaryUnaryBatchGeometry base (A.append R hDis).orientedParkingClip
      minimum rawBound clearance pad minimumPort separation far := by
  exact ⟨A.append_oriented_geometry R hDis
      (fun X => StationaryUnaryRod base X minimum rawBound clearance) hA.rod hR.rod,
    A.append_oriented_geometry R hDis
      (fun X => X.footprint.NormalContactWidth base X.normal (pad + (M : ℕ))) hA.contact hR.contact,
    A.append_oriented_geometry R hDis
      (fun X => ∀ j ≠ X.normal, (minimumPort : ℤ) ≤ X.footprint.upper j - X.footprint.lower j) hA.width hR.width,
    A.append_oriented_pairwise R hDis separation hA.pair hR.pair hCross,
    A.append_oriented_geometry R hDis
      (fun X => (far : ℤ) ≤ X.footprint.lower X.normal - base.lower X.normal ∨
        (far : ℤ) ≤ base.upper X.normal - X.footprint.upper X.normal) hA.farEnd hR.farEnd⟩

end LiteralMoviePorts
end ContinuousRectangleTilings.ProjectedArray

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray

variable {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {W : EventInterval} {reverse : Bool} {events : ℕ}
    {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3}
    (R : ActualOrdinaryBirth P M movie B W reverse compartments event mesh scale arrayGap width sourceBound
      arrayBound maxCuts reserve stationGuard guard physical stationary boxes exitKeys exitBoxes)

theorem unaryGeometry {minimum rawBound clearance pad minimumPort separation far : ℕ}
    (hMinM : minimum ≤ (M : ℕ)) (hMin : minimum ≤ width) (hBound : width + (M : ℕ) ≤ rawBound)
    (hClear : clearance ≤ reserve) (hGuard : (clearance : ℤ) ≤ guard) (hReserve : 0 < reserve)
    (hPad : pad + (M : ℕ) ≤ reserve) (hPort : minimumPort ≤ width) (hPair : (separation : ℤ) ≤ guard)
    (hFar : far ≤ stationGuard) :
    StationaryUnaryBatchGeometry B R.sources.orientedParkingClip
      minimum rawBound clearance pad minimumPort separation far := by
  exact ⟨R.sources.orientedParkingClip_ordinaryRod B minimum width rawBound clearance reserve guard
      hMinM hMin hBound hClear hGuard hReserve R.sourceWidth R.sourceWall,
    R.sources.orientedParkingClip_contact_width B reserve pad guard hPad R.sourceWall,
    fun p j hj => (Int.ofNat_le.mpr hPort).trans (R.sources.orientedParkingClip_short_lower width R.sourceWidth p j hj),
    fun _ _ h => (R.sourcePair h).lower_gap hPair,
    fun p => (R.orientedSource_farMargin p).imp ((Int.ofNat_le.mpr hFar).trans ·) ((Int.ofNat_le.mpr hFar).trans ·)⟩



theorem append_unaryGeometry {common runBound : ℕ} {runRegion : Finset (Site 4)} {κ : Type}
    (run : LiteralMoviePorts M movie (if reverse then W.lower else W.upper) common runBound (!reverse) runRegion)
    (hWidth : width + (M : ℕ) ≤ common)
    (owner : Fin run.count → κ) (runReserve : κ → HalfOpenLatticeBox 3)
    (hNest : ∀ q, (run.orientedParkingClip q).footprint.IsNestedIn (runReserve (owner q)))
    (hRunClear : ∀ p q, (R.sources.footprint p).SeparatedBy (runReserve q) (stationGuard : ℤ))
    {minimum rawBound clearance pad minimumPort separation far : ℕ}
    (hPairGap : separation ≤ stationGuard)
    (hA : StationaryUnaryBatchGeometry B R.sources.orientedParkingClip minimum rawBound clearance pad minimumPort separation far)
    (hR : StationaryUnaryBatchGeometry B run.orientedParkingClip minimum rawBound clearance pad minimumPort separation far) :
    let exterior := R.sources.weakenBounds hWidth (show sourceBound ≤ sourceBound from le_rfl)
    ∃ hDis : Disjoint R.ports runRegion,
      StationaryUnaryBatchGeometry B (exterior.append run hDis).orientedParkingClip
        minimum rawBound clearance pad minimumPort separation far ∧
      (∀ p q, (R.sources.orientedParkingClip p).footprint.SeparatedBy
        (run.orientedParkingClip q).footprint (stationGuard : ℤ)) := by
  intro exterior
  have hClips : exterior.orientedParkingClip = R.sources.orientedParkingClip :=
    funext (R.sources.weakenBounds_orientedClip hWidth le_rfl)
  have hCross (p : Fin R.sources.count) (q : Fin run.count) :
      (R.sources.orientedParkingClip p).footprint.SeparatedBy (run.orientedParkingClip q).footprint (stationGuard : ℤ) :=
    ((hRunClear p (owner q)).symm.mono_endpoints
      (fun j => ⟨(hNest q j).1, (hNest q j).2.2⟩)).symm
  have hMixed (p : Fin exterior.count) (q : Fin run.count) :
      (exterior.orientedParkingClip p).footprint.SeparatedBy (run.orientedParkingClip q).footprint (stationGuard : ℤ) := by
    rw [hClips]
    exact hCross p q
  have hDis := exterior.disjoint_regions_of_orientedFootprints run
    (fun p q => (hMixed p q).disjoint_finsetCells (Int.natCast_nonneg _))
  have hExterior : StationaryUnaryBatchGeometry B exterior.orientedParkingClip
      minimum rawBound clearance pad minimumPort separation far := hClips.symm ▸ hA
  exact ⟨hDis, exterior.append_unaryBatchGeometry run hDis hExterior hR
    (fun p q => (hMixed p q).lower_gap (Int.ofNat_le.mpr hPairGap)), hCross⟩

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))
  (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
  (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
  (b : Finset (PhysicalMovieEvent ι))



theorem protectedRunBatch_exact_reserve
    (W : ScheduledMovieRealization S) (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    let r := S.protectedRunBatchAssignedOwner direction Q ha upper hWidth hDis b W p
    (T.box p).IsNestedIn (W.runFootprint r.val).reserve ∧
      (T.orientedParkingClip p).footprint.IsNestedIn (W.eventRunBase r.val) := by
  intro T r
  have h := S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p
  change (T.box p).IsNestedIn (W.physicalBox r.val.val) ∧
    (T.orientedParkingClip p).footprint.IsNestedIn (projectedLatticeBox (W.physicalBox r.val.val) movie) at h
  rw [W.physicalBox_eq_run r.val] at h
  exact h



theorem protectedRunBatch_unaryBatchGeometry
    {g0 B0 G minimum rawBound clearance pad minimumPort separation far : ℕ}
    (hGeom : ∀ q ∈ I, DirectionalHoleAdmissible A (B q) movie M g0 B0 G (kind q))
    (hUpper : upper ≤ rawBound) (hClear : clearance ≤ g0) (hBuffer : clearance ≤ buffer)
    (hBufferPos : 0 < buffer) (hMinimum : minimum ≤ a) (hPort : minimumPort ≤ a)
    (hPad : pad + (M : ℕ) ≤ a)
    (hNormal : ∀ r p, (a : ℤ) ≤ ((Q r).packet.port p).upper (physicalRunAxis r).val -
      ((Q r).packet.port p).lower (physicalRunAxis r).val)
    (hMargin : ∀ r p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
      (clearance : ℤ) ≤ ((Q r).packet.port p).lower j - A.lower j ∧
      (clearance : ℤ) ≤ A.upper j - ((Q r).packet.port p).upper j)
    (hFar : far ≤ buffer)
    (hPair : let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
      Pairwise fun p q => (T.orientedParkingClip p).footprint.SeparatedBy
        (T.orientedParkingClip q).footprint (separation : ℤ)) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    StationaryUnaryBatchGeometry (projectedLatticeBox A movie) T.orientedParkingClip
      minimum rawBound clearance pad minimumPort separation far := by
  intro T
  have h := S.protectedRunBatch_unary_geometry direction Q ha upper hWidth hDis b
    hGeom hUpper hClear hBuffer hBufferPos hMinimum hPort hPad hNormal hMargin
  refine ⟨fun p => (h p).1, fun p _ => (h p).2.1, fun p => (h p).2.2, hPair, ?_⟩
  intro p C
  let k := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  let X := S.protectedRunPortClip direction Q ha upper hWidth k
  have hClip : X = T.asPeriodicMovieClip p := S.protectedRunBatchGlobalKey_clip direction Q ha upper hWidth hDis b p
  have hEnds := S.protectedRunPortClip_far_normal_endpoint direction Q ha upper hWidth k
  change (buffer : ℤ) ≤ X.normalStart - A.lower X.axis ∨
    (buffer : ℤ) ≤ A.upper X.axis - (X.normalStart + (X.normalLength : ℤ)) at hEnds
  rw [X.normalLength_cast] at hEnds
  simp only [PeriodicMovieClip.normalStart, PeriodicMovieClip.axis, add_sub_cancel] at hEnds
  rw [hClip] at hEnds
  exact hEnds.imp ((Int.ofNat_le.mpr hFar).trans ·) ((Int.ofNat_le.mpr hFar).trans ·)

theorem protectedRunBatch_append_actualOrdinaryBirth
    {σ υ : Type} {V : EventInterval} {reverse : Bool} {events : ℕ}
    {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset υ} {exitBoxes : υ → HalfOpenLatticeBox 3}
    (W : ScheduledMovieRealization S) (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    (birth : LiteralCohortTags.ActualOrdinaryBirth P M movie (projectedLatticeBox A movie) V reverse compartments event
      mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard guard
      W.wrappedPhysical stationary boxes exitKeys exitBoxes)
    (hFace : (if direction b then (S.band b).upper else (S.band b).lower) =
      if reverse then V.lower else V.upper) (hDirection : direction b = !reverse)
    (hUpper : width + (M : ℕ) ≤ upper)
    (hClear : ∀ p (r : ↥(W.eventAssignedRuns b)), (birth.sources.footprint p).SeparatedBy
      (W.eventRunBase r.val) (stationGuard : ℤ))
    {minimum rawBound clearance pad minimumPort separation far : ℕ}
    (hPairGap : separation ≤ stationGuard)
    (hBirth : StationaryUnaryBatchGeometry (projectedLatticeBox A movie) birth.sources.orientedParkingClip
      minimum rawBound clearance pad minimumPort separation far)
    (hRun : let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
      StationaryUnaryBatchGeometry (projectedLatticeBox A movie) T.orientedParkingClip
        minimum rawBound clearance pad minimumPort separation far) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    let run := T.castFaceDirection hFace hDirection
    let exterior := birth.sources.weakenBounds hUpper (show sourceBound ≤ sourceBound from le_rfl)
    ∃ hDisjoint : Disjoint birth.ports (S.protectedRunSourceRegion direction Q b),
      StationaryUnaryBatchGeometry (projectedLatticeBox A movie) (exterior.append run hDisjoint).orientedParkingClip
        minimum rawBound clearance pad minimumPort separation far ∧
      (∀ p q, (birth.sources.orientedParkingClip p).footprint.SeparatedBy
        (T.orientedParkingClip q).footprint (stationGuard : ℤ)) := by
  intro T run exterior
  have hClip : run.orientedParkingClip = T.orientedParkingClip := funext (T.castFaceDirection_orientedClip hFace hDirection)
  let owner := S.protectedRunBatchAssignedOwner direction Q ha upper hWidth hDis b W
  have hNest (p : Fin run.count) : (run.orientedParkingClip p).footprint.IsNestedIn (W.eventRunBase (owner p).val) := by
    rw [hClip]
    exact (S.protectedRunBatch_exact_reserve direction Q ha upper hWidth hDis b W hReserve p).2
  have hR : StationaryUnaryBatchGeometry (projectedLatticeBox A movie) run.orientedParkingClip
      minimum rawBound clearance pad minimumPort separation far := hClip.symm ▸ hRun
  obtain ⟨hApart, hShape, hCross⟩ := birth.append_unaryGeometry run hUpper owner
    (fun r => W.eventRunBase r.val) hNest hClear hPairGap hBirth hR
  exact ⟨hApart, hShape, by simpa only [hClip] using hCross⟩

end ContinuousRectangleTilings.ScheduledDirectionalMovie

end

/-! Join the actual chart outlets and original protected-run outlets at
their common literal face. The joined source family retains its clock,
owner, early stock widths, and late cross-family clearance. -/
set_option autoImplicit false
set_option maxHeartbeats 13500000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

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
  (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L))







theorem exists_ordinarySourceBatch_p2mProof_e9cea03300d6
    {σ υ : Type} {reverse : Bool} {c : Finset (PhysicalMovieEvent ι)}
    {event : Fin (ActualOutsideMovieScalars.eventSlots K)} {stationary : Finset (Site 3)}
    {boxes : σ → HalfOpenLatticeBox 3} {exitKeys : Finset υ} {exitBoxes : υ → HalfOpenLatticeBox 3}
    (birth : ActualOrdinaryBirth P M movie (projectedLatticeBox A movie) (S.band c) reverse V.grid.room event
      L.ordinary.mesh U.scale L.ordinary.arrayGap U.ordinaryWidth
      (4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2) L.D.ordinary.arrayBound
      (2 * L.D.ordinary.maxPorts) L.D.ordinary.reserve L.stationGuard L.D.ordinary.guard
      W.wrappedPhysical stationary boxes exitKeys exitBoxes)
    (hDir : S.towardCollector c = !reverse)
    (hClear : ∀ p (r : ↥(W.eventAssignedRuns c)), (birth.sources.footprint p).SeparatedBy
      (W.eventRunBase r.val) (L.stationGuard : ℤ))
    (hOrdRod : stockRodMinimum U U.bankMinimum ≤ U.ordinaryWidth)
    (hRodBuffer : stockRodClearance U U.bankMinimum ≤ L.runBuffer)
    (hGuard : U.cap.separation ≤ L.stationGuard)
    (hShort : L.machine.schedule.maxWidth K B0 + U.floor.bottom + top ≤ clearance)
    (hApart : U.cap.separation + L.machine.schedule.expansion B0 + L.machine.schedule.expansion B0 ≤ clearance) :
    let rawRun := V.ordinaryRunBatch pack c
    let reverseFace : (if S.towardCollector c then (S.band c).upper else (S.band c).lower) =
        if reverse then (S.band c).lower else (S.band c).upper := by rw [hDir]; cases reverse <;> rfl
    let run := rawRun.castFaceDirection reverseFace hDir
    let exterior := birth.sources.weakenBounds U.raw_ordinary (show _ ≤ _ from le_rfl)
    ∃ hDis : Disjoint birth.ports (S.protectedRunSourceRegion S.towardCollector pack.source c),
      let joined := exterior.append run hDis
      joined.count ≤ forwardPorts (L := L) ∧
      StationaryUnaryBatchGeometry (projectedLatticeBox A movie) joined.orientedParkingClip
        (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
        U.cap.phasePad U.machine.terminalWidth U.cap.separation L.machine.budget.numerics.sourceGuard := by
  intro rawRun reverseFace run exterior
  have hCapPair : U.cap.separation ≤ U.sourceGuard :=
    ((le_max_right _ _).trans U.cap_guard).trans ((le_max_right _ _).trans U.source_guard)
  have hRodClear : stockRodClearance U U.bankMinimum ≤ U.sourceGuard :=
    max_le U.bank_source_guard (max_le U.cap_clearance U.machine_clearance)
  have hRodM : stockRodMinimum U U.bankMinimum ≤ (M : ℕ) :=
    max_le U.bank_period (max_le U.cap_rod_period U.machine_rod_period)
  have hRunRod : stockRodMinimum U U.bankMinimum ≤ W.minSide := by
    rw [V.runSide]
    exact hRodM.trans (by have h := U.cap_run_wall; omega)
  have hRunTerm : U.machine.terminalWidth ≤ W.minSide := V.runSide.symm ▸ U.terminal_run
  have hRunPad : U.cap.phasePad + (M : ℕ) ≤ W.minSide :=
    V.runSide.symm ▸ (le_max_right _ _).trans U.cap_run_wall
  have hPad : U.cap.phasePad + (M : ℕ) ≤ L.D.ordinary.reserve :=
    L.ordinaryReserve.symm ▸ (le_max_right _ _).trans U.cap_ordinary_wall
  have hBirth : StationaryUnaryBatchGeometry (projectedLatticeBox A movie) birth.sources.orientedParkingClip
      (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
      U.cap.phasePad U.machine.terminalWidth U.cap.separation L.machine.budget.numerics.sourceGuard := by
    refine birth.unaryGeometry hRodM hOrdRod U.raw_ordinary ?_ ?_ ?_ hPad U.terminal_ordinary ?_ L.guard_stock
    · rw [L.ordinaryReserve]
      exact hRodClear.trans U.reserve_guard
    · rw [L.ordinaryGuard]
      exact Int.ofNat_le.mpr hRodClear
    · exact (Nat.add_pos_right U.cap.phasePad M.pos).trans_le hPad
    · rw [L.ordinaryGuard]
      exact Int.ofNat_le.mpr hCapPair
  have hPositive (p : ι) (hp : p ∈ I) : (B p).lower movie < (B p).upper movie :=
    sub_pos.mp ((Int.natCast_pos.mpr U.early.minimum_pos).trans_le ((V.geom p hp).minimum_width movie))
  have hRunPair := S.protectedRunBatch_pairwise_oriented_clear S.towardCollector pack.source V.runSidePositive
    U.machine.rawBound pack.width (runReserveApart pack) c hShort (by simpa only [V.expansion] using hApart)
    hPositive V.separated
    (fun r _ _ hn => (pack.pair r hn).lower_gap (Int.ofNat_le.mpr (hCapPair.trans U.run_guard)))
  have hRun : StationaryUnaryBatchGeometry (projectedLatticeBox A movie) rawRun.orientedParkingClip
      (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
      U.cap.phasePad U.machine.terminalWidth U.cap.separation L.machine.budget.numerics.sourceGuard :=
    S.protectedRunBatch_unaryBatchGeometry S.towardCollector pack.source V.runSidePositive U.machine.rawBound
      pack.width (runReserveApart pack) c V.geom le_rfl (hRodClear.trans U.physical_guard)
      hRodBuffer L.runBuffer_pos hRunRod hRunTerm hRunPad pack.normal
      (fun r p j hAxis hMovie => ⟨(Int.ofNat_le.mpr (hRodClear.trans U.run_guard)).trans (pack.transverse r p j hAxis hMovie).1,
        (Int.ofNat_le.mpr (hRodClear.trans U.run_guard)).trans (pack.transverse r p j hAxis hMovie).2⟩)
      L.guard_buffer hRunPair
  have hReserve (r : PhysicalRunIndex I kind) : (W.packet r).reserve = (pack.source r).packet.reserve := by rw [pack.packet_eq r]
  obtain ⟨hDis, hJoin, _⟩ := S.protectedRunBatch_append_actualOrdinaryBirth S.towardCollector pack.source V.runSidePositive
    U.machine.rawBound pack.width (runReserveApart pack) c W hReserve birth reverseFace hDir U.raw_ordinary hClear hGuard hBirth hRun
  refine ⟨hDis, ?_, hJoin⟩
  have hOrdCount : birth.sources.count ≤ 4 * K * max (2 * L.D.ordinaryBound) 2 :=
    birth.sources.count_le.trans (by rw [L.ordinaryCount])
  have hRunCount : run.count ≤ K * U.early.runCount :=
    run.count_le.trans (by rw [V.runCount]; exact Nat.mul_le_mul_right U.early.runCount V.card_le)
  exact (Nat.add_le_add hOrdCount hRunCount).trans (by
    simp only [forwardPorts, ActualOutsideMovieScalars.portsPerCell, ActualDirectionalCountedSources.sizing]
    omega)

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_ordinarySourceBatch_p2mProof_e9cea03300d6 := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_ordinarySourceBatch_p2mProof_e9cea03300d6
