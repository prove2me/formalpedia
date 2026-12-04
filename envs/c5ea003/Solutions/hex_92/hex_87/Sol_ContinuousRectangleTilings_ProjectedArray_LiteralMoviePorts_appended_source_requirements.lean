-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.appended_source_requirements
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:53:23.041681+00:00
-- url     : https://prove2.me/submissions/724b2742-b9dd-4164-a76b-8e255c2ad009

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
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_a4.hex_4e.Def_RectangleTilingsProtectedRunBatchReadback
import Definitions.hex_97.hex_33.Def_RectangleTilingsProtectedRunBatchParkingKeys
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_b4.hex_03.Def_RectangleTilingsLiteralMoviePortAppend
import Definitions.hex_24.hex_ec.Def_RectangleTilingsOrdinarySourcePartition
import Definitions.hex_0d.hex_dc.Def_RectangleTilingsRecodingSourceClearance
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_d4.hex_f0.Def_RectangleTilingsEventRecodingProjectedCharge
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_36.hex_7e.Def_RectangleTilingsOutsideCellParkingMask
import Definitions.hex_4b.hex_45.Def_RectangleTilingsExtendLocalParking
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_2c.hex_8c.Def_RectangleTilingsActualScheduledParkingConnectors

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

/-! The normal and movie descriptions of literal outgoing ports coincide. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ}
variable {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}





theorem movieWidth_pos_le (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    0 < S.movieWidth p ∧ S.movieWidth p ≤ upper := by
  obtain ⟨hPos, hLe⟩ := S.transverse p movie (S.normal_ne p).symm
  rw [← S.movieWidth_cast p] at hPos hLe
  exact ⟨by exact_mod_cast hPos, Int.ofNat_le.mp hLe⟩















end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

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





end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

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

/-! The ordinary exterior ports and already wrapped run ports retain
their two original labels in the common unary parking window. -/

set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (A : LiteralMoviePorts M movie face upper leftBound forward U)
  (B : LiteralMoviePorts M movie face upper rightBound forward V)
  (hDis : Disjoint U V)



theorem compositeLeft_read (p : Fin (A.append B hDis).count) :
    p ∈ A.compositeLeft B hDis ↔ ∃ q, A.appendIndex B hDis p = .inl q := by
  simp only [compositeLeft, Finset.mem_filter, Finset.mem_univ, true_and]

theorem compositeRight_read (p : Fin (A.append B hDis).count) :
    p ∉ A.compositeLeft B hDis ↔ ∃ q, A.appendIndex B hDis p = .inr q := by
  rw [A.compositeLeft_read B hDis]
  cases A.appendIndex B hDis p <;> simp

theorem compositeLeft_biUnion {α : Type} (region : PeriodicMovieClip M movie → Finset α) :
    (A.compositeLeft B hDis).biUnion (fun p => region ((A.append B hDis).orientedParkingClip p)) =
      Finset.univ.biUnion (fun p => region (A.orientedParkingClip p)) := by
  let e := A.appendIndex B hDis
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A.compositeLeft_read B hDis,
    A.append_orientedClip B hDis]
  constructor
  · rintro ⟨p, ⟨q, he⟩, hp⟩
    exact ⟨q, by simpa only [he, Sum.elim_inl] using hp⟩
  · rintro ⟨q, hq⟩
    have he : e (e.symm (.inl q)) = .inl q := e.apply_symm_apply _
    refine ⟨e.symm (.inl q), ⟨q, he⟩, ?_⟩
    change u ∈ region (Sum.elim A.orientedParkingClip B.orientedParkingClip (e (e.symm (.inl q))))
    simpa only [he, Sum.elim_inl] using hq

theorem orientedParkingClip_cover : Finset.univ.biUnion (fun p => (A.orientedParkingClip p).movieCells) =
    if forward then U else reflectRegion movie 0 U := by
  by_cases h : forward = true
  · rw [if_pos h]
    refine (Finset.biUnion_congr rfl (fun p _ => ?_)).trans A.cover
    rw [A.orientedParkingClip_region, if_pos h]
  · rw [if_neg h]
    calc
      _ = Finset.univ.biUnion (fun p => reflectRegion movie 0 (A.box p).finsetCells) := by
        apply Finset.biUnion_congr rfl
        intro p _
        rw [A.orientedParkingClip_region, if_neg h]
      _ = _ := by
        rw [← reflectRegion_biUnion]
        exact congrArg (reflectRegion movie 0) A.cover

namespace OrientedUnaryParkingPlan

variable {P : Finset (Box 4)} {κ : Type} {D : HalfOpenLatticeBox 3}
  {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {park : EventInterval}
  {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
  {T : LiteralMoviePorts M movie face upper leftBound forward U}
  (Q : OrientedUnaryParkingPlan (P := P) T D J O park arrival gap margin minWidth slotNeed)

theorem before_parking_is_source (p : Fin T.count) (u : Site 4) (hTime : u movie < park.lower) :
    u ∈ (Q.steps.X ⟨p, Finset.mem_univ _⟩).cells ↔ u ∈ (T.orientedParkingClip p).movieCells := by
  let X := Q.steps.X ⟨p, Finset.mem_univ _⟩
  have hClip : X.outgoing = T.orientedParkingClip p := Q.steps.sourceExact _
  have hCut : X.cut = park.lower := by rw [StraightMovieBridge.cut, hClip]; exact Q.source_end p
  have ho := X.ordered
  change X.cut ≤ X.arrival at ho
  have hw := Int.natCast_nonneg X.arrivalWidth
  have hEnd : u movie < X.arrival + ((X.arrivalWidth : ℕ) : ℤ) := by omega
  change u ∈ X.cells ↔ _
  rw [X.movieCells_mem, PeriodicMovieClip.movieCells, mem_extrudedRegion, hClip, Q.source_end p]
  simp only [hTime, hEnd, true_and]

end OrientedUnaryParkingPlan
end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! A protected run's input belongs to the same actual wrapper that is
released at recoding. Both the full clip and projected footprint retain
this ownership when the right chronology is reflected. -/

set_option autoImplicit false
set_option maxHeartbeats 6600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper bound forward U)

theorem orientedParkingClip_pos (p : Fin T.count) : 0 < (T.orientedParkingClip p).width :=
  (T.movieWidth_pos_le p).1

theorem orientedParkingClip_inside_of_cells (p : Fin T.count) (V : EventInterval) (base : Finset (Site 3))
    (hRegion : (T.orientedParkingClip p).movieCells ⊆ extrudedRegion movie V.lower V.width base) :
    (T.orientedParkingClip p).footprint.finsetCells ⊆ base := by
  intro u hu
  let X := T.orientedParkingClip p
  have hx : movie.insertNth X.start u ∈ X.movieCells := by
    rw [PeriodicMovieClip.movieCells, mem_extrudedRegion]
    simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    exact ⟨le_rfl, lt_add_of_pos_right X.start (Int.natCast_pos.mpr (T.orientedParkingClip_pos p)), hu⟩
  have h := ((mem_extrudedRegion _ _ _ _ _).mp (hRegion hx)).2.2
  rwa [Fin.removeNth_insertNth] at h

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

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



end ContinuousRectangleTilings.ScheduledDirectionalMovie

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

/-! Read the actual source requirements for one ordinary recoding from
its two literal emitted families. Run-owned sources remain in the
physical wrapper and the exterior sources occur once in the mask. -/

set_option autoImplicit false
set_option maxHeartbeats 7100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie face upper leftBound forward U)
  (run : LiteralMoviePorts M movie face upper rightBound forward V)
  (hDis : Disjoint U V)

theorem appended_source_requirements_p2mProof_4963db44179f
    {P : Finset (Box 4)} {κ : Type} {B : HalfOpenLatticeBox 3} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {park : EventInterval} {arrival : ℤ}
    {gap margin minWidth slotNeed : ℕ}
    (Q : OrientedUnaryParkingPlan (P := P) (ordinary.append run hDis) B J obstacle park arrival gap margin minWidth slotNeed)
    (birth : EventInterval) (hCut : birth.upper = park.lower) (physical : Finset (Site 4))
    (native prior released : Finset (Site 3))
    (hExterior : (if forward then U else reflectRegion movie 0 U) ⊆ extrudedRegion movie birth.lower birth.width B.finsetCells)
    (hExteriorApart : ∀ p : Fin ordinary.count, Disjoint (ordinary.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released))
    (hReleased : released ⊆ B.finsetCells \ (native ∪ prior))
    (hRunCells : ∀ p : Fin run.count, (run.orientedParkingClip p).movieCells ⊆ physical)
    (hRunFoot : ∀ p : Fin run.count, (run.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hStarts : ∀ p : Fin run.count, birth.lower ≤ (run.orientedParkingClip p).start) :
    let T := ordinary.append run hDis
    let external := ordinary.compositeLeft run hDis
    (∀ p, birth.lower ≤ (T.orientedParkingClip p).start) ∧
    (∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ B.finsetCells) ∧
    (∀ p ∈ external, (T.orientedParkingClip p).movieCells ⊆ extrudedRegion movie birth.lower birth.width B.finsetCells) ∧
    (∀ p : Fin T.count, p ∉ external →
      (Q.steps.X ⟨p, Finset.mem_univ _⟩).cells ∩ extrudedRegion movie birth.lower birth.width B.finsetCells ⊆ physical) ∧
    (∀ p : Fin T.count, p ∉ external → (T.orientedParkingClip p).footprint.finsetCells ⊆ released) ∧
    Disjoint released (external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells)) ∧
    released ∪ external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells) ⊆
      B.finsetCells \ (native ∪ prior) ∧
    external.biUnion (fun p => (T.orientedParkingClip p).movieCells) = if forward then U else reflectRegion movie 0 U := by
  intro T external
  have hSect (p : Fin ordinary.count) : (ordinary.orientedParkingClip p).movieCells ⊆
      extrudedRegion movie birth.lower birth.width B.finsetCells := by
    intro u hu
    apply hExterior
    rw [← ordinary.orientedParkingClip_cover]
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩
  have hBase (p : Fin ordinary.count) : (ordinary.orientedParkingClip p).footprint.finsetCells ⊆ B.finsetCells :=
    ordinary.orientedParkingClip_inside_of_cells p birth B.finsetCells (hSect p)
  have hStart (p : Fin ordinary.count) : birth.lower ≤ (ordinary.orientedParkingClip p).start := by
    let clip := ordinary.orientedParkingClip p
    let x : Site 4 := movie.insertNth (α := fun _ => ℤ) clip.start clip.footprint.lower
    have hu : x ∈ clip.movieCells := by
      rw [PeriodicMovieClip.movieCells, mem_extrudedRegion]
      simp only [x, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
      refine ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr (ordinary.orientedParkingClip_pos p)), ?_⟩
      exact (clip.footprint.mem_finsetCells_iff _).mpr
        (fun j => ⟨le_rfl, ordinary.orientedParkingClip_positive p j⟩)
    simpa only [x, Fin.insertNth_apply_same] using ((mem_extrudedRegion _ _ _ _ _).mp (hSect p hu)).1
  have hX (p : Fin T.count) (h : p ∈ external) : ∃ q : Fin ordinary.count,
      T.orientedParkingClip p = ordinary.orientedParkingClip q := by
    obtain ⟨q, hq⟩ := (ordinary.compositeLeft_read run hDis p).mp h
    exact ⟨q, by simp only [T, ordinary.append_orientedClip run hDis, hq, Sum.elim_inl]⟩
  have hY (p : Fin T.count) (h : p ∉ external) : ∃ q : Fin run.count,
      T.orientedParkingClip p = run.orientedParkingClip q := by
    obtain ⟨q, hq⟩ := (ordinary.compositeRight_read run hDis p).mp h
    exact ⟨q, by simp only [T, ordinary.append_orientedClip run hDis, hq, Sum.elim_inr]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ordinary.append_oriented_geometry run hDis (fun clip => birth.lower ≤ clip.start) hStart hStarts
  · exact ordinary.append_oriented_geometry run hDis (fun clip => clip.footprint.finsetCells ⊆ B.finsetCells)
      hBase (fun p => (hRunFoot p).trans (hReleased.trans Finset.sdiff_subset))
  · intro p hp
    obtain ⟨q, hq⟩ := hX p hp
    rw [hq]
    exact hSect q
  · intro p hp u hu
    obtain ⟨q, hq⟩ := hY p hp
    obtain ⟨hx, hv⟩ := Finset.mem_inter.mp hu
    have ht := ((mem_extrudedRegion _ _ _ _ _).mp hv).2.1
    have hWidth := birth.width_cast
    have hV : u movie < park.lower := by omega
    have hs := (Q.before_parking_is_source p u hV).mp hx
    change u ∈ (T.orientedParkingClip p).movieCells at hs
    rw [hq] at hs
    exact hRunCells q hs
  · intro p hp
    obtain ⟨q, hq⟩ := hY p hp
    rw [hq]
    exact hRunFoot q
  · apply Finset.disjoint_left.mpr
    intro u hu hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, hq⟩ := hX p hp
    rw [hq] at hx
    exact Finset.disjoint_left.mp (hExteriorApart q) hx (Finset.mem_union_right _ hu)
  · refine Finset.union_subset hReleased (Finset.biUnion_subset.mpr ?_)
    intro p hp u hu
    obtain ⟨q, hq⟩ := hX p hp
    rw [hq] at hu
    exact Finset.mem_sdiff.mpr ⟨hBase q hu, fun hm => Finset.disjoint_left.mp (hExteriorApart q) hu (Finset.mem_union_left _ hm)⟩
  · ext u
    have hOne := Finset.ext_iff.mp (ordinary.compositeLeft_biUnion run hDis PeriodicMovieClip.movieCells) u
    have hTwo := Finset.ext_iff.mp ordinary.orientedParkingClip_cover u
    simp only [T, external, Finset.mem_biUnion] at hOne hTwo ⊢
    exact hOne.trans hTwo

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.appended_source_requirements_p2mProof_4963db44179f := @ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.appended_source_requirements_p2mProof_4963db44179f
