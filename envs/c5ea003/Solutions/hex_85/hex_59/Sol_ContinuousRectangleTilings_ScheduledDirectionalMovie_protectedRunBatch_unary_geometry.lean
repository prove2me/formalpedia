-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledDirectionalMovie.protectedRunBatch_unary_geometry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:13:50.479994+00:00
-- url     : https://prove2.me/submissions/2a8b97e7-f317-4801-bdab-5649167bef54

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
import Definitions.hex_4b.hex_1b.Def_RectangleTilingsGlobalProtectedRunClips
import Definitions.hex_97.hex_33.Def_RectangleTilingsProtectedRunBatchParkingKeys
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_a4.hex_4e.Def_RectangleTilingsProtectedRunBatchReadback
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_55.hex_e9.Def_RectangleTilingsRealizedRunSourceBatches
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_a1.hex_35.Def_RectangleTilingsActualRunSourcePorts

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















end ScheduledDirectionalMovie
end ContinuousRectangleTilings

end

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ContinuousRectangleTilings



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



end ScheduledDirectionalMovie
end ContinuousRectangleTilings

end

/-! The literal routed run batch satisfies the same unary stock geometry as
the exterior sources. Width and contact bounds use the early run floor. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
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
  (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
  (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
  (b : Finset (PhysicalMovieEvent ι))

theorem protectedRunBatch_unary_geometry_p2mProof_a9961e240ecf {g0 B0 G minimum rawBound clearance pad minimumPort : ℕ}
    (hGeom : ∀ q ∈ I, DirectionalHoleAdmissible A (B q) movie M g0 B0 G (kind q))
    (hUpper : upper ≤ rawBound) (hClear : clearance ≤ g0) (hBuffer : clearance ≤ buffer)
    (hBufferPos : 0 < buffer) (hMinimum : minimum ≤ a) (hPort : minimumPort ≤ a)
    (hPad : pad + (M : ℕ) ≤ a)
    (hNormal : ∀ r p, (a : ℤ) ≤ ((Q r).packet.port p).upper (physicalRunAxis r).val -
      ((Q r).packet.port p).lower (physicalRunAxis r).val)
    (hMargin : ∀ r p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
      (clearance : ℤ) ≤ ((Q r).packet.port p).lower j - A.lower j ∧
      (clearance : ℤ) ≤ A.upper j - ((Q r).packet.port p).upper j)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    let x := T.orientedParkingClip p
    let base := projectedLatticeBox A movie
    StationaryUnaryRod base x minimum rawBound clearance ∧
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ x.footprint.upper x.normal - x.footprint.lower x.normal ∧
      ∀ j ≠ x.normal, (minimumPort : ℤ) ≤ x.footprint.upper j - x.footprint.lower j := by
  intro T x base
  let k := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  let r := k.1.val
  let n := (physicalRunAxis r).val
  let R := Q r
  let port := R.packet.port k.2
  have hBox : T.box p = port := by
    have h := S.protectedRunBatchGlobalKey_box direction Q ha upper hWidth hDis b p
    exact h.symm.trans
      ((R.literalPorts_withBound ha (physicalRunAxis r).property upper (hWidth r)).asPeriodicMovieClip_box k.2)
  have hAxis : movie.succAbove x.normal = n := by
    change movie.succAbove (T.clipNormal p) = n
    exact (T.clipNormal_eq p).trans
      ((S.protectedRunBatchGlobalKey_axis direction Q ha upper hWidth hDis b p).symm.trans
        (S.protectedRunPortClip_axis direction Q ha upper hWidth k))
  have hDim (j : Fin 3) : x.footprint.lower j = port.lower (movie.succAbove j) ∧
      x.footprint.upper j = port.upper (movie.succAbove j) := by
    change (T.box p).lower (movie.succAbove j) = _ ∧ (T.box p).upper (movie.succAbove j) = _
    rw [hBox]
    exact ⟨rfl, rfl⟩
  have hNDim : x.footprint.lower x.normal = port.lower n ∧ x.footprint.upper x.normal = port.upper n := by
    simpa only [hAxis] using hDim x.normal
  have hShort (j : Fin 3) (hj : j ≠ x.normal) : movie.succAbove j ≠ n :=
    fun h => hj (Fin.succAbove_right_injective (h.trans hAxis.symm))
  have hPos (j : Fin 4) : port.lower j < port.upper j := by
    by_cases h : j = n
    · subst j
      exact (R.normal_periodic k.2).1
    · exact sub_pos.mp ((Int.natCast_pos.mpr ha).trans_le (R.packet.port_minimum k.2 j h))
  have hNest (j : Fin 4) : A.lower j ≤ port.lower j ∧ port.upper j ≤ A.upper j := by
    have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos (R.packet.port_in_reserve k.2) j
    have hA := R.packet.geometry.in_ambient j
    exact ⟨hA.1.trans h.1, h.2.trans hA.2.2⟩
  have hWShort (j : Fin 3) (hj : j ≠ x.normal) : (a : ℤ) ≤ x.footprint.upper j - x.footprint.lower j := by
    rw [(hDim j).1, (hDim j).2]
    exact R.packet.port_minimum k.2 _ (hShort j hj)
  have hWNormal : (a : ℤ) ≤ x.footprint.upper x.normal - x.footprint.lower x.normal := by
    rw [hNDim.1, hNDim.2]
    exact hNormal r k.2
  have hPhysical :
      ( (B r.val).lower n = A.lower n ∨ (g0 : ℤ) ≤ (B r.val).lower n - A.lower n) ∧
      ( (B r.val).upper n = A.upper n ∨ (g0 : ℤ) ≤ A.upper n - (B r.val).upper n) := by
    have h := hGeom r.val r.property.1
    have hEq : kind r.val = .baseRun n (physicalRunAxis r).property := physicalRunAxis_kind r
    rw [hEq] at h
    have hh := h.boundary_gaps n
    have hNe : n ≠ movie := (physicalRunAxis r).property
    simpa [DirectionalHoleKind.requiredGap, hNe] using hh
  have hEnds :
      (port.lower n = (B r.val).lower n ∨ (buffer : ℤ) ≤ port.lower n - (B r.val).lower n) ∧
      (port.upper n = (B r.val).upper n ∨ (buffer : ℤ) ≤ (B r.val).upper n - port.upper n) :=
    R.boundary_ports k.2
  have hOwner := (hGeom r.val r.property.1).nested n
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (Int.ofNat_le.mpr hPad).trans hWNormal,
    fun j hj => (Int.ofNat_le.mpr hPort).trans (hWShort j hj)⟩
  · intro j
    change A.lower (movie.succAbove j) ≤ x.footprint.lower j ∧
      x.footprint.lower j ≤ x.footprint.upper j ∧ x.footprint.upper j ≤ A.upper (movie.succAbove j)
    rw [(hDim j).1, (hDim j).2]
    exact ⟨(hNest _).1, (hPos _).le, (hNest _).2⟩
  · intro j
    by_cases hj : j = x.normal
    · subst j
      exact (Int.ofNat_le.mpr hMinimum).trans hWNormal
    · exact (Int.ofNat_le.mpr hMinimum).trans (hWShort j hj)
  · intro j hj
    rw [(hDim j).1, (hDim j).2]
    exact (hWidth r k.2 _ (hShort j hj)).trans (Int.ofNat_le.mpr hUpper)
  · intro j hj
    change A.lower (movie.succAbove j) + (clearance : ℤ) ≤ x.footprint.lower j ∧
      x.footprint.upper j + (clearance : ℤ) ≤ A.upper (movie.succAbove j)
    rw [(hDim j).1, (hDim j).2]
    have h : (clearance : ℤ) ≤ port.lower (movie.succAbove j) - A.lower (movie.succAbove j) ∧
        (clearance : ℤ) ≤ A.upper (movie.succAbove j) - port.upper (movie.succAbove j) :=
      hMargin r k.2 _ (hShort j hj) (Fin.succAbove_ne _ _)
    exact ⟨by have hh := h.1; omega, by have hh := h.2; omega⟩
  · change (x.footprint.lower x.normal = A.lower (movie.succAbove x.normal) ∨
        (clearance : ℤ) ≤ x.footprint.lower x.normal - A.lower (movie.succAbove x.normal)) ∧
      (x.footprint.upper x.normal = A.upper (movie.succAbove x.normal) ∨
        (clearance : ℤ) ≤ A.upper (movie.succAbove x.normal) - x.footprint.upper x.normal)
    rw [hNDim.1, hNDim.2, hAxis]
    have hg := Int.ofNat_le.mpr hClear
    have hb := Int.ofNat_le.mpr hBuffer
    constructor
    · rcases hEnds.1 with he | hb'
      · exact hPhysical.1.imp (he.trans) (fun h => by rw [he]; exact hg.trans h)
      · exact Or.inr (by have hn := hOwner.1; omega)
    · rcases hEnds.2 with he | hb'
      · exact hPhysical.2.imp (he.trans) (fun h => by rw [he]; exact hg.trans h)
      · exact Or.inr (by have hn := hOwner.2.2; omega)
  · change A.lower (movie.succAbove x.normal) < x.footprint.lower x.normal ∨
      x.footprint.upper x.normal < A.upper (movie.succAbove x.normal)
    rw [hAxis, hNDim.1, hNDim.2]
    have hb := Int.natCast_pos.mpr hBufferPos
    have hFar : (buffer : ℤ) ≤ port.lower n - A.lower n ∨
        (buffer : ℤ) ≤ A.upper n - port.upper n := R.far_port_end k.2
    exact hFar.imp (fun h => by omega) (fun h => by omega)

end ContinuousRectangleTilings.ScheduledDirectionalMovie

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledDirectionalMovie.protectedRunBatch_unary_geometry_p2mProof_a9961e240ecf := @ContinuousRectangleTilings.ScheduledDirectionalMovie.protectedRunBatch_unary_geometry_p2mProof_a9961e240ecf
