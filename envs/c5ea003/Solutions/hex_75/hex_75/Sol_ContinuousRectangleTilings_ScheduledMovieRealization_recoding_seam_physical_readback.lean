-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.recoding_seam_physical_readback
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:19:59.65122+00:00
-- url     : https://prove2.me/submissions/a53c4f4e-8183-4254-88aa-2b55605a4dba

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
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
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_0d.hex_dc.Def_RectangleTilingsRecodingSourceClearance
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_da.hex_5a.Def_RectangleTilingsScheduledRunBandReadback
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-! Mixed native holes and actual complete run wrappers retain the
original owner labels and form a disjoint family. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
    (R : ScheduledMovieRealization S)













theorem native_owner_ne_run (_R : ScheduledMovieRealization S) (p : ι) (hNative : (kind p).isBaseRun = false)
    (r : PhysicalRunIndex I kind) : p ≠ r.val := by
  intro he
  have h := r.property.2
  rw [← he, hNative] at h
  contradiction





end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The actual oriented event band has exactly its regular clips and complete assigned run reserves. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open LiteralCohortTags

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}



theorem wrappedPhysical_eq_native_union_run (R : ScheduledMovieRealization S) :
    R.wrappedPhysical = ((I.filter fun p => (kind p).isBaseRun = false).biUnion fun p => (B p).finsetCells) ∪
      (physicalRunInventory I kind).biUnion fun r => (R.runFootprint r).reserve.finsetCells := by
  classical
  ext u
  change u ∈ I.biUnion (fun p => (R.physicalBox p).finsetCells) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, mem_physicalRunInventory, true_and]
  constructor
  · rintro ⟨p, hp, hu⟩
    cases he : (kind p).isBaseRun
    · exact Or.inl ⟨p, ⟨hp, he⟩, R.physicalBox_eq_native p he ▸ hu⟩
    · let r : PhysicalRunIndex I kind := ⟨p, hp, he⟩
      exact Or.inr ⟨r, R.physicalBox_eq_run r ▸ hu⟩
  · rintro (⟨p, ⟨hp, he⟩, hu⟩ | ⟨r, hu⟩)
    · exact ⟨p, hp, (R.physicalBox_eq_native p he).symm ▸ hu⟩
    · exact ⟨r.val, r.property.1, (R.physicalBox_eq_run r).symm ▸ hu⟩





end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Preserve the actual whole wrapped supports at literal inner event cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open LiteralCohortTags

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}

theorem eventRunStationary_fits (R : ScheduledMovieRealization S) (C : Finset (PhysicalMovieEvent ι)) :
    R.eventRunStationary C ⊆ (projectedLatticeBox A movie).finsetCells := by
  intro x hx
  obtain ⟨r, _, h⟩ := Finset.mem_biUnion.mp hx
  have hNest : (projectedLatticeBox (R.runFootprint r).reserve movie).IsNestedIn (projectedLatticeBox A movie) :=
    fun j => (R.runFootprint r).geometry.in_ambient (movie.succAbove j)
  exact hNest.finsetCells_subset h





end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The core's last inward slice retains the run enclosures. The next
recoding interval releases those exact positively tiled projections. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

private theorem point_in_box {E : HalfOpenLatticeBox 4} (z : ℤ) (x : Site 3) :
    movie.insertNth z x ∈ E.finsetCells ↔
      (E.lower movie ≤ z ∧ z < E.upper movie) ∧ x ∈ (projectedLatticeBox E movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    exact ⟨by simpa only [Fin.insertNth_apply_same] using h movie,
      fun j => by simpa only [Fin.insertNth_apply_succAbove] using h (movie.succAbove j)⟩
  · rintro ⟨ht, hx⟩ j
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simpa only [Fin.insertNth_apply_same] using ht
    · simpa only [Fin.insertNth_apply_succAbove] using hx i



/-- At the emitter edge, the physical change into parking is exactly
the release of the assigned full run wrappers. Native columns are
identical on the two lattice levels adjacent to that face. -/
theorem recoding_seam_physical_readback_p2mProof_19c22e05e4af (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hHeight : 0 < S.recodingHeight) {g0 B0 G : ℕ}
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind
      (S.recodingInterval C).lower S.recodingHeight) :
    let face := S.recodingEmitFace C
    let edge := if S.towardCollector C then face - 1 else face
    let base := (projectedLatticeBox A movie).finsetCells
    let native := V.active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    maskedMovieSlice movie edge W.wrappedPhysical base = native ∪ W.eventRunStationary C ∧
      Disjoint native (W.eventRunStationary C) := by
  intro face edge base native
  let probe := if S.towardCollector C then face else face - 1
  have hBand := S.band_bounds C hC
  have hEdge : (S.band C).lower ≤ edge ∧ edge < (S.band C).upper := by
    by_cases hd : S.towardCollector C = true
    · simp only [edge, face, ScheduledDirectionalMovie.recodingEmitFace, if_pos hd]
      omega
    · simp only [edge, face, ScheduledDirectionalMovie.recodingEmitFace, if_neg hd]
      omega
  have hProbe : (S.recodingInterval C).lower ≤ probe ∧
      probe < (S.recodingInterval C).lower + (S.recodingHeight : ℤ) := by
    have hh := Int.natCast_pos.mpr hHeight
    by_cases hd : S.towardCollector C = true
    · simp only [probe, face, ScheduledDirectionalMovie.recodingEmitFace,
        ScheduledDirectionalMovie.recodingInterval, EventInterval.recodingWindow, if_pos hd]
      omega
    · simp only [probe, face, ScheduledDirectionalMovie.recodingEmitFace,
        ScheduledDirectionalMovie.recodingInterval, EventInterval.recodingWindow, if_neg hd]
      omega
  have hNative (p : ι) (hp : p ∈ I) (hk : (kind p).isBaseRun = false) :
      ((B p).lower movie ≤ edge ∧ edge < (B p).upper movie) ↔ p ∈ V.active := by
    have hl := S.regular_endpoint_ne_recodingEmitFace C hC hHeight p hp hk false
    have hu := S.regular_endpoint_ne_recodingEmitFace C hC hHeight p hp hk true
    change (B p).lower movie ≠ face at hl
    change (B p).upper movie ≠ face at hu
    refine Iff.trans ?_ (V.active_iff p hp probe hProbe.1 hProbe.2)
    by_cases hd : S.towardCollector C = true
    · simp only [edge, probe, if_pos hd]
      omega
    · simp only [edge, probe, if_neg hd]
      omega
  have hEvent : C ∈ S.ordered := List.mem_toFinset.mp (S.order_cover.symm ▸ hC)
  have hInterior (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.ordered) :
      A.lower movie + (bottom : ℤ) ≤ (S.band c).lower ∧ (S.band c).upper ≤ A.upper movie - (top : ℤ) := by
    have hs : c ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hc
    exact ⟨(S.band_bounds c hs).1, (S.band_bounds c hs).2.2.1⟩
  have hRun (r : PhysicalRunIndex I kind) :
      ((W.runFootprint r).reserve.lower movie ≤ edge ∧ edge < (W.runFootprint r).reserve.upper movie) ↔
        S.assign r = C :=
    (W.runFootprint r).geometry.movie_active_iff_assignedBand S.ordered S.band (S.assign r) C
      (S.assigned r) hEvent S.order_separated hInterior edge hEdge
  have hAt : ∀ x : Site 3, movie.insertNth edge x ∈ W.wrappedPhysical ↔
      x ∈ native ∪ W.eventRunStationary C := by
    intro x
    simp only [W.wrappedPhysical_eq_native_union_run, eventRunStationary, native,
      Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro (⟨p, ⟨hp, hk⟩, hx⟩ | ⟨r, hr, hx⟩)
      · obtain ⟨ht, hx⟩ := (point_in_box edge x).mp hx
        exact Or.inl ⟨p, (hNative p hp hk).mp ht, hx⟩
      · obtain ⟨ht, hx⟩ := (point_in_box edge x).mp hx
        exact Or.inr ⟨r, ⟨hr, (hRun r).mp ht⟩, hx⟩
    · rintro (⟨p, hp, hx⟩ | ⟨r, ⟨hr, hOwn⟩, hx⟩)
      · exact Or.inl ⟨p, ⟨V.subset hp, V.nonrun p hp⟩,
          (point_in_box edge x).mpr ⟨(hNative p (V.subset hp) (V.nonrun p hp)).mpr hp, hx⟩⟩
      · exact Or.inr ⟨r, hr, (point_in_box edge x).mpr ⟨(hRun r).mpr hOwn, hx⟩⟩
  have hInside : native ∪ W.eventRunStationary C ⊆ base :=
    Finset.union_subset (Finset.biUnion_subset.mpr (fun p hp => (V.nested p hp).finsetCells_subset))
      (W.eventRunStationary_fits C)
  refine ⟨?_, ?_⟩
  · ext x
    simp only [maskedMovieSlice, Finset.mem_inter, mem_projectedRegionSlice, hAt]
    exact and_iff_left_of_imp (fun h => hInside h)
  · apply Finset.disjoint_left.mpr
    intro x hx hr
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, hOwner, hr⟩ := Finset.mem_biUnion.mp hr
    have hDifferent : r.val ≠ p := W.native_owner_ne_run p (V.nonrun p hp) r |>.symm
    exact Finset.disjoint_left.mp (W.run_avoids_physical r p (V.subset hp) hDifferent)
      ((point_in_box edge x).mpr ⟨(hRun r).mpr (Finset.mem_filter.mp hOwner).2, hr⟩)
      ((point_in_box edge x).mpr ⟨(hNative p (V.subset hp) (V.nonrun p hp)).mpr hp, hx⟩)

end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.recoding_seam_physical_readback_p2mProof_19c22e05e4af := @ContinuousRectangleTilings.ScheduledMovieRealization.recoding_seam_physical_readback_p2mProof_19c22e05e4af
