-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.eventWrapped_readback
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:42:25.341703+00:00
-- url     : https://prove2.me/submissions/9be31f96-7d7f-4fcf-86a9-be489c83fdf0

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Definitions.hex_da.hex_5a.Def_RectangleTilingsScheduledRunBandReadback
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory

/-! Read the exact complete wrapper inventory on each allocated event band. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace ContinuousRectangleTilings



/-- All complete wrapper cells on this band are the extrusion of the
actual projected wrappers assigned to it, even for cap-attached runs. -/
theorem scheduledRunFamily_eventBand_readback {ι β : Type*} [DecidableEq β]
    {A : HalfOpenLatticeBox 4} {movie : Fin 4} {bottom top expansion : ℕ}
    (I : Finset ι) (B W : ι → HalfOpenLatticeBox 4) (normal : ι → Fin 4)
    (ordered : List β) (band : β → EventInterval) (owner : ι → β) (event : β)
    (R : ∀ p ∈ I, ScheduledRunReserve A (B p) (W p) movie (normal p) bottom top expansion (band (owner p)))
    (hOwner : ∀ p ∈ I, owner p ∈ ordered) (hEvent : event ∈ ordered)
    (hOrdered : ordered.Pairwise fun c d => (band c).upper < (band d).lower)
    (hInterior : ∀ c ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band c).lower ∧
      (band c).upper ≤ A.upper movie - (top : ℤ)) :
    let start := (band event).lower
    let length := (band event).width
    let base := (projectedLatticeBox A movie).finsetCells
    (I.biUnion fun p => (W p).finsetCells) ∩ extrudedRegion movie start length base =
      extrudedRegion movie start length
        ((I.filter fun p => owner p = event).biUnion fun p => (projectedLatticeBox (W p) movie).finsetCells) := by
  classical
  intro start length base
  have hEnd : start + (length : ℤ) = (band event).upper := by
    have h := (band event).width_cast
    dsimp [start, length]
    omega
  have read (p : ι) (u : Site 4) : u ∈ (W p).finsetCells ↔
      ((W p).lower movie ≤ u movie ∧ u movie < (W p).upper movie) ∧
        movie.removeNth u ∈ (projectedLatticeBox (W p) movie).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
    · rintro ⟨h, hBase⟩ j
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · exact h
      · exact hBase k
  ext u
  simp only [Finset.mem_inter, Finset.mem_biUnion, mem_extrudedRegion, Finset.mem_filter, hEnd, read]
  constructor
  · rintro ⟨⟨p, hp, hTime, hBase⟩, hl, hh, _⟩
    have hOwn := (R p hp).movie_active_iff_assignedBand ordered band (owner p) event (hOwner p hp)
      hEvent hOrdered hInterior (u movie) ⟨hl, hh⟩
    exact ⟨hl, hh, p, ⟨hp, hOwn.mp hTime⟩, hBase⟩
  · rintro ⟨hl, hh, p, ⟨hp, hOwn⟩, hBase⟩
    have ht := (R p hp).movie_active_iff_assignedBand ordered band (owner p) event (hOwner p hp)
      hEvent hOrdered hInterior (u movie) ⟨hl, hh⟩
    have hNest : (projectedLatticeBox (W p) movie).IsNestedIn (projectedLatticeBox A movie) :=
      fun j => (R p hp).in_ambient (movie.succAbove j)
    exact ⟨⟨p, hp, ht.mpr hOwn, hBase⟩, hl, hh, hNest.finsetCells_subset hBase⟩

end ContinuousRectangleTilings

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

/-- Restrict the actual wrapped domain to one scheduled event band as a
set of sites. Every run reserve in this identity is the real selected
oriented reserve, including its whole projected support. -/
theorem eventWrapped_readback_p2mProof_fa315c5dc43e (R : ScheduledMovieRealization S)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.ordered)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A) :
    let band := S.band C
    let J := regularPhysicalMovieBandInventory I B movie kind band
    let level (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let F (p : ι) := (projectedLatticeBox (B p) movie).finsetCells
    let base := (projectedLatticeBox A movie).finsetCells
    R.wrappedPhysical ∩ extrudedRegion movie band.lower band.width base =
      physicalBandPunctures J movie band.lower band.width level len F ∪
        extrudedRegion movie band.lower band.width (R.eventRunStationary C) := by
  classical
  intro band J level len F base
  let native := (I.filter fun p => (kind p).isBaseRun = false).biUnion fun p => (B p).finsetCells
  let region := extrudedRegion movie band.lower band.width base
  have hEnd : band.lower + (band.width : ℤ) = band.upper := by
    rw [band.width_cast]
    ring
  have nativeBox (p : ι) (hp : p ∈ I) (u : Site 4) :
      u ∈ (B p).finsetCells ↔ u ∈ extrudedRegion movie (level p) (len p) (F p) := by
    have hLen : (len p : ℤ) = (B p).upper movie - (B p).lower movie :=
      Int.toNat_of_nonneg (sub_nonneg.mpr ((hNest p hp movie).2.1))
    rw [mem_extrudedRegion, HalfOpenLatticeBox.mem_finsetCells_iff,
      HalfOpenLatticeBox.mem_finsetCells_iff, hLen]
    have hTop : level p + ((B p).upper movie - (B p).lower movie) = (B p).upper movie := by
      dsimp [level]
      ring
    rw [hTop]
    constructor
    · intro h
      exact ⟨(h movie).1, (h movie).2, fun j => h (movie.succAbove j)⟩
    · rintro ⟨hl, hu, hf⟩ j
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · exact ⟨hl, hu⟩
      · exact hf k
  have hNative : native ∩ region = physicalBandPunctures J movie band.lower band.width level len F := by
    ext u
    simp only [native, region, physicalBandPunctures, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
      mem_extrudedRegion, hEnd]
    constructor
    · rintro ⟨⟨p, ⟨hp, hk⟩, hu⟩, hl, hh, _⟩
      have hP := ((B p).mem_finsetCells_iff _).mp hu movie
      have hJ : p ∈ J := (mem_regularPhysicalMovieBandInventory I B movie kind band p).mpr
        ⟨⟨hp, u movie, ⟨hl, hh⟩, hP⟩, hk⟩
      have h := (mem_extrudedRegion _ _ _ _ u).mp ((nativeBox p hp u).mp hu)
      exact ⟨p, hJ, h, hl, hh, h.2.2⟩
    · rintro ⟨p, hp, he, hl, hh, hFoot⟩
      obtain ⟨⟨hp', _⟩, hk⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind band p).mp hp
      have ht := (nativeBox p hp' u).mpr ((mem_extrudedRegion _ _ _ _ u).mpr he)
      have hBase : (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) :=
        fun j => hNest p hp' (movie.succAbove j)
      exact ⟨⟨p, ⟨hp', hk⟩, ht⟩, hl, hh, hBase.finsetCells_subset hFoot⟩
  have interior (D : Finset (PhysicalMovieEvent ι)) (hD : D ∈ S.ordered) :
      A.lower movie + (bottom : ℤ) ≤ (S.band D).lower ∧
        (S.band D).upper ≤ A.upper movie - (top : ℤ) := by
    have hmem : D ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hD
    have h := S.band_bounds D hmem
    exact ⟨h.1, h.2.2.1⟩
  have hRun := scheduledRunFamily_eventBand_readback (physicalRunInventory I kind)
    (fun r => B r.val) (fun r => (R.runFootprint r).reserve) (fun r => (physicalRunAxis r).val)
    S.ordered S.band S.assign C (fun r _ => (R.runFootprint r).geometry) (fun r _ => S.assigned r)
    hC S.order_separated interior
  change R.wrappedPhysical ∩ region = _
  rw [R.wrappedPhysical_eq_native_union_run]
  change (native ∪ (physicalRunInventory I kind).biUnion (fun r => (R.runFootprint r).reserve.finsetCells)) ∩ region = _
  rw [Finset.union_inter_distrib_right, hNative]
  change _ ∪ (_ ∩ extrudedRegion movie (S.band C).lower (S.band C).width base) = _
  rw [hRun]
  rfl



end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.eventWrapped_readback_p2mProof_fa315c5dc43e := @ContinuousRectangleTilings.ScheduledMovieRealization.eventWrapped_readback_p2mProof_fa315c5dc43e
