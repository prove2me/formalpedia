-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.eventSubbandWrapped_readback
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:56:04.05628+00:00
-- url     : https://prove2.me/submissions/3eafa2fe-080e-4cc6-914b-5b14c64ab554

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
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Theorems.hex_ef.hex_b2.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_eventWrapped_readback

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

/-- Every literal subband of the scheduled event removes the same full
stationary run footprints. Only the actual regular holes are clipped
again, using the subband's own physical start and end. -/
theorem eventSubbandWrapped_readback_p2mProof_6ca36dd2ab39 (R : ScheduledMovieRealization S)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.ordered)
    (sub : EventInterval) (hSub : (S.band C).lower ≤ sub.lower ∧ sub.upper ≤ (S.band C).upper)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A) :
    let J := regularPhysicalMovieBandInventory I B movie kind sub
    let level (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let F (p : ι) := (projectedLatticeBox (B p) movie).finsetCells
    let base := (projectedLatticeBox A movie).finsetCells
    R.wrappedPhysical ∩ extrudedRegion movie sub.lower sub.width base =
      physicalBandPunctures J movie sub.lower sub.width level len F ∪
        extrudedRegion movie sub.lower sub.width (R.eventRunStationary C) := by
  classical
  intro J level len F base
  let band := S.band C
  let full := extrudedRegion movie band.lower band.width base
  let clip := extrudedRegion movie sub.lower sub.width base
  let all := regularPhysicalMovieBandInventory I B movie kind band
  have hSE : sub.lower + (sub.width : ℤ) = sub.upper := by rw [sub.width_cast]; ring
  have hBE : band.lower + (band.width : ℤ) = band.upper := by rw [band.width_cast]; ring
  have hClip : clip ⊆ full := by
    intro u hu
    have h := (mem_extrudedRegion _ _ _ _ u).mp hu
    exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hSub.1.trans h.1, by
      rw [hBE]
      have e := h.2.1
      rw [hSE] at e
      exact e.trans_le hSub.2, h.2.2⟩
  have hFirst : R.wrappedPhysical ∩ clip = (R.wrappedPhysical ∩ full) ∩ clip := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · exact fun h => ⟨⟨h.1, hClip h.2⟩, h.2⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  have hStation :
      extrudedRegion movie band.lower band.width (R.eventRunStationary C) ∩ clip =
        extrudedRegion movie sub.lower sub.width (R.eventRunStationary C) := by
    ext u
    simp only [clip, Finset.mem_inter, mem_extrudedRegion, hSE, hBE]
    constructor
    · rintro ⟨⟨_, _, h⟩, hl, hu, _⟩
      exact ⟨hl, hu, h⟩
    · rintro ⟨hl, hu, h⟩
      exact ⟨⟨hSub.1.trans hl, hu.trans_le hSub.2, h⟩, hl, hu, R.eventRunStationary_fits C h⟩
  have hNative :
      physicalBandPunctures all movie band.lower band.width level len F ∩ clip =
        physicalBandPunctures J movie sub.lower sub.width level len F := by
    ext u
    simp only [physicalBandPunctures, clip, Finset.mem_inter, Finset.mem_biUnion, mem_extrudedRegion, hSE, hBE]
    constructor
    · rintro ⟨⟨p, hp, ⟨hl, hu, h⟩, _⟩, hSL, hSU, _⟩
      obtain ⟨⟨hpI, _⟩, hk⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind band p).mp hp
      have hw : (len p : ℤ) = (B p).upper movie - (B p).lower movie :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (hNest p hpI movie).2.1)
      have hpJ : p ∈ J := (mem_regularPhysicalMovieBandInventory I B movie kind sub p).mpr
        ⟨⟨hpI, u movie, ⟨hSL, hSU⟩, hl, by dsimp only [level] at hu; rw [hw] at hu; omega⟩, hk⟩
      exact ⟨p, hpJ, ⟨hl, hu, h⟩, hSL, hSU, h⟩
    · rintro ⟨p, hp, hP, hSL, hSU, h⟩
      obtain ⟨⟨hpI, z, hz, ht⟩, hk⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind sub p).mp hp
      have hpFull : p ∈ all := (mem_regularPhysicalMovieBandInventory I B movie kind band p).mpr
        ⟨⟨hpI, z, ⟨hSub.1.trans hz.1, hz.2.trans_le hSub.2⟩, ht⟩, hk⟩
      have hF : (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) :=
        fun j => hNest p hpI (movie.succAbove j)
      exact ⟨⟨p, hpFull, hP, hSub.1.trans hSL, hSU.trans_le hSub.2, h⟩, hSL, hSU, hF.finsetCells_subset h⟩
  have hRead : R.wrappedPhysical ∩ full =
      physicalBandPunctures all movie band.lower band.width level len F ∪
        extrudedRegion movie band.lower band.width (R.eventRunStationary C) :=
    R.eventWrapped_readback C hC hNest
  rw [hFirst, hRead, Finset.union_inter_distrib_right, hNative, hStation]



end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.eventSubbandWrapped_readback_p2mProof_6ca36dd2ab39 := @ContinuousRectangleTilings.ScheduledMovieRealization.eventSubbandWrapped_readback_p2mProof_6ca36dd2ab39
