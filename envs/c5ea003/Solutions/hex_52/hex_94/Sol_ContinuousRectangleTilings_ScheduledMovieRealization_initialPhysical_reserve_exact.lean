-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.initialPhysical_reserve_exact
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:03:33.860437+00:00
-- url     : https://prove2.me/submissions/5c3e3d78-e83a-4028-b18e-94925d01eee7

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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual first outside cut is the first original core or the
literal collector.  A positive gap before it has no complete run
wrappers, including in the lower cap, and has one exact stationary
physical inventory all the way from the ambient lower face.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)



theorem initialOutsideCut_le_collector : S.initialOutsideCut ≤ S.time.lo :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem initialOutsideCut_le_band (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
    S.initialOutsideCut ≤ (S.band c).lower :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hc, rfl⟩))

theorem initialOutsideCut_bounds :
    A.lower movie + (bottom : ℤ) ≤ S.initialOutsideCut ∧ S.initialOutsideCut ≤ A.upper movie - (top : ℤ) := by
  constructor
  · apply Finset.le_min'
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact S.time.within.1
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
      exact (S.band_bounds c hc).1
  · exact S.initialOutsideCut_le_collector.trans (by have h := S.time.within.2; omega)





theorem initialOutsideWidth_cast : (S.initialOutsideWidth : ℤ) =
    S.initialOutsideCut - (A.lower movie + (bottom : ℤ)) :=
  Int.toNat_of_nonneg (sub_nonneg.mpr S.initialOutsideCut_bounds.1)









end ScheduledDirectionalMovie

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem initialPhysical_reserve_exact_p2mProof_29d32c849a41
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hGap : A.lower movie + (bottom : ℤ) < S.initialOutsideCut) :
    extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth) S.initialPhysicalBase =
      W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth)
        (projectedLatticeBox A movie).finsetCells := by
  have hEnd : A.lower movie + ((bottom + S.initialOutsideWidth : ℕ) : ℤ) = S.initialOutsideCut := by
    rw [Nat.cast_add, S.initialOutsideWidth_cast]
    ring
  have hRun (p : PhysicalRunIndex I kind) : S.initialOutsideCut ≤ (W.packet p).reserve.lower movie := by
    have hc : S.assign p ∈ S.clusters := by
      rw [← S.order_cover, List.mem_toFinset]
      exact S.assigned p
    have hBand := S.initialOutsideCut_le_band (S.assign p) hc
    have hNe : (S.band (S.assign p)).lower ≠ A.lower movie + (bottom : ℤ) := by omega
    have h := (W.packet p).geometry.in_band.1
    rw [runBandLower, if_neg hNe] at h
    exact hBand.trans h
  have hFixed (p : ι) (hp : p ∈ I) (z : ℤ)
      (hl : A.lower movie ≤ z) (hu : z < A.lower movie + ((bottom + S.initialOutsideWidth : ℕ) : ℤ)) :
      ((W.physicalBox p).lower movie ≤ z ∧ z < (W.physicalBox p).upper movie) ↔
        p ∈ S.initialPhysicalKeys := by
    rw [hEnd] at hu
    cases hr : (kind p).isBaseRun
    · have he : W.physicalBox p = B p := by simp [physicalBox, hr]
      rw [he]
      simp only [ScheduledDirectionalMovie.initialPhysicalKeys, Finset.mem_filter, hp, hr, true_and]
      constructor
      · intro hz
        by_contra hn
        obtain ⟨c, hc, _, hcLo, _⟩ := (S.regular_events p hp hr).1 hn
        have hcFirst := S.initialOutsideCut_le_band c hc
        have hPad := Int.natCast_nonneg S.padding
        omega
      · intro hLower
        refine ⟨hLower.symm ▸ hl, ?_⟩
        by_cases hUpper : (B p).upper movie = A.upper movie
        · have hb := S.initialOutsideCut_bounds.2
          have hn := Int.natCast_nonneg top
          omega
        · obtain ⟨c, hc, _, hcLo, _⟩ := (S.regular_events p hp hr).2 hUpper
          have hcFirst := S.initialOutsideCut_le_band c hc
          have hPad := Int.natCast_nonneg S.padding
          omega
    · let p' : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have he : W.physicalBox p = (W.packet p').reserve := dif_pos ⟨hp, hr⟩
      rw [he]
      have h := hRun p'
      simp only [ScheduledDirectionalMovie.initialPhysicalKeys, Finset.mem_filter, hr,
        Bool.true_eq_false, false_and, and_false, iff_false]
      omega
  have h := stationaryMovieInterval_reserve_exact A I S.initialPhysicalKeys W.physicalBox movie
    (A.lower movie) (bottom + S.initialOutsideWidth) (Finset.filter_subset _ _)
    (W.physicalBox_nested hNest) hFixed
  have hBases : S.initialPhysicalKeys.biUnion (fun p => (projectedLatticeBox (W.physicalBox p) movie).finsetCells) =
      S.initialPhysicalBase := by
    apply Finset.biUnion_congr rfl
    intro p hp
    have hr := (Finset.mem_filter.mp hp).2.1
    simp [ScheduledMovieRealization.physicalBox, hr]
  rw [hBases] at h
  exact h

end ScheduledMovieRealization

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.initialPhysical_reserve_exact_p2mProof_29d32c849a41 := @ContinuousRectangleTilings.ScheduledMovieRealization.initialPhysical_reserve_exact_p2mProof_29d32c849a41
