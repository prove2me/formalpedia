-- Prove2me | Definitions.hex_a9.hex_d7.Def_RectangleTilingsActualFinalOutsidePhysical
-- name    : RectangleTilingsActualFinalOutsidePhysical
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:17:46.305962+00:00
-- url     : https://prove2.me/theorems/a9d77535-32e3-5e48-aa64-389a6faf9c4a
-- title:
--   RectangleTilingsActualFinalOutsidePhysical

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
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
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology

/-! A genuine gap between the last original event and the upper cap
contains precisely the original upper-wall stationary columns.  The
same literal inventory extends through the whole cap; oriented run
wrappers cannot occur in this gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

namespace ScheduledDirectionalMovie
variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem finalOutsideWidth_dvd : (M : ℕ) ∣ S.finalOutsideWidth := by
  apply Int.natCast_dvd_natCast.mp
  rw [S.finalOutsideWidth_cast]
  have hAmbient : A.upper movie - (top : ℤ) ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] :=
    S.time.chronology.final ▸ S.time.chronology.phase S.time.chronology.count le_rfl
  exact Int.modEq_iff_dvd.mp (S.finalOutsideCut_phase.trans hAmbient.symm)

def finalPhysicalKeys
    (_S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K) : Finset ι :=
  I.filter fun p => (kind p).isBaseRun = false ∧ (B p).upper movie = A.upper movie

def finalPhysicalBase : Finset (Site 3) :=
  S.finalPhysicalKeys.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells

end ScheduledDirectionalMovie

namespace ScheduledMovieRealization
variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem finalPhysical_reserve_exact
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hGap : S.finalOutsideCut < A.upper movie - (top : ℤ)) :
    extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) S.finalPhysicalBase =
      W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top)
        (projectedLatticeBox A movie).finsetCells := by
  have hEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    rw [Nat.cast_add, S.finalOutsideWidth_cast]
    ring
  have hRun (p : PhysicalRunIndex I kind) : (W.packet p).reserve.upper movie ≤ S.finalOutsideCut := by
    have hc : S.assign p ∈ S.clusters := by
      rw [← S.order_cover, List.mem_toFinset]
      exact S.assigned p
    have hBand : (S.band (S.assign p)).upper ≤ S.finalOutsideCut :=
      (le_max_left _ _).trans (S.eventParkingSpan_le_finalOutsideCut _ hc)
    have hNe : (S.band (S.assign p)).upper ≠ A.upper movie - (top : ℤ) := by omega
    have h := (W.packet p).geometry.in_band.2
    rw [runBandUpper, if_neg hNe] at h
    exact h.trans hBand
  have hBandUpper (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
      (S.band c).upper ≤ S.finalOutsideCut :=
    (le_max_left _ _).trans (S.eventParkingSpan_le_finalOutsideCut _ hc)
  have hFixed (p : ι) (hp : p ∈ I) (z : ℤ)
      (hl : S.finalOutsideCut ≤ z) (hu : z < S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ)) :
      ((W.physicalBox p).lower movie ≤ z ∧ z < (W.physicalBox p).upper movie) ↔
        p ∈ S.finalPhysicalKeys := by
    rw [hEnd] at hu
    cases hr : (kind p).isBaseRun
    · have he : W.physicalBox p = B p := by simp [physicalBox, hr]
      rw [he]
      simp only [ScheduledDirectionalMovie.finalPhysicalKeys, Finset.mem_filter, hp, hr, true_and]
      constructor
      · intro hz
        by_contra hn
        obtain ⟨c, hc, _, _, hcHi⟩ := (S.regular_events p hp hr).2 hn
        have hcLast := hBandUpper c hc
        have hPad := Int.natCast_nonneg S.padding
        omega
      · intro hUpper
        refine ⟨?_, hUpper.symm ▸ hu⟩
        by_cases hLower : (B p).lower movie = A.lower movie
        · have hb := S.finalOutsideCut_bounds.1
          have hn := Int.natCast_nonneg bottom
          omega
        · obtain ⟨c, hc, _, _, hcHi⟩ := (S.regular_events p hp hr).1 hLower
          have hcLast := hBandUpper c hc
          have hPad := Int.natCast_nonneg S.padding
          omega
    · let p' : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have he : W.physicalBox p = (W.packet p').reserve := dif_pos ⟨hp, hr⟩
      rw [he]
      have h := hRun p'
      simp only [ScheduledDirectionalMovie.finalPhysicalKeys, Finset.mem_filter, hr,
        Bool.true_eq_false, false_and, and_false, iff_false]
      omega
  have h := stationaryMovieInterval_reserve_exact A I S.finalPhysicalKeys W.physicalBox movie
    S.finalOutsideCut (S.finalOutsideWidth + top) (Finset.filter_subset _ _)
    (W.physicalBox_nested hNest) hFixed
  have hBases : S.finalPhysicalKeys.biUnion (fun p => (projectedLatticeBox (W.physicalBox p) movie).finsetCells) =
      S.finalPhysicalBase := by
    apply Finset.biUnion_congr rfl
    intro p hp
    have hr := (Finset.mem_filter.mp hp).2.1
    simp [ScheduledMovieRealization.physicalBox, hr]
  rw [hBases] at h
  exact h

end ScheduledMovieRealization
end ContinuousRectangleTilings


