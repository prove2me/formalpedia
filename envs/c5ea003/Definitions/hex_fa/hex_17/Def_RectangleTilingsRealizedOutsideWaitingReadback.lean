-- Prove2me | Definitions.hex_fa.hex_17.Def_RectangleTilingsRealizedOutsideWaitingReadback
-- name    : RectangleTilingsRealizedOutsideWaitingReadback
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:09:15.328023+00:00
-- url     : https://prove2.me/theorems/fa17ded3-6401-5a35-838e-a6e0add0bb7c
-- title:
--   RectangleTilingsRealizedOutsideWaitingReadback

import Mathlib.Data.Finset.Sort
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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_be.hex_46.Def_RectangleTilingsScheduledWaitingRunAbsence
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_0b.hex_ed.Def_RectangleTilingsEventParkingChronology
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual oriented run wrappers are absent from event-free outside
intervals. An enlarged event-and-parking chronology therefore supplies
the original bounded stationary inventory without any wrapper geometry
assumption, and the literal current bridge reserve has its exact old
parked-prefix footprint on a waiting cell. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem wrappedPhysical_eventFreeGap_readback (lo : ℤ) (height : ℕ)
    (hSpan : A.lower movie + (bottom : ℤ) ≤ lo ∧ lo + (height : ℤ) ≤ A.upper movie - (top : ℤ))
    (hClear : ∀ c ∈ S.clusters, (S.band c).upper ≤ lo ∨ lo + (height : ℤ) ≤ (S.band c).lower) :
    W.wrappedPhysical ∩ extrudedRegion movie lo height (projectedLatticeBox A movie).finsetCells =
      W.rawPhysical ∩ extrudedRegion movie lo height (projectedLatticeBox A movie).finsetCells := by
  ext u
  constructor
  · intro hu
    obtain ⟨hPhysical, hSlab⟩ := Finset.mem_inter.mp hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hPhysical
    refine Finset.mem_inter.mpr ⟨?_, hSlab⟩
    cases hr : (kind p).isBaseRun
    · exact Finset.mem_biUnion.mpr ⟨p, hp, by simpa [physicalBox, hr] using hu⟩
    · let r : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have hBox : W.physicalBox p = (W.packet r).reserve := dif_pos ⟨hp, hr⟩
      rw [hBox] at hu
      have hOwner : S.assign r ∈ S.clusters := by
        rw [← S.order_cover, List.mem_toFinset]
        exact S.assigned r
      obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp hSlab
      exact ((W.packet r).geometry.not_active_in_waiting_gap lo height hSpan
        (hClear _ hOwner) (u movie) ⟨hl, hh⟩ (((W.packet r).reserve.mem_finsetCells_iff u).mp hu movie)).elim
  · intro hu
    exact Finset.mem_inter.mpr ⟨W.raw_subset_wrapped (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩



end ScheduledMovieRealization



end ContinuousRectangleTilings


