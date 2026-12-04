-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_positiveTimedNativeBatch_withClearance_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:29:10.155664+00:00
-- url     : https://prove2.me/submissions/175c2cc8-61e5-4b27-9e3d-d02584a52baf

import Mathlib.Logic.Equiv.Fin.Basic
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
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_94.hex_ad.Def_RectangleTilingsUnaryPhaseForeignRegistry
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_62.hex_23.Def_RectangleTilingsActualSpineRestoreGroupedPhysical
import Definitions.hex_79.hex_99.Def_RectangleTilingsReindexFiniteCharge
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_d4.hex_f0.Def_RectangleTilingsEventRecodingProjectedCharge
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Theorems.hex_66.hex_dd.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_groupedUnaryProcessor_withStationary_four

/-!
# Literal chronological cells of the actual movie cut grid

Increasing actual cut levels give a bounded finite chronology. Every
reserved event or collector interval is retained whole, and every cell
has its literal periodic height and adjacent physical endpoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)





















theorem exists_cell {z : ℤ} (hz : start ≤ z) (hz' : z < finish) :
    ∃ k < C.count, (C.cell k).lower ≤ z ∧ z < (C.cell k).upper := by
  have h : ∀ n ≤ C.count, z < C.cut n → ∃ k < n, C.cut k ≤ z ∧ z < C.cut (k + 1) := by
    intro n
    induction n with
    | zero => intro _ hn; rw [C.origin] at hn; omega
    | succ n ih =>
      intro hn hnz
      by_cases hprev : z < C.cut n
      · obtain ⟨k, hk, hl, hu⟩ := ih (by omega) hprev
        exact ⟨k, by omega, hl, hu⟩
      · exact ⟨n, by omega, by omega, hnz⟩
  obtain ⟨k, hk, hl, hu⟩ := h C.count le_rfl (by simpa only [C.final] using hz')
  exact ⟨k, hk, by simpa only [C.cell_lower hk, C.cell_upper hk] using And.intro hl hu⟩

/-- Literal cell slabs cover the whole middle, including a zero-length
middle with no cells. -/
theorem slab_biUnion (movie : Fin 4) (base : Finset (Site 3)) :
    (Finset.range C.count).biUnion (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base) =
      extrudedRegion movie start ((Finset.range C.count).sum (fun k => (C.cell k).width)) base := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_extrudedRegion]
  constructor
  · rintro ⟨k, hk, hl, hu, hb⟩
    have hw := (C.cell k).width_cast
    have hB := C.cell_bounds hk
    have ht := C.total_width
    exact ⟨by omega, by omega, hb⟩
  · rintro ⟨hl, hu, hb⟩
    have ht := C.total_width
    obtain ⟨k, hk, hkl, hku⟩ := C.exists_cell hl (by omega)
    refine ⟨k, hk, hkl, ?_, hb⟩
    have hw := (C.cell k).width_cast
    omega



end LiteralMovieChronology







end ContinuousRectangleTilings

end

/-! The array and movie charges do not see the temporary long-run reserves. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace ScheduledRunPacket

variable {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {M bottom top expansion minSide maxPorts : ℕ} {band : EventInterval}







end ScheduledRunPacket

/-- Removing any separated family of projected-neutral temporary
reserves preserves the exact charge of the physical projected slice. -/
theorem finiteRegionCharge_sdiff_neutral_reserves {d : ℕ} {P : Finset (Box d)}
    {ι : Type*} (U : Finset (Site d)) (I : Finset ι) (reserve : ι → Finset (Site d))
    (hSub : ∀ p ∈ I, reserve p ⊆ U) (hPair : (I : Set ι).PairwiseDisjoint reserve)
    (hCharge : ∀ p ∈ I, finiteRegionCharge P (reserve p) = 0) :
    finiteRegionCharge P (U \ I.biUnion reserve) = finiteRegionCharge P U := by
  have hU : I.biUnion reserve ⊆ U := Finset.biUnion_subset.mpr hSub
  have hZ : finiteRegionCharge P (I.biUnion reserve) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hPair]
    exact Finset.sum_eq_zero hCharge
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hU, hZ, sub_zero]

end ContinuousRectangleTilings

end

/-! Exact footprints inside the slabs traversed by a positive movie bridge. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4}



/-- Every fully traversed stage sees the exact same stationary footprint. -/
theorem through_readback (X : StraightMovieBridge M movie) (start : ℤ) (height : ℕ)
    (hLo : X.cut ≤ start) (hHi : start + (height : ℤ) ≤ X.arrival) :
    X.cells.filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)) =
      extrudedRegion movie start height X.outgoing.footprint.finsetCells := by
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨_, _, hSpace⟩, hlo, hhi⟩
    exact ⟨hlo, hhi, hSpace⟩
  · rintro ⟨hlo, hhi, hSpace⟩
    refine ⟨⟨?_, ?_, hSpace⟩, hlo, hhi⟩
    · unfold cut at hLo
      omega
    · omega

/-- The arrival slab sees the actual protected incoming port alone. -/
theorem arrival_readback (X : StraightMovieBridge M movie) (height : ℕ)
    (hHeight : X.arrivalWidth ≤ height) :
    X.cells.filter (fun u => X.arrival ≤ u movie ∧ u movie < X.arrival + (height : ℤ)) =
      X.incoming.movieCells := by
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, incoming, PeriodicMovieClip.movieCells,
    PeriodicMovieClip.atFace, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨_, hh, hs⟩, hl, _⟩
    exact ⟨hl, hh, hs⟩
  · rintro ⟨hl, hh, hs⟩
    have hBefore := X.ordered
    exact ⟨⟨by omega, hh, hs⟩, hl, by omega⟩

/-- The sending slab sees the actual protected outgoing port alone. -/
theorem departure_readback (X : StraightMovieBridge M movie) (lo : ℤ) (hLo : lo ≤ X.outgoing.start) :
    X.cells.filter (fun u => lo ≤ u movie ∧ u movie < X.cut) = X.outgoing.movieCells := by
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, PeriodicMovieClip.movieCells, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨hl, _, hs⟩, _, hh⟩
    exact ⟨hl, hh, hs⟩
  · rintro ⟨hl, hh, hs⟩
    have hBefore := X.ordered
    refine ⟨⟨hl, by omega, hs⟩, hLo.trans hl, hh⟩





end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Exact active and waiting stream regions on every literal collector slab. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}

/-- A stream passes through every earlier collector slab and has only
its incoming port in the assigned slab. Later slabs contain no part
of that stream. -/
theorem collectorCell_readback (X : StraightMovieBridge M movie)
    (C : LiteralMovieChronology start finish M) (q : Fin C.count)
    (hCut : X.cut ≤ start) (hArrival : X.arrival = (C.cell q.val).lower)
    (hFit : X.arrivalWidth ≤ (C.cell q.val).width) (k : ℕ) (hk : k < C.count) :
    let I := C.cell k
    X.cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) =
      if k < q.val then extrudedRegion movie I.lower I.width X.outgoing.footprint.finsetCells
      else if k = q.val then X.incoming.movieCells else ∅ := by
  intro I
  have hW : I.lower + (I.width : ℤ) = I.upper := by
    have h := I.width_cast
    omega
  rcases lt_trichotomy k q.val with hb | he | ha
  · rw [if_pos hb, ← hW]
    have hLo : X.cut ≤ I.lower := hCut.trans (C.cell_bounds hk).1
    have hHi : I.upper ≤ X.arrival := by
      rw [hArrival, show I.upper = C.cut (k + 1) from C.cell_upper hk, C.cell_lower q.isLt]
      exact C.cut_mono (by omega) q.isLt.le
    exact X.through_readback I.lower I.width hLo (hW.symm ▸ hHi)
  · subst k
    rw [if_neg (lt_irrefl _), if_pos rfl, ← hW]
    change X.cells.filter (fun u => (C.cell q.val).lower ≤ u movie ∧
      u movie < (C.cell q.val).lower + ((C.cell q.val).width : ℤ)) = X.incoming.movieCells
    rw [← hArrival]
    exact X.arrival_readback _ hFit
  · rw [if_neg (not_lt_of_ge ha.le), if_neg ha.ne.symm]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hU, hLo, _⟩ := Finset.mem_filter.mp hu
    have hEarlier : (C.cell q.val).upper ≤ I.lower := by
      change (C.cell q.val).upper ≤ (C.cell k).lower
      rw [C.cell_upper q.isLt, C.cell_lower hk]
      exact C.cut_mono (by omega) hk.le
    have hEnd : X.arrival + (X.arrivalWidth : ℤ) ≤ (C.cell q.val).upper := by
      rw [hArrival]
      have hw : (X.arrivalWidth : ℤ) ≤ ((C.cell q.val).width : ℤ) := Int.ofNat_le.mpr hFit
      rw [(C.cell q.val).width_cast] at hw
      omega
    exact (not_le_of_gt ((X.movieCells_mem u).mp hU).2.1) (hEnd.trans (hEarlier.trans hLo))

/-- The actual collector reserves on a slab are precisely the incoming
ports assigned there and the wholly continuing parked footprints. -/
theorem collectorBridgeFamily_readback {ι : Type*} (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (C : LiteralMovieChronology start finish M) (receive : ι → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut ≤ start)
    (hArrival : ∀ p ∈ J, (X p).arrival = (C.cell (receive p).val).lower)
    (hFit : ∀ p ∈ J, (X p).arrivalWidth ≤ (C.cell (receive p).val).width)
    (k : ℕ) (hk : k < C.count) :
    let I := C.cell k
    let live := J.filter (fun p => k < (receive p).val)
    let here := J.filter (fun p => k = (receive p).val)
    (J.biUnion fun p => (X p).cells).filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) =
      extrudedRegion movie I.lower I.width (live.biUnion fun p => (X p).outgoing.footprint.finsetCells) ∪
        here.biUnion (fun p => (X p).incoming.movieCells) := by
  classical
  intro I live here
  have hEach (p : ι) (hp : p ∈ J) := (X p).collectorCell_readback C (receive p)
    (hCut p hp) (hArrival p hp) (hFit p hp) k hk
  rw [extrudedRegion_biUnion]
  ext u
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_union, live, here]
  constructor
  · rintro ⟨⟨p, hp, hu⟩, htime⟩
    have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) :=
      Finset.mem_filter.mpr ⟨hu, htime⟩
    rw [hEach p hp] at hClip
    rcases lt_trichotomy k (receive p).val with hb | he | ha
    · simp only [if_pos hb] at hClip
      exact Or.inl ⟨p, ⟨hp, hb⟩, hClip⟩
    · simp only [if_neg (not_lt_of_ge he.ge), if_pos he] at hClip
      exact Or.inr ⟨p, ⟨hp, he⟩, hClip⟩
    · simpa only [if_neg (not_lt_of_ge ha.le), if_neg ha.ne.symm, Finset.notMem_empty] using hClip
  · rintro (⟨p, ⟨hp, hb⟩, hu⟩ | ⟨p, ⟨hp, he⟩, hu⟩)
    · have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) := by
        rw [hEach p hp, if_pos hb]
        exact hu
      obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hClip
      exact ⟨⟨p, hp, hs⟩, ht⟩
    · have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) := by
        rw [hEach p hp, if_neg (not_lt_of_ge he.ge), if_pos he]
        exact hu
      obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hClip
      exact ⟨⟨p, hp, hs⟩, ht⟩

end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Read a stream arriving from the upper outside face on the same collector cut grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}

/-- A bridge from the upper outside movie is processed on the top face
of its assigned collector cell. Its stationary pieces are precisely in
the subsequent cells. -/
theorem reverseCollectorCell_readback (X : StraightMovieBridge M movie)
    (C : LiteralMovieChronology start finish M) (q : Fin C.count)
    (hCut : X.cut = (C.cell q.val).upper) (hArrival : finish ≤ X.arrival)
    (hFit : X.outgoing.width ≤ (C.cell q.val).width) (k : ℕ) (hk : k < C.count) :
    let I := C.cell k
    X.cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) =
      if q.val < k then extrudedRegion movie I.lower I.width X.outgoing.footprint.finsetCells
      else if k = q.val then X.outgoing.movieCells else ∅ := by
  intro I
  have hW : I.lower + (I.width : ℤ) = I.upper := by have h := I.width_cast; omega
  have hOut : (C.cell q.val).lower ≤ X.outgoing.start := by
    have h := (C.cell q.val).width_cast
    have hCut' := hCut
    change X.outgoing.start + (X.outgoing.width : ℤ) = (C.cell q.val).upper at hCut'
    have hFit' : (X.outgoing.width : ℤ) ≤ ((C.cell q.val).width : ℤ) := Int.ofNat_le.mpr hFit
    omega
  rcases lt_trichotomy q.val k with hb | he | ha
  · rw [if_pos hb, ← hW]
    have hLo : X.cut ≤ I.lower := by
      rw [hCut, show I.lower = C.cut k from C.cell_lower hk, C.cell_upper q.isLt]
      exact C.cut_mono (by omega) hk.le
    exact X.through_readback I.lower I.width hLo (hW.symm ▸ (C.cell_bounds hk).2.trans hArrival)
  · have he' : k = q.val := he.symm
    subst k
    rw [if_neg (lt_irrefl _), if_pos rfl]
    change X.cells.filter (fun u =>
      (C.cell q.val).lower ≤ u movie ∧ u movie < (C.cell q.val).upper) = X.outgoing.movieCells
    rw [← hCut]
    exact X.departure_readback _ hOut
  · rw [if_neg (not_lt_of_ge ha.le), if_neg ha.ne]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hU, _, hHi⟩ := Finset.mem_filter.mp hu
    have hEarlier : I.upper ≤ (C.cell q.val).lower := by
      change (C.cell k).upper ≤ (C.cell q.val).lower
      rw [C.cell_upper hk, C.cell_lower q.isLt]
      exact C.cut_mono (by omega) q.isLt.le
    have hStart := ((X.movieCells_mem u).mp hU).1
    exact (not_le_of_gt hHi) (hEarlier.trans (hOut.trans hStart))

end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Exact phase-cell reserves for streams entering from either end. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}

theorem reverseCollectorBridgeFamily_readback {ι : Type*} (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (C : LiteralMovieChronology start finish M) (emit : ι → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut = (C.cell (emit p).val).upper)
    (hArrival : ∀ p ∈ J, finish ≤ (X p).arrival)
    (hFit : ∀ p ∈ J, (X p).outgoing.width ≤ (C.cell (emit p).val).width)
    (k : ℕ) (hk : k < C.count) :
    let I := C.cell k
    let live := J.filter (fun p => (emit p).val < k)
    let here := J.filter (fun p => k = (emit p).val)
    (J.biUnion fun p => (X p).cells).filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) =
      extrudedRegion movie I.lower I.width (live.biUnion fun p => (X p).outgoing.footprint.finsetCells) ∪
        here.biUnion (fun p => (X p).outgoing.movieCells) := by
  classical
  intro I live here
  have hEach (p : ι) (hp : p ∈ J) := (X p).reverseCollectorCell_readback C (emit p)
    (hCut p hp) (hArrival p hp) (hFit p hp) k hk
  rw [extrudedRegion_biUnion, Finset.filter_biUnion]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union, live, here, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hX, htime⟩
    have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) :=
      Finset.mem_filter.mpr ⟨hX, htime⟩
    rw [hEach p hp] at hClip
    rcases lt_trichotomy (emit p).val k with hb | he | ha
    · simp only [if_pos hb] at hClip
      exact Or.inl ⟨p, ⟨hp, hb⟩, hClip⟩
    · simp only [if_neg (not_lt_of_ge he.ge), if_pos he.symm] at hClip
      exact Or.inr ⟨p, ⟨hp, he.symm⟩, hClip⟩
    · simpa only [if_neg (not_lt_of_ge ha.le), if_neg ha.ne, Finset.notMem_empty] using hClip
  · rintro (⟨p, ⟨hp, hb⟩, hu⟩ | ⟨p, ⟨hp, he⟩, hu⟩)
    · have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) := by
        rw [hEach p hp, if_pos hb]
        exact hu
      exact ⟨p, hp, Finset.mem_filter.mp hClip⟩
    · have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) := by
        rw [hEach p hp, if_neg (not_lt_of_ge he.le), if_pos he]
        exact hu
      exact ⟨p, hp, Finset.mem_filter.mp hClip⟩

end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Exact two-ended collector reserves and positive slab assembly. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)

theorem stationary_extrusion_cell_readback (movie : Fin 4) (physical : Finset (Site 3))
    (k : ℕ) (hk : k < C.count) :
    (extrudedRegion movie start C.height physical).filter
        (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) =
      extrudedRegion movie (C.cell k).lower (C.cell k).width physical := by
  ext u
  have hBounds := C.cell_bounds hk
  have hTotal := C.height_cast
  have hWidth := (C.cell k).width_cast
  simp only [Finset.mem_filter, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨_, _, hp⟩, hl, hu⟩
    exact ⟨hl, by omega, hp⟩
  · rintro ⟨hl, hu, hp⟩
    exact ⟨⟨by omega, by omega, hp⟩, hl, by omega⟩

/-- Literal chronology slabs are disjoint, including at their shared
half-open faces. This statement also supports a zero-cell chronology. -/
theorem slabs_pairwiseDisjoint (movie : Fin 4) (base : Finset (Site 3)) :
    ((Finset.range C.count : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base) := by
  intro k hk j hj hn
  have hk' := Finset.mem_range.mp hk
  have hj' := Finset.mem_range.mp hj
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hku := (mem_extrudedRegion _ _ _ _ _).mp hu
  have hju := (mem_extrudedRegion _ _ _ _ _).mp hv
  have hkw := (C.cell k).width_cast
  have hjw := (C.cell j).width_cast
  rcases lt_or_gt_of_ne hn with hkj | hjk
  · have he : (C.cell k).upper ≤ (C.cell j).lower := by
      rw [C.cell_upper hk', C.cell_lower hj']
      exact C.cut_mono (by omega) hj'.le
    omega
  · have he : (C.cell j).upper ≤ (C.cell k).lower := by
      rw [C.cell_upper hj', C.cell_lower hk']
      exact C.cut_mono (by omega) hk'.le
    omega

/-- Positive complements glue directly over the actual disjoint
slabs. No periodic-height join or nonempty-chronology hypothesis is
needed because every cell has empty array interfaces. -/
theorem tile_cell_complements {P : Finset (Box 4)} (movie : Fin 4)
    (base : Finset (Site 3)) (reserved : Finset (Site 4))
    (hPositive : ∀ k < C.count, FiniteRegionTiling P
      (extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved)) :
    FiniteRegionTiling P (extrudedRegion movie start C.height base \ reserved) := by
  have hCover : (Finset.range C.count).biUnion
      (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved) =
      extrudedRegion movie start C.height base \ reserved := by
    rw [show extrudedRegion movie start C.height base =
      (Finset.range C.count).biUnion (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base)
      from (C.slab_biUnion movie base).symm]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    aesop
  rw [← hCover]
  apply FiniteRegionTiling.biUnion
  · intro k hk j hj hn
    exact (C.slabs_pairwiseDisjoint movie base hk hj hn).mono Finset.sdiff_subset Finset.sdiff_subset
  · intro k hk
    exact hPositive k (Finset.mem_range.mp hk)



end LiteralMovieChronology

namespace StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
variable {ι β : Type*}







/-- On each actual slab, the global physical and two-ended bridge
reserve is exactly its fixed physical extrusion, continuing lanes, and
the two actual endpoint clip families processed on that slab. -/
theorem twoEndedCollectorReserve_readback (C : LiteralMovieChronology start finish M)
    (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → Fin C.count)
    (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut ≤ start)
    (hArrival : ∀ p ∈ J, (X p).arrival = (C.cell (receive p).val).lower)
    (hFit : ∀ p ∈ J, (X p).arrivalWidth ≤ (C.cell (receive p).val).width)
    (hReverseCut : ∀ p ∈ K, (Y p).cut = (C.cell (emit p).val).upper)
    (hReverseArrival : ∀ p ∈ K, finish ≤ (Y p).arrival)
    (hReverseFit : ∀ p ∈ K, (Y p).outgoing.width ≤ (C.cell (emit p).val).width)
    (k : ℕ) (hk : k < C.count) :
    (extrudedRegion movie start C.height physical ∪
      ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells))).filter
        (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) =
      twoEndedCollectorReserve C physical J X receive K Y emit k := by
  rw [Finset.filter_union, Finset.filter_union,
    C.stationary_extrusion_cell_readback movie physical k hk,
    collectorBridgeFamily_readback J X C receive hCut hArrival hFit k hk,
    reverseCollectorBridgeFamily_readback K Y C emit hReverseCut hReverseArrival hReverseFit k hk]
  unfold twoEndedCollectorReserve continuingCollectorLanes activeCollectorClips
  ext u
  simp only [Finset.mem_union, mem_extrudedRegion]
  tauto



/-- The local positive phase fillers see exactly the physical and
continuing-lane complement, with the active original clips removed.
Their disjoint literal slabs tile the whole collector residual outside
the complete two-ended bridge union. No supplied global tiling is used. -/
theorem tile_twoEndedCollector_residual {P : Finset (Box 4)}
    (C : LiteralMovieChronology start finish M) (base physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → Fin C.count)
    (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut ≤ start)
    (hArrival : ∀ p ∈ J, (X p).arrival = (C.cell (receive p).val).lower)
    (hFit : ∀ p ∈ J, (X p).arrivalWidth ≤ (C.cell (receive p).val).width)
    (hReverseCut : ∀ p ∈ K, (Y p).cut = (C.cell (emit p).val).upper)
    (hReverseArrival : ∀ p ∈ K, finish ≤ (Y p).arrival)
    (hReverseFit : ∀ p ∈ K, (Y p).outgoing.width ≤ (C.cell (emit p).val).width)
    (hLocal : ∀ k < C.count, FiniteRegionTiling P
      (extrudedRegion movie (C.cell k).lower (C.cell k).width
          (base \ (physical ∪ continuingCollectorLanes J X (fun p => (receive p).val)
            K Y (fun p => (emit p).val) k)) \
        activeCollectorClips J X (fun p => (receive p).val) K Y (fun p => (emit p).val) k)) :
    FiniteRegionTiling P
      (extrudedRegion movie start C.height (base \ physical) \
        ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells))) := by
  let reserved := extrudedRegion movie start C.height physical ∪
    ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells))
  have hCell (k : ℕ) (hk : k < C.count) :
      extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved =
        extrudedRegion movie (C.cell k).lower (C.cell k).width
          (base \ (physical ∪ continuingCollectorLanes J X (fun p => (receive p).val)
            K Y (fun p => (emit p).val) k)) \
          activeCollectorClips J X (fun p => (receive p).val) K Y (fun p => (emit p).val) k := by
    have hRead := twoEndedCollectorReserve_readback C physical J X receive K Y emit
      hCut hArrival hFit hReverseCut hReverseArrival hReverseFit k hk
    change reserved.filter _ = twoEndedCollectorReserve C physical J X receive K Y emit k at hRead
    have hWidth : (C.cell k).lower + ((C.cell k).width : ℤ) = (C.cell k).upper := by
      have hw := (C.cell k).width_cast
      omega
    have hFilter : extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved =
        extrudedRegion movie (C.cell k).lower (C.cell k).width base \ reserved.filter
          (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_filter, mem_extrudedRegion, hWidth]
      tauto
    rw [hFilter, hRead]
    ext u
    simp only [twoEndedCollectorReserve, Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
    tauto
  have hTile := C.tile_cell_complements movie base reserved (fun k hk => (hCell k hk).symm ▸ hLocal k hk)
  have hWhole : extrudedRegion movie start C.height base \ reserved =
      extrudedRegion movie start C.height (base \ physical) \
        ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells)) := by
    ext u
    simp only [reserved, Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
    tauto
  exact hWhole ▸ hTile

end StraightMovieBridge

end ContinuousRectangleTilings

end

/-! Enumerate the actual sources for unary parking. Throughout the
sequence every stationary footprint is either the unchanged original
or its one prescribed translation. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
  {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
  {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}





theorem unaryOrder_eq_iff {p q : ι} (hp : p ∈ I) (hq : q ∈ I) :
    unaryOrder I p = unaryOrder I q ↔ p = q := by
  simp only [unaryOrder, dif_pos hp, dif_pos hq]
  constructor
  · intro h
    exact congrArg Subtype.val (I.equivFin.injective (Fin.ext h))
  · rintro rfl
    rfl

theorem unaryOrder_pick (k : ℕ) (hk : k < I.card) :
    ∃! p, p ∈ I ∧ unaryOrder I p = k := by
  let q := I.equivFin.symm ⟨k, hk⟩
  have hq : unaryOrder I q.val = k := by
    simp only [unaryOrder, dif_pos q.property, Subtype.coe_eta, q, Equiv.apply_symm_apply]
  refine ⟨q.val, ⟨q.property, hq⟩, ?_⟩
  intro p hp
  exact (unaryOrder_eq_iff hp.1 q.property).mp (hp.2.trans hq.symm)











end ContinuousRectangleTilings.FixedRunParking

end

/-! The successive unary slots keep the exact old-or-parked footpoint
of every other channel. Their two positive connector families can then
be inserted as one literal union. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open StraightMovieBridge
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {arrival : ℤ} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)







theorem continuing_readback (p : ↥I) :
    continuingCollectorLanes Finset.univ D.X (fun q => (index (C := C) (hCount := hCount) q).val)
      Finset.univ D.Y (fun q => (index (C := C) (hCount := hCount) q).val) (unaryOrder I p.val) =
      (I.erase p.val).biUnion (fun q => (R.state (unaryOrder I) (unaryOrder I p.val) q).footprint.finsetCells) := by
  let k := unaryOrder I p.val
  ext u
  simp only [continuingCollectorLanes, index, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, D.Xfoot, D.Yfoot]
  change (∃ q : ↥I, k < unaryOrder I q.val ∧ u ∈ (source q.val).footprint.finsetCells) ∨
    (∃ q : ↥I, unaryOrder I q.val < k ∧ u ∈ (R.parked q.val).footprint.finsetCells) ↔
      ∃ q, (q ≠ p.val ∧ q ∈ I) ∧ u ∈ (R.state (unaryOrder I) k q).footprint.finsetCells
  constructor
  · rintro (⟨q, hq, hu⟩ | ⟨q, hq, hu⟩)
    · have hne : q.val ≠ p.val := by
        intro he
        rw [he] at hq
        exact (lt_irrefl _ hq).elim
      exact ⟨q.val, ⟨hne, q.property⟩, by simpa only [state, if_neg (not_lt_of_gt hq)] using hu⟩
    · have hne : q.val ≠ p.val := by
        intro he
        rw [he] at hq
        exact (lt_irrefl _ hq).elim
      exact ⟨q.val, ⟨hne, q.property⟩, by simpa only [state, if_pos hq] using hu⟩
  · rintro ⟨q, ⟨hne, hq⟩, h⟩
    rcases lt_trichotomy (unaryOrder I q) k with hlt | he | hgt
    · exact Or.inr ⟨⟨q, hq⟩, hlt, by simpa only [state, if_pos hlt] using h⟩
    · exact (hne ((unaryOrder_eq_iff hq p.property).mp he)).elim
    · exact Or.inl ⟨⟨q, hq⟩, hgt, by simpa only [state, if_neg (not_lt_of_gt hgt)] using h⟩

theorem active_readback (p : ↥I) :
    activeCollectorClips Finset.univ D.X (fun q => (index (C := C) (hCount := hCount) q).val)
      Finset.univ D.Y (fun q => (index (C := C) (hCount := hCount) q).val) (unaryOrder I p.val) =
      (D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells := by
  have pick (q : ↥I) : unaryOrder I p.val = unaryOrder I q.val ↔ q = p := by
    rw [unaryOrder_eq_iff p.property q.property, eq_comm]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  ext u
  simp only [activeCollectorClips, index, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, pick, exists_eq_left]

theorem tile_ordered_slots (physical : Finset (Site 3))
    (hStep : ∀ p : ↥I,
      let k := unaryOrder I p.val
      let raw := (I.erase p.val).biUnion (fun q => (R.state (unaryOrder I) k q).footprint.finsetCells)
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
        (ambient.finsetCells \ (physical ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) :
    FiniteRegionTiling P (extrudedRegion movie start C.height (ambient.finsetCells \ physical) \
      ((Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells))) := by
  have hArrive (p : ↥I) : (D.X p).arrival = (C.cell (index (C := C) (hCount := hCount) p).val).lower :=
    congrArg PeriodicMovieClip.start (D.arrivalExact p)
  have hSizeX (p : ↥I) : (D.X p).arrivalWidth ≤ (C.cell (index (C := C) (hCount := hCount) p).val).width := by
    have he : (D.X p).arrivalWidth = D.before p := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    rw [he]
    exact (Nat.le_add_right _ _).trans (D.slotWidth p)
  have hSizeY (p : ↥I) : (D.Y p).outgoing.width ≤ (C.cell (index (C := C) (hCount := hCount) p).val).width := by
    have he : (D.Y p).outgoing.width = D.after p := congrArg PeriodicMovieClip.width (D.departingExact p)
    rw [he]
    exact (Nat.le_add_left _ _).trans (D.slotWidth p)
  apply tile_twoEndedCollector_residual C ambient.finsetCells physical Finset.univ D.X index Finset.univ D.Y index
    (fun p _ => D.beforeCut p) (fun p _ => hArrive p) (fun p _ => hSizeX p)
    (fun p _ => D.afterCut p) (fun p _ => D.finalCut p) (fun p _ => hSizeY p)
  intro k hk
  obtain ⟨p, ⟨hp, he⟩, _⟩ := unaryOrder_pick (I := I) k (hCount ▸ hk)
  let q : ↥I := ⟨p, hp⟩
  have hq : unaryOrder I q.val = k := he
  rw [← hq, D.continuing_readback q, D.active_readback q]
  exact hStep q



end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

end

/-! Apply the constructed positive move to the actual unary parking
slot. All old lanes are the literal original-or-parked registry. The
required source guards are fixed before any source count or chronology.
Only native W geometry and its exact projected complement fill remain
external; the continuing enlargement and physical disjointness do not.
-/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}





end FixedRunParking.UnaryParkingConnectors



theorem unarySlotSourceClearance_bounds (M : ℕ+) (C gridMesh pad : ℕ) (depth : Fin 3 → ℕ) :
    let clearance := unarySlotSourceClearance M C gridMesh pad depth
    0 < clearance ∧ C + 3 * gridMesh ≤ clearance ∧
      pad + (M : ℕ) + (C + (M : ℕ)) ≤ clearance ∧
      pad + (M : ℕ) + (C + 2 * gridMesh) ≤ clearance ∧ ∀ j, depth j ≤ clearance := by
  intro clearance
  have hWall : C + 3 * gridMesh ≤ clearance := (Nat.le_max_left _ _).trans (Nat.le_succ _)
  have hLarge : pad + (M : ℕ) + max (C + (M : ℕ)) (C + 2 * gridMesh) ≤ clearance :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_succ _))
  have hReach := Nat.le_max_left (C + (M : ℕ)) (C + 2 * gridMesh)
  have hGrowth := Nat.le_max_right (C + (M : ℕ)) (C + 2 * gridMesh)
  refine ⟨by dsimp only [clearance, unarySlotSourceClearance]; omega, hWall, by omega, by omega, ?_⟩
  intro j
  exact (Finset.le_sup (Finset.mem_univ j)).trans
    ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_succ _)))



end ContinuousRectangleTilings

end

/-! Read each checked unary slot in the whole collar. Earlier parked
lanes stay in the same projected columns through every local move. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

namespace FixedRunParking.UnaryParkingConnectors

theorem tile_original_collar_withStationary
    {ι κ σ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
    {R : FixedRunParking M movie ambient I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)
    (fixed : Finset σ) (lane : σ → PeriodicMovieClip M movie)
    (physical held : Finset (Site 3)) :
    let lanes := fixed.biUnion (fun q => (lane q).footprint.finsetCells)
    let bridges := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    (∀ p : ↥I,
      let k := unaryOrder I p.val
      let live := (I.erase p.val).disjSum fixed
      let source := Sum.elim (R.state (unaryOrder I) k) lane
      let raw := live.biUnion (fun q => (source q).footprint.finsetCells)
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
        (ambient.finsetCells \ ((physical ∪ held) ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) →
    FiniteRegionTiling P (extrudedRegion movie start C.height (ambient.finsetCells \ held) \
      (extrudedRegion movie start C.height (physical ∪ lanes) ∪ bridges)) := by
  intro lanes bridges hSlots
  have hStep (p : ↥I) :
      let k := unaryOrder I p.val
      let raw := (I.erase p.val).biUnion (fun q => (R.state (unaryOrder I) k q).footprint.finsetCells)
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
        (ambient.finsetCells \ (((physical ∪ lanes) ∪ held) ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells)) := by
    intro k raw
    have h := hSlots p
    dsimp only at h
    have hRaw : ((I.erase p.val).disjSum fixed).biUnion (fun q =>
        ((Sum.elim (R.state (unaryOrder I) k) lane) q).footprint.finsetCells) = raw ∪ lanes := by
      ext u
      simp only [Finset.mem_union, Finset.mem_biUnion, raw, lanes]
      constructor
      · rintro ⟨q | q, hq, hu⟩
        · exact Or.inl ⟨q, Finset.inl_mem_disjSum.mp hq, hu⟩
        · exact Or.inr ⟨q, Finset.inr_mem_disjSum.mp hq, hu⟩
      · rintro (⟨q, hq, hu⟩ | ⟨q, hq, hu⟩)
        · exact ⟨.inl q, Finset.inl_mem_disjSum.mpr hq, hu⟩
        · exact ⟨.inr q, Finset.inr_mem_disjSum.mpr hq, hu⟩
    change FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
      (ambient.finsetCells \ ((physical ∪ held) ∪
        ((I.erase p.val).disjSum fixed).biUnion (fun q =>
          ((Sum.elim (R.state (unaryOrder I) k) lane) q).footprint.finsetCells))) \ _) at h
    rw [hRaw] at h
    simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using h
  have h := D.tile_ordered_slots ((physical ∪ lanes) ∪ held) hStep
  have hRead :
      extrudedRegion movie start C.height (ambient.finsetCells \ ((physical ∪ lanes) ∪ held)) \ bridges =
      extrudedRegion movie start C.height (ambient.finsetCells \ held) \
        (extrudedRegion movie start C.height (physical ∪ lanes) ∪ bridges) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
    tauto
  exact hRead ▸ h

end FixedRunParking.UnaryParkingConnectors



end ContinuousRectangleTilings

end

/-! Read the collector-length bridges inside their original unary
collars, where the shorter positive construction already applies. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

theorem FiniteRegionTiling.replace_reserve_with_same_movie_window
    {P : Finset (Box 4)} (movie : Fin 4) (start : ℤ) (height : ℕ) (base : Finset (Site 3))
    (physical auxiliary original replacement : Finset (Site 4))
    (hSame : original.filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)) =
      replacement.filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)))
    (h : FiniteRegionTiling P (extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ original))) :
    FiniteRegionTiling P (extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ replacement)) := by
  have he : extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ original) =
      extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ replacement) := by
    ext u
    by_cases hs : start ≤ u movie ∧ u movie < start + (height : ℤ)
    · have hm := Finset.ext_iff.mp hSame u
      simp only [Finset.mem_filter, hs, and_true] at hm
      simp only [Finset.mem_sdiff, Finset.mem_union, hm]
    · simp only [Finset.mem_sdiff, mem_extrudedRegion]
      exact ⟨fun hu => (hs ⟨hu.1.1, hu.1.2.1⟩).elim, fun hu => (hs ⟨hu.1.1, hu.1.2.1⟩).elim⟩
  exact he ▸ h

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}

theorem tile_collar_with_extendedArrivals
    (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)
    (Y : ↥I → StraightMovieBridge M movie)
    (fixed held : Finset (Site 3))
    (hRead : (Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => u movie < finish) =
      (Finset.univ.biUnion fun p => (D.Y p).cells).filter (fun u => u movie < finish)) :
    let slab := extrudedRegion movie start C.height (ambient.finsetCells \ held)
    let columns := extrudedRegion movie start C.height fixed
    let before := Finset.univ.biUnion fun p => (D.X p).cells
    FiniteRegionTiling P (slab \ (columns ∪ (before ∪ Finset.univ.biUnion fun p => (D.Y p).cells))) →
    FiniteRegionTiling P (slab \ (columns ∪ (before ∪ Finset.univ.biUnion fun p => (Y p).cells))) := by
  intro slab columns before hTile
  have hEnd : start + (C.height : ℤ) = finish := by have := C.height_cast; omega
  have hEq : (Finset.univ.biUnion fun p => (D.Y p).cells).filter
      (fun u => start ≤ u movie ∧ u movie < start + (C.height : ℤ)) =
      (Finset.univ.biUnion fun p => (Y p).cells).filter
        (fun u => start ≤ u movie ∧ u movie < start + (C.height : ℤ)) := by
    rw [hEnd]
    ext u
    have h := Finset.ext_iff.mp hRead u
    simp only [Finset.mem_filter] at h ⊢
    tauto
  have hTile' : FiniteRegionTiling P (slab \ ((columns ∪ before) ∪ Finset.univ.biUnion fun p => (D.Y p).cells)) := by
    simpa only [Finset.union_assoc] using hTile
  have h := hTile'.replace_reserve_with_same_movie_window movie start C.height
    (ambient.finsetCells \ held) columns before
    (Finset.univ.biUnion fun p => (D.Y p).cells) (Finset.univ.biUnion fun p => (Y p).cells) hEq
  simpa only [Finset.union_assoc] using h

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings

end

/-! Build the positive unary collar from all its actual slots and keep the entire
original stationary reserve, including earlier parked connectors. -/

set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_uniform_groupedUnaryCollar_withStationary_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → capMinimum ≤ pad →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ fine : ℕ+,
    (M : ℕ) ∣ (fine : ℕ) ∧
    let growth := C + 2 * (fine : ℕ)
    let rim := 3 * (fine : ℕ) + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C fine pad depth) (rim + growth)
    let separation := 1 + growth + growth
    let need (axis : Fin 3) := max C (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis))
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    let srcGap := max (guard + (growth : ℤ)) (separation : ℤ)
    ∀ {ι κ σ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish : ℤ}
      (R : FixedRunParking M movie A I source J obstacle gap margin)
      (chron : LiteralMovieChronology start finish M) (hCount : chron.count = I.card)
      (D : FixedRunParking.UnaryParkingConnectors (P := P) R chron hCount finish minWidth)
      (residue : Site 3) (active : Finset κ) (physical held : Finset (Site 3))
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let grouped := active.biUnion (fun i => (obstacle i).finsetCells)
    clearance ≤ margin → srcGap ≤ (gap : ℤ) →
    (∀ j, A.lower j ≤ A.upper j) →
    I.card + fixed.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, (source q).footprint.IsNestedIn A) →
    (∀ q ∈ I, ∀ j, (C : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = A.lower n ∨ (source q).footprint.upper n = A.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper n - (source q).footprint.lower n) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j ∧
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (rawBound : ℤ)) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, A.lower j + (clearance : ℤ) ≤ (source q).footprint.lower j ∧
      (source q).footprint.upper j + (clearance : ℤ) ≤ A.upper j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = A.lower n ∨ (clearance : ℤ) ≤ (source q).footprint.lower n - A.lower n) ∧
      ((source q).footprint.upper n = A.upper n ∨ (clearance : ℤ) ≤ A.upper n - (source q).footprint.upper n)) →
    (∀ q ∈ I, let n := (source q).normal
      A.lower n < (source q).footprint.lower n ∨ (source q).footprint.upper n < A.upper n) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) srcGap) →
    (∀ u ∈ fixed, StationaryUnaryRod A (fixedClip u) C rawBound clearance) →
    (∀ u ∈ fixed, let n := (fixedClip u).normal
      ((fixedClip u).footprint.lower n = A.lower n ∨ (fixedClip u).footprint.upper n = A.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper n - (fixedClip u).footprint.lower n) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint srcGap) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) srcGap) →
    (∀ p : ↥I, need (source p.val).normal ≤ (chron.cell (FixedRunParking.unaryOrder I p.val)).width) →
    (∀ axis, (height + 2 * ((pad : ℤ) + (M : ℤ))) ≤ A.upper axis - A.lower axis) →
    (∀ j, max width (fine : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ guard ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ guard ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) guard) →
    physical ∪ held ⊆ grouped →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) (grouped \ (physical ∪ held)) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ (physical ∪ held)) = 0 →
    ∀ (Y : ↥I → StraightMovieBridge M movie),
      (Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => u movie < finish) =
        (Finset.univ.biUnion fun p => (D.Y p).cells).filter (fun u => u movie < finish) →
    let fixedRaw := fixed.biUnion (fun q => (fixedClip q).footprint.finsetCells)
    FiniteRegionTiling P (extrudedRegion movie start chron.height (A.finsetCells \ held) \
      (extrudedRegion movie start chron.height (physical ∪ fixedRaw) ∪
        ((Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (Y p).cells)))) := by
  obtain ⟨threshold, hThreshold, solve⟩ := hP.exists_uniform_groupedUnaryProcessor_withStationary_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hDM
  obtain ⟨minPort, minPhysical, C, hPort, hPhysicalMin, hC, hCM, solve⟩ := solve M hM hDM
  refine ⟨minPort, minPhysical, C, hPort, hPhysicalMin, hC, hCM, ?_⟩
  intro a ha haM
  obtain ⟨capMin, fineMin, hCap, hFine, solve⟩ := solve a ha haM
  refine ⟨capMin, fineMin, hCap, hFine, ?_⟩
  intro rawBound minWidth pad hMin hPad
  obtain ⟨moveGap, depth, mesh, fine, hFinePer, solve⟩ := solve rawBound minWidth pad hMin hPad
  refine ⟨moveGap, depth, mesh, fine, hFinePer, ?_⟩
  intro growth rim clearance separation need physicalBound nativeCount sourceCount
  obtain ⟨guard, width, height, hGuard, hWidth, hHeight, solve⟩ := solve physicalBound nativeCount sourceCount
  refine ⟨guard, width, height, hGuard, hWidth, hHeight, ?_⟩
  intro srcGap ι κ σ A I source J obstacle gap margin start finish R chron hCount D residue active physical held
    fixed fixedClip registered grouped hClear hGap hOrder hSourceCount hNativeCount hActive
    hSourceNest hSourceSize hContactSource hSourceWidth hSourceWalls hNormal hNonspan hSourcePair hSourceOld
    hFixed hContactFixed hRegistered hFixedPair hFixedNative hSlot hHeightRoom hWidthRoom
    hNativeNest hNativeSize hNativeWalls hNativePair hPhysical hPatch hZero Y hRead fixedRaw
  have hTile := D.tile_original_collar_withStationary fixed fixedClip physical held (fun p =>
    solve R chron hCount D p residue active (physical ∪ held) fixed fixedClip registered
      hClear hGap hOrder hSourceCount hNativeCount hActive hSourceNest hSourceSize hContactSource hSourceWidth
      hSourceWalls hNormal hNonspan hSourcePair hSourceOld hFixed hContactFixed hRegistered hFixedPair hFixedNative
      (hSlot p) (hHeightRoom _) (fun j _ => hWidthRoom j)
      hNativeNest hNativeSize hNativeWalls hNativePair hPhysical hPatch hZero)
  exact D.tile_collar_with_extendedArrivals Y (physical ∪ fixedRaw) held hRead hTile

end ContinuousRectangleTilings

end

/-! Turn a checked literal collar filler into a stage retaining the actual array. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

open scoped Classical

/-- The collar compiler removes the whole positive bridges, including ends
outside its slab. Only their literal intersection with the slab is reserved
by the stage. Array keys, footprints, and individual heights remain unchanged. -/
theorem constantInventory_of_literal_collar
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (A : ArrayBoundary P movie scale) (base physical : Finset (Site 3))
    (bridges : Finset (Site 4)) (start : ℤ) (height : ℕ)
    (hPhysical : physical ⊆ base)
    (hFits : A.Fits (base \ physical) height)
    (hSafe : bridges ∩ extrudedRegion movie start height base ⊆
      extrudedRegion movie start height (base \ (physical ∪ A.footprintSupport)))
    (hTile : FiniteRegionTiling P
      (extrudedRegion movie start height (base \ A.footprintSupport) \
        (extrudedRegion movie start height physical ∪ bridges))) :
    PositiveArrayStage base A A
      (extrudedRegion movie start height physical ∪
        bridges ∩ extrudedRegion movie start height base) start height := by
  let reserve := bridges ∩ extrudedRegion movie start height base
  have hFit : A.Fits base height := fun p hp =>
    ⟨(hFits p hp).1, (hFits p hp).2.trans Finset.sdiff_subset⟩
  have hFull := A.below_union_above_eq_full_support start height
    (fun p hp => (hFits p hp).1)
  refine ⟨hFit, hFit, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset
      (fun u hu => by
        obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
        exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhysical hp⟩)
      Finset.inter_subset_right
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    have hl := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hr := (mem_extrudedRegion _ _ _ _ _).mp hv
    by_cases he : p = q
    · subst q
      exact (not_lt_of_ge hr.1) hl.2.1
    · exact Finset.disjoint_left.mp (A.disjoint hp hq he) hl.2.2 hr.2.2
  · rw [hFull]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hArray := ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
    rcases Finset.mem_union.mp hu with hu | hu
    · have hP := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
      obtain ⟨p, hp, hFoot⟩ := Finset.mem_biUnion.mp hArray
      exact (Finset.mem_sdiff.mp ((hFits p hp).2 hFoot)).2 hP
    · have hFree := ((mem_extrudedRegion _ _ _ _ _).mp (hSafe hu)).2.2
      exact (Finset.mem_sdiff.mp hFree).2 (Finset.mem_union_right _ hArray)
  · rw [hFull]
    have hRegion :
        extrudedRegion movie start height (base \ A.footprintSupport) \
          (extrudedRegion movie start height physical ∪ bridges) =
        extrudedRegion movie start height base \
          ((extrudedRegion movie start height physical ∪ reserve) ∪
            extrudedRegion movie start height A.footprintSupport) := by
      ext u
      simp only [reserve, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
        mem_extrudedRegion]
      tauto
    exact hRegion ▸ hTile

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

end

/-! One literal event, one parking of its original batch, and the following wait. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)





/-- Use the actual positive collar compiled slot by slot. Source and parked
clearance supply the reserve/array disjointness; no separate positive stage
or global exterior tiling is assumed. Earlier parked lanes may be included
literally in `physical`. -/
theorem constantArray_of_literal_collar {scale : ℕ}
    (held : ArrayBoundary P movie scale) (physical : Finset (Site 3))
    (hPhysical : physical ⊆ ambient.finsetCells)
    (hFits : held.Fits (ambient.finsetCells \ physical) C.height)
    (hOriginal : ∀ p ∈ I, (source p).footprint.finsetCells ⊆
      ambient.finsetCells \ (physical ∪ held.footprintSupport))
    (hParked : ∀ p ∈ I, (R.parked p).footprint.finsetCells ⊆
      ambient.finsetCells \ (physical ∪ held.footprintSupport))
    (hTile : FiniteRegionTiling P
      (extrudedRegion movie start C.height (ambient.finsetCells \ held.footprintSupport) \
        (extrudedRegion movie start C.height physical ∪ D.literalBridgeCells))) :
    PositiveArrayStage ambient.finsetCells held held
      (extrudedRegion movie start C.height physical ∪
        D.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish)) start C.height := by
  have hSafe : D.literalBridgeCells ∩ extrudedRegion movie start C.height ambient.finsetCells ⊆
      extrudedRegion movie start C.height
        (ambient.finsetCells \ (physical ∪ held.footprintSupport)) := by
    intro u hu
    obtain ⟨hb, hf⟩ := Finset.mem_inter.mp hu
    obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hf
    refine (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, ?_⟩
    rcases Finset.mem_union.mp hb with hx | hy
    · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
      rw [(D.X p).exactCells, D.Xfoot p] at hx
      exact hOriginal p.val p.property ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2
    · obtain ⟨p, _, hy⟩ := Finset.mem_biUnion.mp hy
      rw [(D.Y p).exactCells, D.Yfoot p] at hy
      exact hParked p.val p.property ((mem_extrudedRegion _ _ _ _ _).mp hy).2.2
  have hStage := PositiveArrayStage.constantInventory_of_literal_collar held ambient.finsetCells physical
    D.literalBridgeCells start C.height hPhysical hFits hSafe hTile
  have hRead : D.literalBridgeCells ∩ extrudedRegion movie start C.height ambient.finsetCells =
      D.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish) := by
    ext u
    have hEnd : start + (C.height : ℤ) = finish := by have h := C.height_cast; omega
    constructor
    · intro hu
      obtain ⟨hb, hf⟩ := Finset.mem_inter.mp hu
      obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hf
      exact Finset.mem_filter.mpr ⟨hb, hl, by omega⟩
    · intro hu
      obtain ⟨hb, hl, hh⟩ := Finset.mem_filter.mp hu
      have hFoot : Fin.removeNth movie u ∈ ambient.finsetCells := by
        rcases Finset.mem_union.mp hb with hx | hy
        · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
          rw [(D.X p).exactCells, D.Xfoot p] at hx
          exact (Finset.mem_sdiff.mp (hOriginal p.val p.property
            ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2)).1
        · obtain ⟨p, _, hy⟩ := Finset.mem_biUnion.mp hy
          rw [(D.Y p).exactCells, D.Yfoot p] at hy
          exact (Finset.mem_sdiff.mp (hParked p.val p.property
            ((mem_extrudedRegion _ _ _ _ _).mp hy).2.2)).1
      exact Finset.mem_inter.mpr ⟨hb, (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, by omega, hFoot⟩⟩
  exact hRead ▸ hStage









end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

end

/-! Compile the actual positive collar for a fixed timed batch, including mixed original emission faces. -/

set_option autoImplicit false
set_option maxHeartbeats 14500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem TwoAxisCondition.exists_uniform_positiveTimedNativeBatch_withClearance_four_p2mProof_fba0bdef548e {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C₀ : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C₀ ∧ C₀ ≤ (M : ℕ) ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ minimumPad : ℕ, 0 < minimumPad ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → minimumPad ≤ pad →
    ∃ clearance separation slotNeed : ℕ, (M : ℕ) ≤ slotNeed ∧ pad + (M : ℕ) ≤ clearance ∧
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ nativeGuard sourceGap room : ℕ, 0 < nativeGuard ∧ 0 < sourceGap ∧ 0 < room ∧
    ∀ {ι κ σ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish : ℤ}
      (F : FixedRunParking M movie A I source J obstacle gap margin)
      (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
      (E : F.UnaryParkingConnectors (P := P) C hCount finish minWidth)
      (_residue : Site 3) (active : Finset κ) (physical : Finset (Site 3))
      {scale : ℕ} (held : ArrayBoundary P movie scale)
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let fixedRaw := fixed.biUnion (fun q => (fixedClip q).footprint.finsetCells)
    clearance ≤ margin → sourceGap ≤ gap → I.card + fixed.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, StationaryUnaryRod A (source q) C₀ rawBound clearance) →
    (∀ q ∈ I, let j := (source q).normal
      ((source q).footprint.lower j = A.lower j ∨ (source q).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ u ∈ fixed, StationaryUnaryRod A (fixedClip u) C₀ rawBound clearance) →
    (∀ u ∈ fixed, let j := (fixedClip u).normal
      ((fixedClip u).footprint.lower j = A.lower j ∨ (fixedClip u).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper j - (fixedClip u).footprint.lower j) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint (sourceGap : ℤ)) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ k < C.count, slotNeed ≤ (C.cell k).width) → (M : ℕ) ≤ C.height →
    (∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) →
    (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) (nativeGuard : ℤ)) →
    (active.biUnion fun q => (obstacle q).finsetCells) = physical ∪ held.footprintSupport →
    Disjoint physical held.footprintSupport →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (A.finsetCells \ ((physical ∪ fixedRaw) ∪ held.footprintSupport)) = 0 →
    PositiveArrayStage A.finsetCells held held
      (extrudedRegion movie start C.height (physical ∪ fixedRaw) ∪ E.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish))
      start C.height := by
  obtain ⟨D, hD, build⟩ := hP.exists_uniform_groupedUnaryCollar_withStationary_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimumPort, minimumPhysical, C₀, hPort, hPhysical, hC, hCM, build⟩ := build M hM hDM
  refine ⟨minimumPort, minimumPhysical, C₀, hPort, hPhysical, hC, hCM, ?_⟩
  intro a ha haPhase
  obtain ⟨minimumPad, _, hPad, _, build⟩ := build a ha haPhase
  refine ⟨minimumPad, hPad, ?_⟩
  intro rawBound minWidth pad hMinWidth hMinPad
  obtain ⟨moveGap, depth, mesh, fine, _, build⟩ := build rawBound minWidth pad hMinWidth hMinPad
  let growth := C₀ + 2 * (fine : ℕ)
  let rim := 3 * (fine : ℕ) + (1 + growth)
  let clearance := max (unarySlotSourceClearance M C₀ fine pad depth) (rim + growth)
  let separation := 1 + growth + growth
  let need (axis : Fin 3) := max C₀ (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis))
  let slotNeed := max (M : ℕ) ((Finset.univ : Finset (Fin 3)).sup need)
  have hPadClear : pad + (M : ℕ) ≤ clearance :=
    (Nat.le_add_right _ _).trans ((unarySlotSourceClearance_bounds M C₀ fine pad depth).2.2.1.trans (le_max_left _ _))
  refine ⟨clearance, separation, slotNeed, le_max_left _ _, hPadClear, ?_⟩
  intro physicalBound nativeCount sourceCount
  obtain ⟨ng, wz, hz, hng, hwz, hhz, solve⟩ := build physicalBound nativeCount sourceCount
  let srcGap := max (ng + (growth : ℤ)) (separation : ℤ)
  let nativeGuard := ng.toNat
  let sourceGap := srcGap.toNat
  let room := max (max wz.toNat (fine : ℕ)) (hz.toNat + 2 * (pad + (M : ℕ)))
  have hSG : 0 < srcGap := (by dsimp only [separation]; positivity : (0 : ℤ) < (separation : ℤ)).trans_le (le_max_right _ _)
  have hNative : (nativeGuard : ℤ) = ng := Int.toNat_of_nonneg hng.le
  have hSource : (sourceGap : ℤ) = srcGap := Int.toNat_of_nonneg hSG.le
  refine ⟨nativeGuard, sourceGap, room, Int.ofNat_lt.mp (by rw [hNative]; exact hng),
    Int.ofNat_lt.mp (by rw [hSource]; exact hSG), ?_, ?_⟩
  · have h : 0 < wz.toNat := Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hwz.le]; exact hwz)
    exact h.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  intro ι κ σ A I source J obstacle gap margin start finish F C hCount E residue active physical scale held
    fixed fixedClip registered fixedRaw hMargin hGap hCountI hCountJ hActive hRod hContact hMinPort hPair hSourceRaw
    hFixed hContactFixed hRegistered hFixedPair hFixedActive hSlots hHeight hHeldHeight hRoom
    hNest hSize hWalls hNativePair hRead hDis hZero
  have hWide (j : Fin 3) : max wz (fine : ℤ) ≤ A.upper j - A.lower j := by
    have h := (Int.ofNat_le.mpr (le_max_left _ _) : ((max wz.toNat (fine : ℕ) : ℕ) : ℤ) ≤ room).trans (hRoom j)
    simpa only [Nat.cast_max, Int.toNat_of_nonneg hwz.le] using h
  have hHigh (j : Fin 3) : hz + 2 * ((pad : ℤ) + (M : ℤ)) ≤ A.upper j - A.lower j := by
    have h := (Int.ofNat_le.mpr (le_max_right _ _) : ((hz.toNat + 2 * (pad + (M : ℕ)) : ℕ) : ℤ) ≤ room).trans (hRoom j)
    push_cast at h
    simpa only [Int.toNat_of_nonneg hhz.le] using h
  have hPatch : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      ((active.biUnion fun q => (obstacle q).finsetCells) \ (physical ∪ held.footprintSupport)) := by
    rw [hRead, Finset.sdiff_self]
    exact FiniteRegionTiling.empty _
  have hSrc (p : ι) (hp : p ∈ I) (q : κ) (hq : q ∈ J) :
      (source p).footprint.SeparatedBy (obstacle q) srcGap := by
    rw [← hSource]
    exact hSourceRaw p hp q hq
  have hFixedNative (p : σ) (hp : p ∈ fixed) :
      (fixedClip p).footprint.finsetCells ⊆ A.finsetCells \ (physical ∪ held.footprintSupport) := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨(hFixed p hp).nested.finsetCells_subset hu, ?_⟩
    rw [← hRead]
    rintro h
    obtain ⟨q, hq, hq'⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp ((hFixedActive p hp q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hu hq'
  have hZero' : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (A.finsetCells \ (physical ∪ held.footprintSupport)) = 0 := by
    have hBalance := finiteRegionCharge_sdiff_neutral_reserves (A.finsetCells \ (physical ∪ held.footprintSupport))
      fixed (fun p => (fixedClip p).footprint.finsetCells) hFixedNative
      (fun p hp q hq hn => (hFixedPair hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _))
      (fun p _ => (fixedClip p).footprint_neutral hP hM)
    change finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      ((A.finsetCells \ (physical ∪ held.footprintSupport)) \ fixedRaw) = _ at hBalance
    rw [sdiff_sdiff] at hBalance
    change finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (A.finsetCells \ ((physical ∪ held.footprintSupport) ∪ fixedRaw)) = _ at hBalance
    rw [Finset.union_assoc, Finset.union_comm held.footprintSupport, ← Finset.union_assoc, hZero] at hBalance
    exact hBalance.symm
  have hFill := solve F C hCount E residue active physical held.footprintSupport fixed fixedClip registered
    hMargin ((le_of_eq hSource.symm).trans (Int.ofNat_le.mpr hGap))
    (fun j => by have h := hRoom j; have h0 := Int.natCast_nonneg room; omega)
    hCountI hCountJ hActive
    (fun p hp => (hRod p hp).nested) (fun p hp => (hRod p hp).minWidth) hContact
    (fun p hp j hj => ⟨hMinPort p hp j hj, (hRod p hp).maxWidth j hj⟩)
    (fun p hp => (hRod p hp).transverse) (fun p hp => (hRod p hp).normal) (fun p hp => (hRod p hp).nonspan)
    hPair hSrc hFixed hContactFixed hRegistered
    (by simpa only [hSource] using hFixedPair) (by simpa only [hSource] using hFixedActive)
    (fun p => ((Finset.le_sup (f := need) (Finset.mem_univ _)).trans (le_max_right _ _)).trans
      (hSlots _ (hCount.symm ▸ FixedRunParking.unaryOrder_lt p.property)))
    hHigh hWide hNest hSize (by simpa only [hNative] using hWalls) (by simpa only [hNative] using hNativePair)
    hRead.ge hPatch hZero' E.Y rfl
  have hTile : FiniteRegionTiling P
      (extrudedRegion movie start C.height (A.finsetCells \ held.footprintSupport) \
        (extrudedRegion movie start C.height (physical ∪ fixedRaw) ∪ E.literalBridgeCells)) := hFill
  have hBase : physical ∪ held.footprintSupport ⊆ A.finsetCells := by
    rw [← hRead]
    exact Finset.biUnion_subset.mpr (fun q hq => (hNest q hq).finsetCells_subset)
  have hFixedBase : fixedRaw ⊆ A.finsetCells \ (physical ∪ held.footprintSupport) :=
    Finset.biUnion_subset.mpr hFixedNative
  have hSafe (L : HalfOpenLatticeBox 3) (hLn : L.IsNestedIn A)
      (hClear : ∀ i ∈ J, L.SeparatedBy (obstacle i) (sourceGap : ℤ)) :
      L.finsetCells ⊆ A.finsetCells \ ((physical ∪ fixedRaw) ∪ held.footprintSupport) := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨hLn.finsetCells_subset hu, ?_⟩
    have he : (physical ∪ fixedRaw) ∪ held.footprintSupport =
        (active.biUnion fun q => (obstacle q).finsetCells) ∪ fixedRaw := by rw [hRead]; ac_rfl
    rw [he]
    rintro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨q, hq, hBox⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp ((hClear q (hActive hq)).disjoint_finsetCells (Int.natCast_nonneg _)) hu hBox
    · obtain ⟨q, hq, hBox⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hr, he⟩ := hRegistered q hq
      rw [← he] at hBox
      exact Finset.disjoint_left.mp ((hClear _ hr).disjoint_finsetCells (Int.natCast_nonneg _)) hu hBox
  refine E.constantArray_of_literal_collar held (physical ∪ fixedRaw)
    (Finset.union_subset (Finset.subset_union_left.trans hBase) (hFixedBase.trans Finset.sdiff_subset)) ?_ ?_ ?_ hTile
  · intro p hp
    refine ⟨(hHeldHeight p hp).trans hHeight, ?_⟩
    intro u hu
    have hu' : u ∈ held.footprintSupport := Finset.mem_biUnion.mpr ⟨p, hp, hu⟩
    refine Finset.mem_sdiff.mpr ⟨hBase (Finset.mem_union_right _ hu'), ?_⟩
    rintro h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp hDis h hu'
    · exact (Finset.mem_sdiff.mp (hFixedBase h)).2 (Finset.mem_union_right _ hu')
  · exact fun p hp => hSafe (source p).footprint (hRod p hp).nested (hSourceRaw p hp)
  · exact fun p hp => hSafe (F.parked p).footprint (F.nested p hp)
      (fun q hq => (F.clears_obstacles p hp q hq).lower_gap (Int.ofNat_le.mpr hGap))






end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_positiveTimedNativeBatch_withClearance_four_p2mProof_fba0bdef548e := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_positiveTimedNativeBatch_withClearance_four_p2mProof_fba0bdef548e
