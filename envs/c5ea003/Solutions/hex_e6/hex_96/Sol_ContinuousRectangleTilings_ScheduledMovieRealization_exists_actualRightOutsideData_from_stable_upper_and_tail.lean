-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualRightOutsideData_from_stable_upper_and_tail
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:23:39.818019+00:00
-- url     : https://prove2.me/submissions/cf52763e-b8fe-4321-932c-3448485fc243

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_43.hex_80.Def_RectangleTilingsCausalOrdinaryOwnership
import Definitions.hex_d0.hex_b8.Def_RectangleTilingsOrdinaryBankPhysicalAvoidance
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_94.hex_ad.Def_RectangleTilingsUnaryPhaseForeignRegistry
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_62.hex_23.Def_RectangleTilingsActualSpineRestoreGroupedPhysical
import Definitions.hex_79.hex_99.Def_RectangleTilingsReindexFiniteCharge
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_21.hex_c8.Def_RectangleTilingsExactGuardedArrayMachine
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_8d.hex_39.Def_RectangleTilingsCollectorMachineSourceInterleave
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_71.hex_a5.Def_RectangleTilingsActualStableRightLedger
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_f8.hex_63.Def_RectangleTilingsActualRightOutsideData
import Definitions.hex_12.hex_b8.Def_RectangleTilingsActualOutsideRightRetiming
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Theorems.hex_26.hex_04.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_exists_actualRightOutsideData_from_upper_and_tail

/-! The complete forward and backward worlds have the same outside
reserves when their opposite-side channel family is added. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

theorem cells_subset_ambientBox
    {M : ℕ+} {movie : Fin 4} (X : StraightMovieBridge M movie) (A : HalfOpenLatticeBox 4)
    (hStart : A.lower movie ≤ X.outgoing.start) (hEnd : X.arrival + (X.arrivalWidth : ℤ) ≤ A.upper movie)
    (hBase : X.outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells) :
    X.cells ⊆ A.finsetCells := by
  intro u hu
  obtain ⟨hl, hh, hb⟩ := (X.mem_cells_iff_interval u).mp hu
  apply (A.mem_finsetCells_iff u).mpr
  intro j
  by_cases hj : j = movie
  · subst j
    exact ⟨hStart.trans hl, hh.trans_le hEnd⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact ((projectedLatticeBox A movie).mem_finsetCells_iff _).mp (hBase hb) k



end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical







end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical







end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Full-normal bank envelopes are separated from every original physical
wrapper. All later retimings of an occupied lane use the same footprint. -/
set_option autoImplicit false
set_option maxHeartbeats 7800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {phase : Site 3} {keys : Finset τ} {room : HalfOpenLatticeBox 3} {side bankGap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
    (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle room) side bankGap margin)





theorem bankBridge_avoids_actualPhysical {v : τ} {n : Fin 3} (hv : v ∈ keys)
    (Y : StraightMovieBridge M movie) (hY : Y.outgoing.footprint.IsNestedIn (L.box (v, n))) (reverse : Bool) :
    Disjoint Y.cells (if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical) := by
  have hFoot (u : Site 4) :
      u ∈ (if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical) →
      ∃ i ∈ I, movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox i) movie).finsetCells := by
    have nested (s : Site 4) (hs : s ∈ W.wrappedPhysical) :
        ∃ i ∈ I, movie.removeNth s ∈ (projectedLatticeBox (W.physicalBox i) movie).finsetCells := by
      obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp hs
      refine ⟨i, hi, ((projectedLatticeBox (W.physicalBox i) movie).mem_finsetCells_iff _).mpr ?_⟩
      intro j
      exact ((W.physicalBox i).mem_finsetCells_iff s).mp hsi (movie.succAbove j)
    cases reverse
    · exact nested u
    · intro h
      change u ∈ reflectRegion movie 0 W.wrappedPhysical at h
      obtain ⟨i, hi, hu⟩ := nested (reflectSite movie 0 u) ((mem_reflectRegion movie 0 _ _).mp h)
      have he : movie.removeNth (reflectSite movie 0 u) = movie.removeNth u := by
        funext j
        simp [reflectSite, Fin.removeNth]
      exact ⟨i, hi, he ▸ hu⟩
  refine Finset.disjoint_left.mpr ?_
  intro u hu hx
  obtain ⟨i, hi, hProj⟩ := hFoot u hx
  have hSep := L.clears_obstacles (v, n) hv (.inl i) (Finset.inl_mem_disjSum.mpr hi)
  exact Finset.disjoint_left.mp (hSep.disjoint_finsetCells (Int.natCast_nonneg bankGap))
    (hY.finsetCells_subset ((Y.movieCells_mem u).mp hu).2.2) hProj





end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The earlier ordinary cells retain the exact ownership of the run
channels that they actually removed from the wrapped physical world. -/
set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}





theorem whole_channels_eq_by_cell (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k) :
    (Finset.univ : Finset (Key D)).biUnion (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells) =
      (Finset.univ : Finset (Fin C.count)).biUnion (fun k => (D k).channelCells) := by
  ext u
  constructor
  · intro h
    obtain ⟨⟨k, p⟩, _, hp⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩⟩
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_biUnion.mpr ⟨⟨k, p⟩, Finset.mem_univ _, hp⟩

theorem whole_channels_owned_by_cell (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (physical : Finset (Site 4)) (owner : Fin C.count → Finset (Site 4))
    (hOwner : ∀ k, (D k).channelCells ∩ physical = owner k) :
    ((Finset.univ : Finset (Key D)).biUnion (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells)) ∩ physical =
      (Finset.univ : Finset (Fin C.count)).biUnion owner := by
  rw [whole_channels_eq_by_cell]
  ext u
  constructor
  · intro h
    obtain ⟨hk, hp⟩ := Finset.mem_inter.mp h
    obtain ⟨k, _, hx⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hOwner k ▸ Finset.mem_inter.mpr ⟨hx, hp⟩⟩
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hx, hp⟩ := Finset.mem_inter.mp ((hOwner k).symm ▸ hk)
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hx⟩, hp⟩

theorem whole_channels_reflected_ownership (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (physical : Finset (Site 4)) (owner : Fin C.count → Finset (Site 4))
    (hOwner : ∀ k, (D k).channelCells ∩ reflectRegion movie 0 physical = reflectRegion movie 0 (owner k)) :
    ((Finset.univ : Finset (Key D)).biUnion (fun p => ((originalAt D p).reflect 0).cells ∪ ((parkedAt D p).reflect 0).cells)) ∩
      physical = (Finset.univ : Finset (Fin C.count)).biUnion owner := by
  have h := whole_channels_owned_by_cell D (reflectRegion movie 0 physical) (fun k => reflectRegion movie 0 (owner k)) hOwner
  have hr : reflectRegion movie 0 ((Finset.univ : Finset (Key D)).biUnion
      (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells)) =
      (Finset.univ : Finset (Key D)).biUnion
        (fun p => ((originalAt D p).reflect 0).cells ∪ ((parkedAt D p).reflect 0).cells) := by
    rw [reflectRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    rw [reflectRegion_union, StraightMovieBridge.reflect_cells, StraightMovieBridge.reflect_cells]
  ext u
  let x := reflectSite movie 0 u
  have he := Finset.ext_iff.mp h x
  have hR : reflectRegion movie 0 ((Finset.univ : Finset (Fin C.count)).biUnion owner) =
      (Finset.univ : Finset (Fin C.count)).biUnion (fun k => reflectRegion movie 0 (owner k)) :=
    reflectRegion_biUnion _ _ _ _
  rw [← hR, Finset.mem_inter] at he
  rw [← hr, Finset.mem_inter]
  simp only [mem_reflectRegion] at he ⊢
  have hx : reflectSite movie 0 x = u := reflectSite_involutive movie 0 u
  rwa [hx] at he

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! Retiming a parked clip preserves its normal interval, while its
actual selected bank box certifies the new transverse clearances. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings





namespace ProjectedArray



namespace OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
  {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {side gap margin ports : ℕ} {P : Finset (Box 4)}
  {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ}
  {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
  (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))

include F in
theorem FixedBankCertificate.collector_retimedGeometry
    {cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (hMargin : rodClearance ≤ margin)
    (G : ∀ p : Key D, OutsidePortGeometry A (originalAt D p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (forward : Bool) (p : Key D) :
    let clip := if forward then (Y p).outgoing else ((Y p).reflect 0).outgoing
    clip.footprint.IsNestedIn (L.box (FixedBankCertificate.familyKey F p, clip.normal)) ∧
      OutsidePortGeometry A clip cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  intro clip
  have hFoot : clip.footprint = (parkedAt D p).outgoing.footprint := by
    change (if forward then (Y p).outgoing else ((Y p).reflect 0).outgoing).footprint =
      (parkedAt D p).outgoing.footprint
    have h := congrArg PeriodicMovieClip.footprint (hOut p)
    cases forward
    · simpa only [Bool.false_eq_true, if_false] using h
    · simpa only [if_true] using h
  have hNormal : clip.normal = (parkedAt D p).outgoing.normal := by
    change (if forward then (Y p).outgoing else ((Y p).reflect 0).outgoing).normal =
      (parkedAt D p).outgoing.normal
    have h := congrArg PeriodicMovieClip.normal (hOut p)
    cases forward
    · simpa only [Bool.false_eq_true, if_false] using h
    · simpa only [if_true] using h
  have hLane : clip.footprint.IsNestedIn (L.box (FixedBankCertificate.familyKey F p, clip.normal)) := by
    rw [hFoot, hNormal]
    exact (F p.1).parked_in_bank p.2
  have hKey : FixedBankCertificate.familyKey F p ∈ I := (F p.1).key_mem p.2
  obtain ⟨shift, hFix, hAxis, hShape⟩ := (F p.1).parked_shape p.2
  refine ⟨hLane, (G p).transport shift hFix (hNormal.trans hAxis) (hFoot.trans hShape) ?_ ?_⟩
  · intro j
    have h := hLane j
    have hBase := L.nested (FixedBankCertificate.familyKey F p, clip.normal) hKey j
    exact ⟨hBase.1.trans h.1, h.2.1, h.2.2.trans hBase.2.2⟩
  · intro j hj
    have h := hLane j
    have hWalls := L.transverse_margin (FixedBankCertificate.familyKey F p, clip.normal) hKey j hj
    have hC := Int.ofNat_le.mpr hMargin
    exact ⟨by have hLo := h.1; have hWall := hWalls.1; omega,
      by have hHi := h.2.2; have hWall := hWalls.2; omega⟩

end OutsideCellBatch

namespace LiteralMoviePorts.OrientedUnaryParkingPlan



end LiteralMoviePorts.OrientedUnaryParkingPlan
end ProjectedArray
end ContinuousRectangleTilings

end

/-! Retiming within the fixed bank preserves the physical ownership of
the upper prefix and the ordinary backward cells. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

theorem wholeRetimedRight_ownership
    {ι α τ : Type} [DecidableEq ι] [Fintype α] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {phase : Site 3} {keys : Finset τ} {room : HalfOpenLatticeBox 3} {side bankGap margin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle room) side bankGap margin)
    {start finish : ℤ} (T : LiteralMovieChronology start finish M)
    (D : ∀ k : Fin T.count, OutsideCellBatch T movie (projectedLatticeBox A movie).finsetCells k)
    {ports : ℕ} {address : Fin T.count × Fin ports ↪ τ}
    (cert : ∀ k, FixedBankCertificate (P := P) bank address (D k))
    (capX capY : α → StraightMovieBridge M movie) (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (capRuns : Finset (Site 4)) (tailOwner : Fin T.count → Finset (Site 4))
    (hCap : (Finset.univ.biUnion fun p => ((capX p).reflect 0).cells ∪ ((capY p).reflect 0).cells) ∩ W.wrappedPhysical = capRuns)
    (hTail : ∀ k, (D k).channelCells ∩ reflectRegion movie 0 W.wrappedPhysical = reflectRegion movie 0 (tailOwner k)) :
    let XR := Sum.elim (fun p => (capX p).reflect 0) (fun p => (originalAt D p).reflect 0)
    let YR := Sum.elim (fun p => (capY p).reflect 0) (fun p => (Y p).reflect 0)
    (Finset.univ.biUnion fun p => (XR p).cells ∪ (YR p).cells) ∩ W.wrappedPhysical = capRuns ∪ Finset.univ.biUnion tailOwner := by
  intro XR YR
  have hOwner := whole_channels_reflected_ownership D W.wrappedPhysical tailOwner hTail
  have hOld (p : Key D) : Disjoint (((parkedAt D p).reflect 0).cells) W.wrappedPhysical :=
    W.bankBridge_avoids_actualPhysical bank (cert p.1 |>.key_mem p.2) ((parkedAt D p).reflect 0)
      (cert p.1 |>.parked_in_bank p.2) false
  have hNew (p : Key D) : Disjoint (((Y p).reflect 0).cells) W.wrappedPhysical := by
    refine W.bankBridge_avoids_actualPhysical bank (n := (parkedAt D p).outgoing.normal)
      (cert p.1 |>.key_mem p.2) ((Y p).reflect 0) ?_ false
    change (Y p).outgoing.footprint.IsNestedIn (bank.box (FixedBankCertificate.familyKey cert p, (parkedAt D p).outgoing.normal))
    rw [hOut p]
    exact (cert p.1).parked_in_bank p.2
  have hNewRead : (Finset.univ.biUnion fun p => ((originalAt D p).reflect 0).cells ∪ ((Y p).reflect 0).cells) ∩
      W.wrappedPhysical = Finset.univ.biUnion tailOwner := by
    rw [← hOwner]
    ext u
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨p, hx | hy⟩, hp⟩
      · exact ⟨⟨p, Or.inl hx⟩, hp⟩
      · exact (Finset.disjoint_left.mp (hNew p) hy hp).elim
    · rintro ⟨⟨p, hx | hy⟩, hp⟩
      · exact ⟨⟨p, Or.inl hx⟩, hp⟩
      · exact (Finset.disjoint_left.mp (hOld p) hy hp).elim
  have hSplit : (Finset.univ.biUnion fun p => (XR p).cells ∪ (YR p).cells) =
      (Finset.univ.biUnion fun p => ((capX p).reflect 0).cells ∪ ((capY p).reflect 0).cells) ∪
      (Finset.univ.biUnion fun p => ((originalAt D p).reflect 0).cells ∪ ((Y p).reflect 0).cells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨p, hp⟩ => p.casesOn (fun q h => Or.inl ⟨q, h⟩) (fun q h => Or.inr ⟨q, h⟩) hp,
      fun h => h.elim (fun ⟨p, hp⟩ => ⟨Sum.inl p, hp⟩) (fun ⟨p, hp⟩ => ⟨Sum.inr p, hp⟩)⟩
  rw [hSplit, Finset.union_inter_distrib_right, hCap, hNewRead]

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The last cap clip and the ordinary suffix share a single retiming.
Their original cuts, selected slots and protected-run ownership are
read from the stable positive outside construction. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 15000
noncomputable section

namespace ContinuousRectangleTilings



end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch StraightMovieBridge
open scoped Classical BigOperators

variable {ι τ α : Type} [DecidableEq ι] [Fintype α] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {phase : Site 3} {keys : Finset τ} {machine : HalfOpenLatticeBox 3} {side bankGap bankMargin : ℕ}
  (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
    (bankObstacleKeys I) (W.bankObstacle machine) side bankGap bankMargin)
  {start : ℤ} {centerStart centerFinish : ℤ} (C : LiteralMovieChronology centerStart centerFinish M)
  {events : ℕ} (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)
  {scale arrayGap arrayCount sourceCount cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}



include bank C room in
theorem exists_actualRightOutsideData_from_stable_upper_and_tail_p2mProof_1bea7e1f6ff2
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (T : LiteralMovieChronology start (-S.outsideStart) M)
    (D : ∀ k : Fin T.count, OutsideCellBatch T movie (projectedLatticeBox A movie).finsetCells k)
    {ports : ℕ} {address : Fin T.count × Fin ports ↪ τ}
    (cert : ∀ k, FixedBankCertificate (P := P) bank address (D k))
    {capRuns : Finset (Site 4)}
    (cap : W.StableRightCapLedger bank start α cutoff minimum pad rawBound sourceGuard rodMinimum
      rodClearance exteriorMinimum capRuns)
    (hSeparateKey : ∀ p q, cap.key p ≠ FixedBankCertificate.familyKey cert q)
    (hTailArrival : ∀ p : Key D, (parkedAt D p).arrival = -S.outsideStart)
    (hTailWidth : ∀ p : Key D, minimum ≤ (parkedAt D p).arrivalWidth ∧
      (parkedAt D p).arrivalWidth < minimum + (M : ℕ))
    (hStart : -A.upper movie ≤ start) (hFinish : start ≤ -S.outsideStart)
    (rightRuns : Finset (Site 4)) (tailOwner : Fin T.count → Finset (Site 4))
    (hTailOwner : ∀ k, (D k).channelCells ∩ reflectRegion movie 0 W.wrappedPhysical = reflectRegion movie 0 (tailOwner k))
    (hOwners : capRuns ∪ Finset.univ.biUnion tailOwner = rightRuns)
    (final : ArrayBoundary P movie scale) (placement : EndpointArrayPlacement room true arrayGap final)
    (hArrayCount : final.carriers.card ≤ arrayCount) (hSourceCount : Fintype.card (α ⊕ Key D) ≤ sourceCount)
    (hMargin : rodClearance ≤ bankMargin)
    (hRaw : minimum + (M : ℕ) ≤ rawBound)
    (stock : ∀ p : Key D, OutsidePortGeometry (projectedLatticeBox A movie) (originalAt D p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (hCenterCount : C.count = 3 * (M : ℕ)) (hCenterStart : A.lower movie ≤ centerStart)
    (hCenterWidth : ∀ k < C.count, minimum + (M : ℕ) ≤ (C.cell k).width)
    (retime : RightOutsideRetiming P M movie C (-S.outsideStart) (max cutoff minimum)) :
    (∀ (capArrivals : α → StraightMovieBridge M movie) (tailArrivals : Key D → StraightMovieBridge M movie),
      (∀ p, (capArrivals p).outgoing = (cap.parked p).outgoing) →
      (∀ p, -S.outsideStart ≤ (capArrivals p).arrival) →
      (∀ p, ((capArrivals p).cells.filter fun u => u movie < -S.outsideStart) =
        ((cap.parked p).cells.filter fun u => u movie < -S.outsideStart)) →
      (∀ p, (tailArrivals p).outgoing = (parkedAt D p).outgoing) →
      (∀ p, -S.outsideStart ≤ (tailArrivals p).arrival) →
      reflectRegion movie 0 (Finset.univ.biUnion fun p => (cap.original p).cells ∪ (capArrivals p).cells) ⊆ A.finsetCells →
      let XR := Sum.elim (fun p => (cap.original p).reflect 0) (fun p => (originalAt D p).reflect 0)
      let YR := Sum.elim (fun p => (capArrivals p).reflect 0) (fun p => (tailArrivals p).reflect 0)
      let world := Finset.univ.biUnion fun p => (XR p).cells ∪ (YR p).cells
      ∃ right : ArrayBoundary P movie scale, right.PhaseMatched M final ∧
        PositiveArrayStage (projectedLatticeBox A movie).finsetCells right (ArrayBoundary.empty P movie scale)
          ((W.wrappedPhysical ∪ world) ∩
            extrudedRegion movie S.outsideStart S.rightHeight (projectedLatticeBox A movie).finsetCells)
          S.outsideStart S.rightHeight) →
    ∃ data : W.ActualRightOutsideData bank C room (α ⊕ Key D) scale arrayGap arrayCount sourceCount cutoff minimum
      pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum rightRuns,
      (∀ p, data.address (Sum.inl p) = cap.key p) ∧
      (∀ p, data.address (Sum.inr p) = FixedBankCertificate.familyKey cert p) := by
  intro stage
  let base := projectedLatticeBox A movie
  let old := Sum.elim cap.parked (parkedAt D)
  have hOldStock (p : α ⊕ Key D) : OutsidePortGeometry base (old p).outgoing cutoff minimum pad rawBound sourceGuard
      rodMinimum rodClearance exteriorMinimum := by
    rcases p with p | p
    · exact cap.geometry p
    · exact (FixedBankCertificate.collector_retimedGeometry cert hMargin stock (parkedAt D) (fun _ => rfl) true p).2
  have hOldArrival (p : α ⊕ Key D) : (old p).arrival = -S.outsideStart := by
    rcases p with p | p
    · exact cap.parked_arrival p
    · exact hTailArrival p
  have hOldWidth (p : α ⊕ Key D) : minimum ≤ (old p).arrivalWidth ∧ (old p).arrivalWidth < minimum + (M : ℕ) := by
    rcases p with p | p
    · exact cap.terminal_width p
    · exact hTailWidth p
  obtain ⟨Y, hY, hCenter⟩ := retime old hOldArrival
    (fun p j hj => ((hOldStock p).collector.short_widths j hj).1)
    (fun p k hk => (hOldWidth p).2.le.trans (hCenterWidth k hk))
  let capY := fun p : α => Y (Sum.inl p)
  let tailY := fun p : Key D => Y (Sum.inr p)
  let YR := Sum.elim (fun p => (capY p).reflect 0) (fun p => (tailY p).reflect 0)
  have hSame : (fun p => (Y p).reflect 0) = YR := by
    funext p
    cases p <;> rfl
  have hAt (p : α ⊕ Key D) : (Y p).reflect 0 = YR p := congrFun hSame p
  have hCenter' (p : α ⊕ Key D) :
      (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width ∧
      centerStart ≤ (YR p).outgoing.start := by
    have hp := hCenter p
    dsimp only at hp
    simpa only [hAt p, hSame] using hp
  have hCapOut (p : α) : (capY p).outgoing = (cap.parked p).outgoing := (hY (Sum.inl p)).1
  have hTailOut (p : Key D) : (tailY p).outgoing = (parkedAt D p).outgoing := (hY (Sum.inr p)).1
  have hCapArrive (p : α) : -S.outsideStart ≤ (capY p).arrival := (hY (Sum.inl p)).2.2.1
  have hTailArrive (p : Key D) : -S.outsideStart ≤ (tailY p).arrival := (hY (Sum.inr p)).2.2.1
  have hCapPositive (p : α) : FiniteRegionTiling P (cap.original p).cells ∧ FiniteRegionTiling P (capY p).cells :=
    ⟨cap.positive p, (hY (Sum.inl p)).2.2.2.1⟩
  have hCapNest (p : α) : (capY p).outgoing.footprint.IsNestedIn (bank.box (cap.key p, (capY p).outgoing.normal)) := by
    rw [hCapOut p]
    exact cap.nest p
  have hCapBounds (p : α) : -A.upper movie ≤ (capY p).outgoing.start ∧ (capY p).cut ≤ -S.outsideStart ∧
      -S.outsideStart ≤ (capY p).arrival ∧ (capY p).cut ≡ -S.outsideStart [ZMOD (M : ℤ)] := by
    have hCut : (capY p).cut = (cap.parked p).cut := by simp only [StraightMovieBridge.cut, hCapOut]
    have hAt := cap.parked_arrival p
    rw [hCut]
    refine ⟨?_, (cap.parked p).ordered.trans (le_of_eq hAt), hCapArrive p, hAt ▸ (cap.parked p).phase⟩
    rw [hCapOut p]
    exact cap.parked_start p
  have hTerminal (p : α ⊕ Key D) : minimum ≤ (YR p).outgoing.width ∧ (YR p).outgoing.width ≤ rawBound := by
    rw [← hAt p]
    change minimum ≤ (Y p).arrivalWidth ∧ (Y p).arrivalWidth ≤ rawBound
    rw [(hY p).2.1]
    exact ⟨(hOldWidth p).1, (hOldWidth p).2.le.trans hRaw⟩
  have hCapWorldInside : reflectRegion movie 0 (Finset.univ.biUnion fun p => (cap.original p).cells ∪ (capY p).cells) ⊆ A.finsetCells := by
    have hX (p : α) : ((cap.original p).reflect 0).cells ⊆ A.finsetCells := by
      apply StraightMovieBridge.cells_subset_ambientBox
      · have h := (cap.original_time p).2.trans hFinish
        change A.lower movie ≤ 0 - ((cap.original p).arrival + ((cap.original p).arrivalWidth : ℤ))
        have hLow := S.time.within.1
        have hOut : S.outsideStart = S.time.lo + (length : ℤ) := rfl
        omega
      · change 0 - (cap.original p).cut + ((cap.original p).outgoing.width : ℤ) ≤ A.upper movie
        have h := (cap.original_time p).1
        unfold StraightMovieBridge.cut
        omega
      · exact cap.inside p
    have hY' (p : α) : ((capY p).reflect 0).cells ⊆ A.finsetCells := by
      apply StraightMovieBridge.cells_subset_ambientBox
      · exact hCenterStart.trans (hCenter' (Sum.inl p)).2.2
      · change 0 - (capY p).cut + ((capY p).outgoing.width : ℤ) ≤ A.upper movie
        have h := (hCapBounds p).1
        unfold StraightMovieBridge.cut
        omega
      · exact (hCapNest p).finsetCells_subset.trans (bank.nested _ (cap.key_mem p)).finsetCells_subset
    intro u hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ((mem_reflectRegion _ _ _ _).mp hu)
    rcases Finset.mem_union.mp hp with hx | hy
    · exact hX p ((StraightMovieBridge.reflect_cells _ _).symm ▸ (mem_reflectRegion _ _ _ _).mpr hx)
    · exact hY' p ((StraightMovieBridge.reflect_cells _ _).symm ▸ (mem_reflectRegion _ _ _ _).mpr hy)
  have hCapOwner : (Finset.univ.biUnion fun p => ((cap.original p).reflect 0).cells ∪ ((capY p).reflect 0).cells)
      ∩ W.wrappedPhysical = capRuns := by
    have hDis (p : α) : Disjoint ((capY p).reflect 0).cells W.wrappedPhysical :=
      W.bankBridge_avoids_actualPhysical bank (cap.key_mem p) ((capY p).reflect 0) (hCapNest p) false
    refine Eq.trans ?_ cap.ownership
    ext u
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨p, hx | hy⟩, hW⟩
      · exact ⟨⟨p, hx⟩, hW⟩
      · exact (Finset.disjoint_left.mp (hDis p) hy hW).elim
    · rintro ⟨⟨p, hp⟩, hu⟩
      exact ⟨⟨p, Or.inl hp⟩, hu⟩
  have hOwned := W.wholeRetimedRight_ownership bank T D cert cap.original capY tailY hTailOut capRuns tailOwner hCapOwner hTailOwner
  rw [hOwners] at hOwned
  exact W.exists_actualRightOutsideData_from_upper_and_tail bank C room hP hM T D cert cap.key cap.original
    capY cap.source cap.key_mem hSeparateKey hCapNest cap.away cap.pair
    (fun p => by rw [hCapOut p]; exact cap.charge p) cap.original_time hCapBounds cap.inside hCapPositive
    tailY hTailOut hTailArrive (fun p => (hY (Sum.inr p)).2.2.2.1) hStart hFinish rightRuns final placement
    hArrayCount hSourceCount hMargin stock
    (fun p => by
      change OutsidePortGeometry base ((capY p).outgoing.atFace _ _) _ _ _ _ _ _ _ _
      rw [hCapOut p]
      exact (cap.geometry p).atFace ..)
    (fun p => ⟨(hCenter' p).1, (hCenter' p).2.1⟩) hTerminal
    (fun p => hCenterStart.trans (hCenter' p).2.2) hOwned
    (stage capY tailY hCapOut hCapArrive (fun p => (hY (Sum.inl p)).2.2.2.2) hTailOut hTailArrive hCapWorldInside)

end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualRightOutsideData_from_stable_upper_and_tail_p2mProof_1bea7e1f6ff2 := @ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualRightOutsideData_from_stable_upper_and_tail_p2mProof_1bea7e1f6ff2
