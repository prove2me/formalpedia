-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledDirectionalMovie.actualRightSourceLedger
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:17:18.380621+00:00
-- url     : https://prove2.me/submissions/2a869bc2-4c8b-42e1-a8c7-8ec3eb43458c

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_21.hex_c8.Def_RectangleTilingsExactGuardedArrayMachine
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_8d.hex_39.Def_RectangleTilingsCollectorMachineSourceInterleave
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_94.hex_ad.Def_RectangleTilingsUnaryPhaseForeignRegistry
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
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
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_a9.hex_7d.Def_RectangleTilingsCausalOutsideBank
import Definitions.hex_4b.hex_d6.Def_RectangleTilingsReflectedRegionCharge
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness

/-! The exact two outside stages determine the central array charge
comparison even while the complete run reserves are still omitted. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)









theorem rightHeight_end : S.outsideStart + (S.rightHeight : ℤ) = A.upper movie := by
  have h := S.time.within.2
  unfold outsideStart rightHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega







end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! Periodic stationary waits add no true charge to the real outside
reserve. The only retained charge is the original birth-output charge. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.OnlineParkedLedger

open scoped BigOperators Classical

theorem bridge_outside_readback {M : ℕ+} {movie : Fin 4} (X : StraightMovieBridge M movie)
    (start finish : ℤ) (hStart : start ≤ X.outgoing.start) (hEnd : X.cut ≤ finish)
    (hArrival : finish ≤ X.arrival) :
    X.cells.filter (fun u => start ≤ u movie ∧ u movie < finish) =
      X.outgoing.movieCells ∪ extrudedRegion movie X.cut (finish - X.cut).toNat X.outgoing.footprint.finsetCells := by
  have hWidth : ((finish - X.cut).toNat : ℤ) = finish - X.cut := Int.toNat_of_nonneg (sub_nonneg.mpr hEnd)
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, Finset.mem_union,
    PeriodicMovieClip.movieCells, mem_extrudedRegion, hWidth]
  constructor
  · rintro ⟨⟨hl, hu, hs⟩, hwl, hwu⟩
    by_cases h : u movie < X.cut
    · exact Or.inl ⟨hl, h, hs⟩
    · exact Or.inr ⟨by omega, by omega, hs⟩
  · rintro (⟨hl, hu, hs⟩ | ⟨hl, hu, hs⟩)
    · change u movie < X.cut at hu
      exact ⟨⟨hl, by omega, hs⟩, hStart.trans hl, by omega⟩
    · have hCut : X.outgoing.start + (X.outgoing.width : ℤ) = X.cut := rfl
      exact ⟨⟨by omega, by omega, hs⟩, by omega, by omega⟩

theorem bridge_outside_trueCharge {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (X : StraightMovieBridge M movie) (start finish : ℤ)
    (hStart : start ≤ X.outgoing.start) (hEnd : X.cut ≤ finish) (hArrival : finish ≤ X.arrival)
    (hPhase : X.cut ≡ finish [ZMOD (M : ℤ)]) :
    finiteRegionCharge P (X.cells.filter (fun u => start ≤ u movie ∧ u movie < finish)) =
      finiteRegionCharge P X.outgoing.movieCells := by
  rw [bridge_outside_readback X start finish hStart hEnd hArrival]
  have hPeriod : (M : ℕ) ∣ (finish - X.cut).toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hEnd)]
    exact Int.modEq_iff_dvd.mp hPhase
  have hd : Disjoint X.outgoing.movieCells
      (extrudedRegion movie X.cut (finish - X.cut).toNat X.outgoing.footprint.finsetCells) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hu := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hv := (mem_extrudedRegion _ _ _ _ _).mp hv
    have ht : u movie < X.cut := hu.2.1
    omega
  rw [finiteRegionCharge_union _ _ _ hd,
    X.outgoing.periodic_extrusion_charge_zero hP hM X.cut _ hPeriod, add_zero]

variable {ι : Type} [Fintype ι] {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    (C : LiteralMovieChronology start finish M) (birth : ι → Fin C.count)
    (X : ι → StraightMovieBridge M movie)



end ContinuousRectangleTilings.OnlineParkedLedger

end

/-! Original source connectors occupy their event and parking window.
Parked connectors continue until their own collector slot. Window
order and the actual old-lane protection give disjoint positive
restoration of all the connectors on one side of the collector. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

variable {ι β : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem disjoint_of_ordered_times (X Y : StraightMovieBridge M movie)
    (hTime : X.arrival + (X.arrivalWidth : ℤ) ≤ Y.outgoing.start) :
    Disjoint X.cells Y.cells := by
  apply Finset.disjoint_left.mpr
  intro u hX hY
  have hx := (X.movieCells_mem u).mp hX
  have hy := (Y.movieCells_mem u).mp hY
  exact (not_lt_of_ge (hTime.trans hy.1)) hx.2.1



end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Reflection acts on the genuine rectangle charge quotient. The
linear part preserves the tile ideal because every reflected tile is
again an actual tile of the same palette. The affine part is its
literal translation monomial, rather than an identification of the
two unreflected charges. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical













theorem axisNegationChargeMap_monomial {d : ℕ} (axis : Fin d) (P : Finset (Box d))
    (u : Site d) :
    axisNegationChargeMap axis P (Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial u)) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (axisNegation axis u)) := by
  unfold axisNegationChargeMap
  rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, axisNegationLaurent_monomial]



theorem reflectedChargeMap_finiteRegion {d : ℕ} (P : Finset (Box d)) (axis : Fin d)
    (center : ℤ) (U : Finset (Site d)) :
    reflectedChargeMap P axis center (finiteRegionCharge P U) =
      finiteRegionCharge P (reflectRegion axis center U) := by
  change _ * axisNegationChargeMap axis P (∑ u ∈ U, _) = _
  rw [map_sum, Finset.mul_sum]
  unfold finiteRegionCharge reflectRegion
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro u hu
  rw [axisNegationChargeMap_monomial, ← map_mul, ← latticeMonomial_add]
  congr 2
  funext j
  by_cases h : j = axis
  · subst j; simp [axisNegation, reflectSiteEquiv, reflectSite, sub_eq_add_neg]
  · simp [axisNegation, reflectSiteEquiv, reflectSite, h]

theorem finiteRegionCharge_reflect_sum_zero {d : ℕ} (P : Finset (Box d))
    (axis : Fin d) (center : ℤ) (U V : Finset (Site d))
    (h : finiteRegionCharge P U + finiteRegionCharge P V = 0) :
    finiteRegionCharge P (reflectRegion axis center U) +
      finiteRegionCharge P (reflectRegion axis center V) = 0 := by
  have hh := congrArg (reflectedChargeMap P axis center) h
  simpa only [map_add, map_zero, reflectedChargeMap_finiteRegion] using hh



end ContinuousRectangleTilings

end

/-! Backward arrivals retain their reflected original source charges,
their fixed actual widths, and the entire already constructed parking
reserve on the upper side of the collector. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace StraightMovieBridge

theorem reflect_outgoing_movieCells {M : ℕ+} {movie : Fin 4}
    (X : StraightMovieBridge M movie) (center : ℤ) :
    (X.reflect center).outgoing.movieCells = reflectRegion movie center X.incoming.movieCells := by
  simp only [PeriodicMovieClip.movieCells]
  rw [reflectRegion_movie_extruded]
  rfl

end StraightMovieBridge



namespace FixedRunParking.UnaryParkingConnectors

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}



variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)




end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings

end

/-! The full set of original and parked connectors is disjoint. A
source stays clear of every preselected envelope, including future ones. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)

theorem original_disjoint
    (hSame : ∀ p q : Key D, p ≠ q → p.1 = q.1 →
      Disjoint (originalAt D p).outgoing.footprint.finsetCells (originalAt D q).outgoing.footprint.finsetCells) :
    Pairwise fun p q : Key D => Disjoint (originalAt D p).cells (originalAt D q).cells := by
  intro p q hne
  by_cases hCell : p.1 = q.1
  · exact (originalAt D p).disjoint_of_lane_disjoint (originalAt D q) (hSame p q hne hCell)
  have hRead {p q : Key D} (h : p.1.val < q.1.val) :
      (C.cell p.1.val).upper ≤ (C.cell q.1.val).lower := by
    rw [C.cell_upper p.1.isLt, C.cell_lower q.1.isLt]
    exact C.cut_mono h q.1.isLt.le
  rcases lt_or_gt_of_ne (fun h : p.1.val = q.1.val => hCell (Fin.ext h)) with h | h
  · exact (originalAt D p).disjoint_of_ordered_times (originalAt D q)
      (((D p.1).original_end p.2).trans ((hRead h).trans ((D q.1).original_start q.2)))
  · exact ((originalAt D q).disjoint_of_ordered_times (originalAt D p)
      (((D q.1).original_end q.2).trans ((hRead h).trans ((D p.1).original_start p.2)))).symm



end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! Read the true charge of a full outside clip from its finite original
source catalogue, including batches selected during earlier cells. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical BigOperators

variable {ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem family_outside_clip_charge
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (X Y : ι → StraightMovieBridge M movie) (source : ι → Finset (Site 4))
    (base : Finset (Site 3)) (lo : ℤ) (height : ℕ) (hi : ℤ) (hClock : lo + (height : ℤ) = hi)
    (hX : ∀ p ∈ I, lo ≤ (X p).outgoing.start ∧ (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ hi)
    (hY : ∀ p ∈ I, lo ≤ (Y p).outgoing.start ∧ (Y p).cut ≤ hi ∧ hi ≤ (Y p).arrival ∧
      (Y p).cut ≡ hi [ZMOD (M : ℤ)])
    (hInside : ∀ p ∈ I, (X p).outgoing.footprint.finsetCells ⊆ base ∧
      (Y p).outgoing.footprint.finsetCells ⊆ base)
    (hPair : (I : Set ι).PairwiseDisjoint (fun p => (X p).cells ∪ (Y p).cells))
    (hDis : ∀ p ∈ I, Disjoint (X p).cells (Y p).cells)
    (hPositive : ∀ p ∈ I, FiniteRegionTiling P (X p).cells)
    (hOriginal : ∀ p ∈ I, finiteRegionCharge P (Y p).outgoing.movieCells = finiteRegionCharge P (source p)) :
    finiteRegionCharge P ((I.biUnion fun p => (X p).cells ∪ (Y p).cells) ∩
      extrudedRegion movie lo height base) = ∑ p ∈ I, finiteRegionCharge P (source p) := by
  classical
  let W := extrudedRegion movie lo height base
  let Yclip (p : ι) := (Y p).cells.filter (fun u => lo ≤ u movie ∧ u movie < hi)
  let clip (p : ι) := (X p).cells ∪ Yclip p
  have hRead (p : ι) (hp : p ∈ I) : ((X p).cells ∪ (Y p).cells) ∩ W = clip p := by
    ext u
    simp only [W, clip, Yclip, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      mem_extrudedRegion, hClock]
    constructor
    · rintro ⟨hx | hy, hl, hu, _⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hy, hl, hu⟩
    · rintro (hx | ⟨hy, hl, hu⟩)
      · obtain ⟨hlo, hhi, hb⟩ := ((X p).movieCells_mem u).mp hx
        exact ⟨Or.inl hx, (hX p hp).1.trans hlo, hhi.trans_le (hX p hp).2, (hInside p hp).1 hb⟩
      · exact ⟨Or.inr hy, hl, hu, (hInside p hp).2 (((Y p).movieCells_mem u).mp hy).2.2⟩
  have hAll : (I.biUnion fun p => (X p).cells ∪ (Y p).cells) ∩ W = I.biUnion clip := by
    ext u
    constructor
    · intro hu
      obtain ⟨hUnion, hSlab⟩ := Finset.mem_inter.mp hu
      obtain ⟨p, hp, hPort⟩ := Finset.mem_biUnion.mp hUnion
      exact Finset.mem_biUnion.mpr ⟨p, hp, hRead p hp ▸ Finset.mem_inter.mpr ⟨hPort, hSlab⟩⟩
    · intro hu
      obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp hu
      rw [← hRead p hp] at hc
      obtain ⟨hPort, hSlab⟩ := Finset.mem_inter.mp hc
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, hPort⟩, hSlab⟩
  have hClips : (I : Set ι).PairwiseDisjoint clip := by
    intro p hp q hq hne
    change Disjoint (clip p) (clip q)
    rw [← hRead p hp, ← hRead q hq]
    exact (hPair hp hq hne).mono Finset.inter_subset_left Finset.inter_subset_left
  change finiteRegionCharge P ((I.biUnion fun p => (X p).cells ∪ (Y p).cells) ∩ W) = _
  rw [hAll, finiteRegionCharge_biUnion_disjoint _ _ _ hClips]
  apply Finset.sum_congr rfl
  intro p hp
  have hPY := hY p hp
  change finiteRegionCharge P ((X p).cells ∪ Yclip p) = _
  rw [finiteRegionCharge_union _ _ _ ((hDis p hp).mono_right (Finset.filter_subset _ _)),
    (hPositive p hp).charge_eq_zero, zero_add]
  exact (OnlineParkedLedger.bridge_outside_trueCharge hP hM (Y p) lo hi
    hPY.1 hPY.2.1 hPY.2.2.1 hPY.2.2.2).trans (hOriginal p hp)

theorem reflected_family_clip_charge
    (I : Finset ι) (source : ι → Finset (Site 4)) (W : Finset (Site 4))
    (h : finiteRegionCharge P W = ∑ p ∈ I, finiteRegionCharge P (source p)) :
    finiteRegionCharge P (reflectRegion movie 0 W) =
      ∑ p ∈ I, finiteRegionCharge P (reflectRegion movie 0 (source p)) := by
  have hr := congrArg (reflectedChargeMap P movie 0) h
  simpa only [map_sum, reflectedChargeMap_finiteRegion] using hr

end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Read the collector's true geometry from the fixed lane envelopes and
the original normal intervals of the completed outside batches. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







namespace PreselectedTransverseLanes

variable {ι κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)

theorem source_boxes_separated {x y : ι × Fin 3} (hx : x.1 ∈ I) (hy : y.1 ∈ I)
    (hxy : x ≠ y) {B C : HalfOpenLatticeBox 3}
    (hB : B.IsNestedIn (L.box x)) (hC : C.IsNestedIn (L.box y)) :
    B.SeparatedBy C (gap : ℤ) := by
  apply (((L.separated (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)
    (Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩) hxy).mono_endpoints
      (fun j => ⟨(hB j).1, (hB j).2.2⟩)).symm.mono_endpoints
      (fun j => ⟨(hC j).1, (hC j).2.2⟩)).symm



end PreselectedTransverseLanes

namespace ProjectedArray.OutsideCellBatch

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
    {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
    {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
    {side gap margin ports : ℕ} {P : Finset (Box 4)}
    {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
    {address : Fin C.count × Fin ports ↪ τ}
    {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
    (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))





end ProjectedArray.OutsideCellBatch

end ContinuousRectangleTilings

end

/-! The complete forward and backward worlds have the same outside
reserves when their opposite-side channel family is added. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge





end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical





theorem reflect_channels
    {α : Type} {M : ℕ+} {movie : Fin 4} {P : Finset (Box 4)}
    (J : Finset α) (X Y : α → StraightMovieBridge M movie)
    (hPositive : ∀ p ∈ J, FiniteRegionTiling P ((X p).cells ∪ (Y p).cells))
    (hPair : (J : Set α).PairwiseDisjoint fun p => (X p).cells ∪ (Y p).cells) :
    (∀ p ∈ J, FiniteRegionTiling P (((X p).reflect 0).cells ∪ ((Y p).reflect 0).cells)) ∧
    (J : Set α).PairwiseDisjoint fun p => ((X p).reflect 0).cells ∪ ((Y p).reflect 0).cells := by
  have hReflect (p : α) : ((X p).reflect 0).cells ∪ ((Y p).reflect 0).cells =
    reflectRegion movie 0 ((X p).cells ∪ (Y p).cells) := by
    rw [(X p).reflect_cells, (Y p).reflect_cells]
    ext u
    simp only [mem_reflectRegion, Finset.mem_union]
  refine ⟨fun p hp => (hReflect p).symm ▸ (hPositive p hp).reflect movie 0, ?_⟩
  intro p hp q hq hpq
  change Disjoint (((X p).reflect 0).cells ∪ ((Y p).reflect 0).cells)
    (((X q).reflect 0).cells ∪ ((Y q).reflect 0).cells)
  rw [hReflect p, hReflect q]
  exact reflectRegion_disjoint movie 0 (hPair hp hq hpq)

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical







end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Read the original outside source sum on the same external records
retimed to the collector, including the physical reflection on the right. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped BigOperators Classical

theorem reflected_outside_source_charge
    {α : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (J : Finset α) (X Y : α → StraightMovieBridge M movie) (source : α → Finset (Site 4))
    (base : Finset (Site 3)) (lo : ℤ) (height : ℕ)
    (hSource : finiteRegionCharge P ((J.biUnion fun p => (X p).cells ∪ (Y p).cells) ∩
      extrudedRegion movie (-(lo + (height : ℤ))) height base) =
      ∑ p ∈ J, finiteRegionCharge P (source p)) :
    finiteRegionCharge P ((J.biUnion fun p => ((X p).reflect 0).cells ∪ ((Y p).reflect 0).cells) ∩
      extrudedRegion movie lo height base) =
      ∑ p ∈ J, finiteRegionCharge P (reflectRegion movie 0 (source p)) := by
  let channels := J.biUnion fun p => (X p).cells ∪ (Y p).cells
  let slab := extrudedRegion movie (-(lo + (height : ℤ))) height base
  have hInter : reflectRegion movie 0 (channels ∩ slab) =
      reflectRegion movie 0 channels ∩ reflectRegion movie 0 slab := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  have hClock : 0 - (-(lo + (height : ℤ)) + (height : ℤ)) = lo := by omega
  have h := reflected_family_clip_charge (movie := movie) J source (channels ∩ slab) hSource
  rw [hInter] at h
  dsimp only [channels, slab] at h
  rw [reflectRegion_movie_extruded, hClock, reflectRegion_biUnion] at h
  simpa only [reflectRegion_union, reflect_cells] using h

end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped BigOperators Classical





end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The real upper prefix and ordinary inward suffix use disjoint
original times and the same injectively addressed parking catalogue.
Reflection carries their exact original charge to the physical right. -/

set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray OutsideCellBatch
open scoped Classical BigOperators

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem actualRightSourceLedger_p2mProof_91bc5cfb2beb {α τ κ : Type} {mesh : ℕ+} {phase : Site 3}
    {keys : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side bankGap margin ports : ℕ}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys J O side bankGap margin)
    {start : ℤ} (C : LiteralMovieChronology start (-S.outsideStart) M)
    (D : ∀ k : Fin C.count, OutsideCellBatch C movie (projectedLatticeBox A movie).finsetCells k)
    {address : Fin C.count × Fin ports ↪ τ}
    (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))
    (E : Finset α) (capKey : α ↪ τ)
    (capX capY : α → StraightMovieBridge M movie) (capSource : α → Finset (Site 4))
    (hCapKey : ∀ p ∈ E, capKey p ∈ keys)
    (hSeparateKey : ∀ p ∈ E, ∀ q : Key D, capKey p ≠ FixedBankCertificate.familyKey F q)
    (hCapNest : ∀ p ∈ E, (capY p).outgoing.footprint.IsNestedIn (L.box (capKey p, (capY p).outgoing.normal)))
    (hCapAway : ∀ p ∈ E, ∀ q ∈ keys, ∀ j,
      Disjoint (L.box (q, j)).finsetCells (capX p).outgoing.footprint.finsetCells)
    (hCapPair : (E : Set α).PairwiseDisjoint fun p => (capX p).cells)
    (hCapOriginal : ∀ p ∈ E, finiteRegionCharge P (capY p).outgoing.movieCells = finiteRegionCharge P (capSource p))
    (hCapX : ∀ p ∈ E, -A.upper movie ≤ (capX p).outgoing.start ∧
      (capX p).arrival + ((capX p).arrivalWidth : ℤ) ≤ start)
    (hCapY : ∀ p ∈ E, -A.upper movie ≤ (capY p).outgoing.start ∧ (capY p).cut ≤ -S.outsideStart ∧
      -S.outsideStart ≤ (capY p).arrival ∧ (capY p).cut ≡ -S.outsideStart [ZMOD (M : ℤ)])
    (hCapInside : ∀ p ∈ E, (capX p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hCapPositive : ∀ p ∈ E, FiniteRegionTiling P (capX p).cells ∧ FiniteRegionTiling P (capY p).cells)
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hArrive : ∀ p, -S.outsideStart ≤ (Y p).arrival)
    (hTailPositive : ∀ p, FiniteRegionTiling P (Y p).cells)
    (hStart : -A.upper movie ≤ start) (hFinish : start ≤ -S.outsideStart)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let family := E.disjSum (Finset.univ : Finset (Key D))
    let Xr := Sum.elim (fun p => (capX p).reflect 0) (fun p => (originalAt D p).reflect 0)
    let Yr := Sum.elim (fun p => (capY p).reflect 0) (fun p => (Y p).reflect 0)
    let source := Sum.elim (fun p => reflectRegion movie 0 (capSource p))
      (fun p => reflectRegion movie 0 (originalAt D p).outgoing.movieCells)
    let streams := family.biUnion fun p => (Xr p).cells ∪ (Yr p).cells
    (∀ p ∈ family, S.outsideStart ≤ (Xr p).outgoing.start ∧ S.outsideStart ≤ (Yr p).arrival ∧
      FiniteRegionTiling P ((Xr p).cells ∪ (Yr p).cells) ∧
      finiteRegionCharge P (source p) + finiteRegionCharge P (Yr p).outgoing.movieCells = 0) ∧
    (family : Set (α ⊕ Key D)).PairwiseDisjoint (fun p => (Xr p).cells ∪ (Yr p).cells) ∧
    finiteRegionCharge P (streams ∩ extrudedRegion movie S.outsideStart S.rightHeight base) =
      ∑ p ∈ family, finiteRegionCharge P (source p) := by
  intro base family Xr Yr source streams
  let X := Sum.elim capX (originalAt D)
  let Q := Sum.elim capY Y
  let src := Sum.elim capSource (fun p => (originalAt D p).outgoing.movieCells)
  let key := Sum.elim capKey (FixedBankCertificate.familyKey F)
  have hKey (p : α ⊕ Key D) (hp : p ∈ family) : key p ∈ keys := by
    rcases p with p | p
    · exact hCapKey p (Finset.inl_mem_disjSum.mp hp)
    · exact (F p.1).key_mem p.2
  have hInject (p q : α ⊕ Key D) (hp : p ∈ family) (hq : q ∈ family) (h : key p = key q) : p = q := by
    rcases p with p | p <;> rcases q with q | q
    · exact congrArg Sum.inl (capKey.injective h)
    · exact (hSeparateKey p (Finset.inl_mem_disjSum.mp hp) q h).elim
    · exact (hSeparateKey q (Finset.inl_mem_disjSum.mp hq) p h.symm).elim
    · exact congrArg Sum.inr ((FixedBankCertificate.familyKey F).injective h)
  have hBank (p : α ⊕ Key D) (hp : p ∈ family) :
      (Q p).outgoing.footprint.IsNestedIn (L.box (key p, (Q p).outgoing.normal)) := by
    rcases p with p | p
    · exact hCapNest p (Finset.inl_mem_disjSum.mp hp)
    · change (Y p).outgoing.footprint.IsNestedIn
        (L.box (FixedBankCertificate.familyKey F p, (Y p).outgoing.normal))
      rw [hOut p]
      exact (F p.1).parked_in_bank p.2
  have hSep (p : α ⊕ Key D) (hp : p ∈ family) (q : τ) (hq : q ∈ keys) (j : Fin 3) :
      Disjoint (L.box (q, j)).finsetCells (X p).outgoing.footprint.finsetCells := by
    rcases p with p | p
    · exact hCapAway p (Finset.inl_mem_disjSum.mp hp) q hq j
    · exact (F p.1).original_avoids_bank p.2 q hq j
  have hBetween (p q : α ⊕ Key D) (hp : p ∈ family) (hq : q ∈ family) : Disjoint (X p).cells (Q q).cells :=
    (X p).disjoint_of_lane_disjoint (Q q)
      ((hSep p hp (key q) (hKey q hq) (Q q).outgoing.normal).symm.mono_right (hBank q hq).finsetCells_subset)
  have hXPair : (family : Set (α ⊕ Key D)).PairwiseDisjoint fun p => (X p).cells := by
    intro p hp q hq hn
    rcases p with p | p <;> rcases q with q | q
    · exact hCapPair (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq) (fun h => hn (congrArg Sum.inl h))
    · exact (capX p).disjoint_of_ordered_times (originalAt D q)
        ((hCapX p (Finset.inl_mem_disjSum.mp hp)).2.trans
          (((C.cell_bounds q.1.isLt).1).trans ((D q.1).original_start q.2)))
    · exact ((capX q).disjoint_of_ordered_times (originalAt D p)
        ((hCapX q (Finset.inl_mem_disjSum.mp hq)).2.trans
          (((C.cell_bounds p.1.isLt).1).trans ((D p.1).original_start p.2)))).symm
    · apply original_disjoint D _ (fun h => hn (congrArg Sum.inr h))
      intro a b hab he
      rcases a with ⟨i, a⟩
      rcases b with ⟨j, b⟩
      change i = j at he
      subst j
      exact (F i).original_pairwise (fun h => hab (by cases h; rfl))
  have hPair : (family : Set (α ⊕ Key D)).PairwiseDisjoint fun p => (X p).cells ∪ (Q p).cells := by
    intro p hp q hq hn
    change Disjoint ((X p).cells ∪ (Q p).cells) ((X q).cells ∪ (Q q).cells)
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨hXPair hp hq hn, hBetween p q hp hq⟩, (hBetween q p hq hp).symm, ?_⟩
    apply (Q p).disjoint_of_lane_disjoint (Q q)
    exact (L.source_boxes_separated (hKey p hp) (hKey q hq)
      (fun h => hn (hInject p q hp hq (congrArg Prod.fst h))) (hBank p hp) (hBank q hq)).disjoint_finsetCells
      (Int.natCast_nonneg _)
  have hXTime (p : α ⊕ Key D) (hp : p ∈ family) : -A.upper movie ≤ (X p).outgoing.start ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ -S.outsideStart := by
    rcases p with p | p
    · obtain ⟨hl, hh⟩ := hCapX p (Finset.inl_mem_disjSum.mp hp)
      exact ⟨hl, hh.trans hFinish⟩
    · exact ⟨(hStart.trans (C.cell_bounds p.1.isLt).1).trans ((D p.1).original_start p.2),
        ((D p.1).original_end p.2).trans (C.cell_bounds p.1.isLt).2⟩
  have hYTime (p : α ⊕ Key D) (hp : p ∈ family) : -A.upper movie ≤ (Q p).outgoing.start ∧
      (Q p).cut ≤ -S.outsideStart ∧ -S.outsideStart ≤ (Q p).arrival ∧ (Q p).cut ≡ -S.outsideStart [ZMOD (M : ℤ)] := by
    rcases p with p | p
    · exact hCapY p (Finset.inl_mem_disjSum.mp hp)
    · change -A.upper movie ≤ (Y p).outgoing.start ∧ (Y p).cut ≤ -S.outsideStart ∧
        -S.outsideStart ≤ (Y p).arrival ∧ (Y p).cut ≡ -S.outsideStart [ZMOD (M : ℤ)]
      have hCut : (Y p).cut = (parkedAt D p).cut := by simp only [StraightMovieBridge.cut, hOut p]
      refine ⟨?_, hCut.trans_le (((D p.1).parked_cut p.2).trans (C.cell_bounds p.1.isLt).2),
        hArrive p, hCut.symm ▸ (F p.1).parked_phase p.2⟩
      rw [hOut p]
      exact (hStart.trans (C.cell_bounds p.1.isLt).1).trans ((D p.1).parked_start p.2)
  have hInside (p : α ⊕ Key D) (hp : p ∈ family) :
      (X p).outgoing.footprint.finsetCells ⊆ base ∧ (Q p).outgoing.footprint.finsetCells ⊆ base := by
    refine ⟨?_, (hBank p hp).finsetCells_subset.trans
      (L.nested (key p, (Q p).outgoing.normal) (hKey p hp)).finsetCells_subset⟩
    rcases p with p | p
    · exact hCapInside p (Finset.inl_mem_disjSum.mp hp)
    · exact (F p.1).original_inside p.2
  have hPositive (p : α ⊕ Key D) (hp : p ∈ family) :
      FiniteRegionTiling P (X p).cells ∧ FiniteRegionTiling P (Q p).cells := by
    rcases p with p | p
    · exact hCapPositive p (Finset.inl_mem_disjSum.mp hp)
    · exact ⟨(F p.1).original_positive p.2, hTailPositive p⟩
  have hOriginal (p : α ⊕ Key D) (hp : p ∈ family) :
      finiteRegionCharge P (Q p).outgoing.movieCells = finiteRegionCharge P (src p) := by
    rcases p with p | p
    · exact hCapOriginal p (Finset.inl_mem_disjSum.mp hp)
    · change finiteRegionCharge P (Y p).outgoing.movieCells = _
      rw [hOut p]
      exact (F p.1).true_charge p.2
  have hXr (p : α ⊕ Key D) : Xr p = (X p).reflect 0 := by cases p <;> rfl
  have hYr (p : α ⊕ Key D) : Yr p = (Q p).reflect 0 := by cases p <;> rfl
  have hSource (p : α ⊕ Key D) : source p = reflectRegion movie 0 (src p) := by cases p <;> rfl
  obtain ⟨hTiles, hRightPair⟩ := OutsideCellBatch.reflect_channels family X Q
    (fun p hp => (hPositive p hp).1.union (hPositive p hp).2 (hBetween p p hp hp)) hPair
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [hXr, hYr, hSource]
    refine ⟨?_, ?_, hTiles p hp, ?_⟩
    · change S.outsideStart ≤ 0 - ((X p).arrival + ((X p).arrivalWidth : ℤ))
      have h := (hXTime p hp).2
      omega
    · change S.outsideStart ≤ 0 - (Q p).cut
      have h := (hYTime p hp).2.1
      omega
    · have h := (Q p).endpoint_charges_zero hP hM
      rw [hOriginal p hp] at h
      rw [(Q p).reflect_outgoing_movieCells 0]
      exact finiteRegionCharge_reflect_sum_zero P movie 0 _ _ h
  · simpa only [hXr, hYr] using hRightPair
  · have hClock : -A.upper movie + (S.rightHeight : ℤ) = -S.outsideStart := by
      have h := S.rightHeight_end
      omega
    have h := StraightMovieBridge.family_outside_clip_charge hP hM family X Q src base (-A.upper movie)
      S.rightHeight (-S.outsideStart) hClock hXTime hYTime hInside hPair (fun p hp => hBetween p p hp hp)
      (fun p hp => (hPositive p hp).1) hOriginal
    have hBounds : -(S.outsideStart + (S.rightHeight : ℤ)) = -A.upper movie := congrArg Neg.neg S.rightHeight_end
    have h' := StraightMovieBridge.reflected_outside_source_charge family X Q src base S.outsideStart S.rightHeight
      (by simpa only [hBounds] using h)
    simpa only [streams, hXr, hYr, hSource] using h'

end ContinuousRectangleTilings.ScheduledDirectionalMovie

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledDirectionalMovie.actualRightSourceLedger_p2mProof_91bc5cfb2beb := @ContinuousRectangleTilings.ScheduledDirectionalMovie.actualRightSourceLedger_p2mProof_91bc5cfb2beb
