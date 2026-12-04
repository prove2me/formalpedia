-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.tile_registered_literal_machine_center
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:17:44.806669+00:00
-- url     : https://prove2.me/submissions/443805b8-0c56-4c91-9902-e58ccaa6fac6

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
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_8d.hex_39.Def_RectangleTilingsCollectorMachineSourceInterleave
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_1e.hex_c4.Def_RectangleTilingsStationaryMovieInterval
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_62.hex_e0.Def_RectangleTilingsTwoEndedSingletonParkedCollector
import Definitions.hex_02.hex_d6.Def_RectangleTilingsParkedCollectorCenterFromPositions
import Definitions.hex_21.hex_c8.Def_RectangleTilingsExactGuardedArrayMachine
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
import Definitions.hex_f3.hex_5d.Def_RectangleTilingsOrientedParkedArrivals
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_a2.hex_ee.Def_RectangleTilingsGeometricFactors
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_90.hex_5e.Def_RectangleTilingsActiveConstructedTwoEndedCollector
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Theorems.hex_a0.hex_74.Thm_ContinuousRectangleTilings_MiddleCollectorNumerics_exists_seed_of_positions
import Theorems.hex_5d.hex_62.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_nativeColumns_with_unchangedPhysical

/-!
# Literal slice balance of distinct orientation streams

The transverse coefficients of each literal slice detect only the streams
normal to that slice. Other orientations vanish by the three-dimensional
single-axis annihilator. Arbitrary finite footprints and signed multiplicities
are permitted; no placement or disjointness assumption is needed for this
algebraic separation.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem projectedSliceChargeHom_transverse_coordinate (P : Finset (Box 4))
    (j : Fin 4) (k : Fin 3) :
    projectedSliceChargeHom P j (chargeCoordinate P (j.succAbove k) : RectangleChargeRing P) =
      AddMonoidAlgebra.singleZeroRingHom
        (chargeCoordinate (ContinuousRectangleTilings.deleteAxisPalette P j) k : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P j)) := by
  change projectedSliceLaurentHom P j (latticeMonomial (Pi.single (j.succAbove k) 1)) = _
  rw [← insertZeroSite_single, projectedSliceLaurentHom_monomial, insertZeroSite_apply_normal]
  have he : Fin.removeNth j (insertZeroSite j (Pi.single k 1)) = Pi.single k 1 := by
    funext l
    exact insertZeroSite_apply_transverse j (Pi.single k 1) l
  rw [he]
  rfl

theorem finiteRegionCharge_extruded_factor (P : Finset (Box 4)) (i : Fin 4)
    (a : ℤ) (L : ℕ) (hL : ∀ R ∈ P, (R i : ℕ) ∣ L) (F : Finset (Site 3)) :
    finiteRegionCharge P (extrudedRegion i a L F) =
      intervalFactorCharge (chargeCoordinate P i) a L *
        insertedLaurentCharge P i (∑ u ∈ F, latticeMonomial u) := by
  rw [← projectedExtrusionChargeMap_finiteRegion P i a L hL F]
  have hf : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) F =
      Ideal.Quotient.mk (rectangleChargeIdeal (ContinuousRectangleTilings.deleteAxisPalette P i))
        (∑ u ∈ F, latticeMonomial u) := by rw [finiteRegionCharge, map_sum]
  rw [hf, projectedExtrusionChargeMap_mk]

/-- A stream in another normal orientation disappears from the complete
Laurent-valued transverse-slice charge, before any height is selected. -/
theorem TwoAxisCondition.projectedSliceChargeHom_extruded_off_normal
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (i j : Fin 4) (hij : i ≠ j) (a : ℤ) (L : ℕ) (hML : M ∣ L)
    (F : Finset (Site 3)) :
    projectedSliceChargeHom P j (finiteRegionCharge P (extrudedRegion i a L F)) = 0 := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
  have hproj : ∀ R ∈ ContinuousRectangleTilings.deleteAxisPalette P j, ∀ l : Fin 3, (R l : ℕ) ∣ M := by
    intro R hR l
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (j.succAbove l)
  have hMzero := (hP.deleteAxisPalette j).singleAxisCharge_eq_zero k M hproj
  have hLzero : geometricFactor
      (chargeCoordinate (ContinuousRectangleTilings.deleteAxisPalette P j) k : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P j)) L = 0 := by
    obtain ⟨c, hc⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate (ContinuousRectangleTilings.deleteAxisPalette P j) k : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P j)) hML
    rw [hc, hMzero, zero_mul]
  have hfactor : projectedSliceChargeHom P j
      (geometricFactor (chargeCoordinate P i : RectangleChargeRing P) L) = 0 := by
    rw [← hk, map_geometricFactor, projectedSliceChargeHom_transverse_coordinate,
      ← map_geometricFactor, hLzero, map_zero]
  rw [finiteRegionCharge_extruded_factor P i a L
    (fun R hR => (hM R hR i).trans hML), map_mul]
  unfold intervalFactorCharge
  rw [map_mul, hfactor, mul_zero, zero_mul]

/-- Every actual off-normal slice has zero projected charge, even when the
finite transverse footprint is arbitrarily clipped. -/
theorem TwoAxisCondition.projectedSlice_extruded_off_normal
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (i j : Fin 4) (hij : i ≠ j) (a z : ℤ) (L : ℕ) (hML : M ∣ L)
    (F : Finset (Site 3)) :
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j)
      (projectedRegionSlice j z (extrudedRegion i a L F)) = 0 := by
  rw [← projectedSliceChargeMap_finiteRegion]
  change projectedSliceChargeHom P j (finiteRegionCharge P (extrudedRegion i a L F)) z = 0
  rw [hP.projectedSliceChargeHom_extruded_off_normal M hM i j hij a L hML F]
  rfl

theorem projectedSliceChargeMap_extruded_same (P : Finset (Box 4))
    (i : Fin 4) (a z : ℤ) (L : ℕ) (F : Finset (Site 3)) :
    projectedSliceChargeMap P i z (finiteRegionCharge P (extrudedRegion i a L F)) =
      if a ≤ z ∧ z < a + (L : ℤ) then finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) F else 0 := by
  rw [projectedSliceChargeMap_finiteRegion]
  by_cases h : a ≤ z ∧ z < a + (L : ℤ)
  · rw [if_pos h]
    congr 1
    ext v
    exact (mem_projectedRegionSlice_extrudedRegion i a z L F v).trans (and_iff_right h)
  · rw [if_neg h]
    have hempty : projectedRegionSlice i z (extrudedRegion i a L F) = ∅ := by
      ext v
      simp only [mem_projectedRegionSlice_extrudedRegion, Finset.notMem_empty, iff_false,
        not_and]
      exact fun hz => (h hz).elim
    rw [hempty]
    simp [finiteRegionCharge]



/-- Whole-charge neutrality forces literal footprint neutrality separately
for every orientation and every height. Signed copies need not be disjoint. -/
theorem TwoAxisCondition.signed_streams_slice_balance {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (streams : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (coeff : ι → ℤ)
    (hlen : ∀ r ∈ streams, M ∣ len r)
    (hzero : (∑ r ∈ streams, coeff r •
      finiteRegionCharge P (extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (z : ℤ) :
    (∑ r ∈ activeNormalStreams streams normal start len j z,
      coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) = 0 := by
  classical
  have h := congrArg (projectedSliceChargeMap P j z) hzero
  rw [map_sum, map_zero] at h
  rw [activeNormalStreams, Finset.sum_filter]
  calc
    _ = ∑ r ∈ streams, projectedSliceChargeMap P j z
        (coeff r • finiteRegionCharge P
          (extrudedRegion (normal r) (start r) (len r) (base r))) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [map_zsmul]
      by_cases hn : normal r = j
      · rw [hn, projectedSliceChargeMap_extruded_same]
        by_cases hz : start r ≤ z ∧ z < start r + (len r : ℤ)
        · simp [hz]
        · simp [hz]
      · have hz := hP.projectedSlice_extruded_off_normal M hM (normal r) j hn
          (start r) z (len r) (hlen r hr) (base r)
        rw [projectedSliceChargeMap_finiteRegion, hz]
        simp [hn]
    _ = 0 := h



/-- At every literal height the ending charge of one orientation equals
its starting charge. No bounds on a surrounding collector are needed. -/
theorem TwoAxisCondition.signed_streams_event_balance {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (streams : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (coeff : ι → ℤ)
    (hlen : ∀ r ∈ streams, M ∣ len r)
    (hzero : (∑ r ∈ streams, coeff r •
      finiteRegionCharge P (extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (z : ℤ) :
    (∑ r ∈ streams.filter (fun r => normal r = j ∧ start r + (len r : ℤ) = z ∧ 0 < len r),
      coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) =
    (∑ r ∈ streams.filter (fun r => normal r = j ∧ start r = z ∧ 0 < len r),
      coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) := by
  classical
  let before := activeNormalStreams streams normal start len j (z - 1)
  let after := activeNormalStreams streams normal start len j z
  let common := before ∩ after
  let f r := coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)
  have hb : (∑ r ∈ before, f r) = 0 :=
    hP.signed_streams_slice_balance M hM streams normal start len base coeff hlen hzero j (z - 1)
  have ha : (∑ r ∈ after, f r) = 0 :=
    hP.signed_streams_slice_balance M hM streams normal start len base coeff hlen hzero j z
  have hcutB : before \ common = streams.filter
      (fun r => normal r = j ∧ start r + (len r : ℤ) = z ∧ 0 < len r) := by
    ext r
    simp only [before, after, common, activeNormalStreams, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_sdiff]
    by_cases hr : r ∈ streams <;> by_cases hn : normal r = j
    · simp only [hr, hn, true_and]
      omega
    · simp [hn]
    · simp [hr]
    · simp [hr]
  have hcutA : after \ common = streams.filter
      (fun r => normal r = j ∧ start r = z ∧ 0 < len r) := by
    ext r
    simp only [before, after, common, activeNormalStreams, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_sdiff]
    by_cases hr : r ∈ streams <;> by_cases hn : normal r = j
    · simp only [hr, hn, true_and]
      omega
    · simp [hn]
    · simp [hr]
    · simp [hr]
  rw [← hcutB, ← hcutA]
  change (∑ r ∈ before \ common, f r) = ∑ r ∈ after \ common, f r
  apply add_right_cancel (b := ∑ r ∈ common, f r)
  rw [Finset.sum_sdiff Finset.inter_subset_left, Finset.sum_sdiff Finset.inter_subset_right, hb, ha]

end ContinuousRectangleTilings

end

/-! Exact charge balance for each direction and normal start phase. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem intervalWeight_eq_zero_of_balanced_events {ι A : Type*} [AddCommGroup A]
    (I : Finset ι) (lo : ι → ℤ) (len : ι → ℕ) (weight : ι → A)
    (hEvent : ∀ z : ℤ,
      (∑ r ∈ I.filter (fun r => lo r + (len r : ℤ) = z ∧ 0 < len r), weight r) =
      (∑ r ∈ I.filter (fun r => lo r = z ∧ 0 < len r), weight r)) (z : ℤ) :
    (∑ r ∈ I.filter (fun r => lo r ≤ z ∧ z < lo r + (len r : ℤ)), weight r) = 0 := by
  classical
  let active (t : ℤ) := I.filter fun r => lo r ≤ t ∧ t < lo r + (len r : ℤ)
  let levels := insert z (I.image lo)
  have hLevels : levels.Nonempty := ⟨z, Finset.mem_insert_self _ _⟩
  let low := levels.min' hLevels - 1
  have hLow : low ≤ z := by
    have hh := levels.min'_le z (Finset.mem_insert_self _ _)
    dsimp only [low]
    omega
  have hEmpty : active low = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨h₁, h₂, _⟩ := Finset.mem_filter.mp hr
    have hh := levels.min'_le (lo r) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lo h₁))
    dsimp only [low] at h₂
    omega
  have hStep (t : ℤ) : (∑ r ∈ active (t + 1), weight r) = ∑ r ∈ active t, weight r := by
    let common := active t ∩ active (t + 1)
    have hOld : active t \ common = I.filter (fun r => lo r + (len r : ℤ) = t + 1 ∧ 0 < len r) := by
      ext r
      simp only [active, common, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hr : r ∈ I
      · simp only [hr, true_and]
        omega
      · simp [hr]
    have hNew : active (t + 1) \ common = I.filter (fun r => lo r = t + 1 ∧ 0 < len r) := by
      ext r
      simp only [active, common, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hr : r ∈ I
      · simp only [hr, true_and]
        omega
      · simp [hr]
    have hEq := hEvent (t + 1)
    rw [← hOld, ← hNew] at hEq
    have hBefore : (∑ r ∈ active t \ common, weight r) + (∑ r ∈ common, weight r) =
        ∑ r ∈ active t, weight r := Finset.sum_sdiff Finset.inter_subset_left
    have hAfter : (∑ r ∈ active (t + 1) \ common, weight r) + (∑ r ∈ common, weight r) =
        ∑ r ∈ active (t + 1), weight r := Finset.sum_sdiff Finset.inter_subset_right
    exact hAfter.symm.trans ((congrArg (fun x => x + ∑ r ∈ common, weight r) hEq.symm).trans hBefore)
  have hAll (k : ℕ) : (∑ r ∈ active (low + (k : ℤ)), weight r) = 0 := by
    induction k with
    | zero => simp [hEmpty]
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, hStep]
      exact ih
  have hz : low + (((z - low).toNat : ℕ) : ℤ) = z := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hLow)]
    omega
  simpa only [hz] using hAll ((z - low).toNat)

/-- Period-divisible stream lengths prevent two different phase classes
from exchanging charge. Each phase class is neutral at every slice. -/
theorem TwoAxisCondition.signed_streams_phase_interval_balance {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (streams : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (coeff : ι → ℤ) (hlen : ∀ r ∈ streams, M ∣ len r)
    (hzero : (∑ r ∈ streams, coeff r •
      finiteRegionCharge P (extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (phase z : ℤ) :
    let phaseStreams := streams.filter fun r => normal r = j ∧ start r ≡ phase [ZMOD (M : ℤ)]
    (∑ r ∈ phaseStreams.filter (fun r => start r ≤ z ∧ z < start r + (len r : ℤ)),
      coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) = 0 := by
  intro phaseStreams
  apply intervalWeight_eq_zero_of_balanced_events
  intro t
  have hLenPhase (r : ι) (hr : r ∈ streams) : start r + (len r : ℤ) ≡ start r [ZMOD (M : ℤ)] := by
    have hd : (M : ℤ) ∣ (len r : ℤ) := by exact_mod_cast hlen r hr
    simpa only [add_zero] using (Int.ModEq.refl (start r)).add (Int.modEq_zero_iff_dvd.mpr hd)
  have hSrc (r : ι) (hr : r ∈ streams) (he : start r + (len r : ℤ) = t) :
      (start r ≡ phase [ZMOD (M : ℤ)]) ↔ (t ≡ phase [ZMOD (M : ℤ)]) := by
    rw [← he]
    exact ⟨fun h => (hLenPhase r hr).trans h, fun h => (hLenPhase r hr).symm.trans h⟩
  by_cases ht : t ≡ phase [ZMOD (M : ℤ)]
  · have hOld : phaseStreams.filter (fun r => start r + (len r : ℤ) = t ∧ 0 < len r) =
        streams.filter (fun r => normal r = j ∧ start r + (len r : ℤ) = t ∧ 0 < len r) := by
      ext r
      simp only [phaseStreams, Finset.mem_filter]
      exact ⟨fun ⟨⟨hr, hn, _⟩, he, hp⟩ => ⟨hr, hn, he, hp⟩,
        fun ⟨hr, hn, he, hp⟩ => ⟨⟨hr, hn, (hSrc r hr he).mpr ht⟩, he, hp⟩⟩
    have hNew : phaseStreams.filter (fun r => start r = t ∧ 0 < len r) =
        streams.filter (fun r => normal r = j ∧ start r = t ∧ 0 < len r) := by
      ext r
      simp only [phaseStreams, Finset.mem_filter]
      exact ⟨fun ⟨⟨hr, hn, _⟩, he, hp⟩ => ⟨hr, hn, he, hp⟩,
        fun ⟨hr, hn, he, hp⟩ => ⟨⟨hr, hn, he.symm ▸ ht⟩, he, hp⟩⟩
    rw [hOld, hNew]
    exact hP.signed_streams_event_balance M hM streams normal start len base coeff hlen hzero j t
  · have hOld : phaseStreams.filter (fun r => start r + (len r : ℤ) = t ∧ 0 < len r) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      simp only [phaseStreams, Finset.mem_filter] at hr
      exact ht ((hSrc r hr.1.1 hr.2.1).mp hr.1.2.2)
    have hNew : phaseStreams.filter (fun r => start r = t ∧ 0 < len r) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      simp only [phaseStreams, Finset.mem_filter] at hr
      exact ht (hr.2.1 ▸ hr.1.2.2)
    rw [hOld, hNew]

/-- The actual disjoint footprint union in a single normal direction and
start phase has zero projected charge on every literal slice. -/
theorem TwoAxisCondition.disjoint_streams_phase_union_charge_zero {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (I : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (hlen : ∀ r ∈ I, M ∣ len r)
    (hdisj : (I : Set ι).PairwiseDisjoint
      (fun r => extrudedRegion (normal r) (start r) (len r) (base r)))
    (hzero : finiteRegionCharge P
      (I.biUnion (fun r => extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (phase z : ℤ) :
    let selected := (I.filter fun r => normal r = j ∧ start r ≡ phase [ZMOD (M : ℤ)]).filter
      (fun r => start r ≤ z ∧ z < start r + (len r : ℤ))
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (selected.biUnion base) = 0 := by
  intro selected
  have hSum : (∑ r ∈ I, finiteRegionCharge P (extrudedRegion (normal r) (start r) (len r) (base r))) = 0 := by
    rw [← hzero]
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hdisj]
  have hWeight := hP.signed_streams_phase_interval_balance M hM I normal start len base
    (fun _ => (1 : ℤ)) hlen (by simpa only [one_zsmul] using hSum) j phase z
  have hSelected (r : ι) (hr : r ∈ selected) : r ∈ I ∧ normal r = j ∧
      start r ≤ z ∧ z < start r + (len r : ℤ) := by
    have h := Finset.mem_filter.mp hr
    have h' := Finset.mem_filter.mp h.1
    exact ⟨h'.1, h'.2.1, h.2⟩
  have hProj : (selected : Set ι).PairwiseDisjoint base := by
    intro r hr s hs hrs
    obtain ⟨hrI, hrj, hrlo, hrhi⟩ := hSelected r hr
    obtain ⟨hsI, hsj, hslo, hshi⟩ := hSelected s hs
    apply Finset.disjoint_left.mpr
    intro v hv hw
    let u : Site 4 := Fin.insertNth j z v
    have huR : u ∈ extrudedRegion (normal r) (start r) (len r) (base r) := by
      rw [hrj, mem_extrudedRegion]
      simpa only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using And.intro hrlo ⟨hrhi, hv⟩
    have huS : u ∈ extrudedRegion (normal s) (start s) (len s) (base s) := by
      rw [hsj, mem_extrudedRegion]
      simpa only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using And.intro hslo ⟨hshi, hw⟩
    exact Finset.disjoint_left.mp (hdisj hrI hsI hrs) huR huS
  have hCombine : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (selected.biUnion base) =
      ∑ r ∈ selected, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hProj
  rw [hCombine]
  simpa only [one_zsmul] using hWeight

end ContinuousRectangleTilings

end

/-! Literal stationary physical columns in the periodic intervals between events. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings





private theorem mem_box_of_slice {B : HalfOpenLatticeBox 4} (movie : Fin 4) (v : Site 4) :
    v ∈ B.finsetCells ↔
      (B.lower movie ≤ v movie ∧ v movie < B.upper movie) ∧
      Fin.removeNth movie v ∈ (projectedLatticeBox B movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
  · rintro ⟨h₀, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact h₀
    · exact h k

/-- Read the complete punctured subset in a stationary interval, and
derive its exact projected neutrality from the full physical region. -/
theorem stationaryMovieInterval_exact {P : Finset (Box 4)} {ι : Type*}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (lo : ℤ) (length : ℕ) (J : Finset ι) (hJ : J ⊆ I)
    (hLen : 0 < length) (hSpan : ambient.lower movie ≤ lo ∧ lo + (length : ℤ) ≤ ambient.upper movie)
    (hFixed : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
      (((B p).lower movie ≤ z ∧ z < (B p).upper movie) ↔ p ∈ J))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    let base := (projectedLatticeBox ambient movie).finsetCells
    let physical := J.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    let whole := ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)
    extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base ∧
      projectedRegionSlice movie lo whole = base \ physical ∧
      finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 := by
  intro base physical whole
  have hRegion : extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base := by
    ext v
    simp only [whole, base, physical, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion, mem_extrudedRegion,
      mem_box_of_slice movie]
    constructor
    · rintro ⟨hl, hu, hb, hn⟩
      refine ⟨⟨⟨⟨hSpan.1.trans hl, hu.trans_le hSpan.2⟩, hb⟩, ?_⟩, hl, hu, hb⟩
      · rintro ⟨p, hp, hT, hf⟩
        exact hn ⟨p, (hFixed p hp _ hl hu).mp hT, hf⟩
    · rintro ⟨⟨_, hn⟩, hl, hu, hb⟩
      refine ⟨hl, hu, hb, ?_⟩
      rintro ⟨p, hp, hf⟩
      exact hn ⟨p, hJ hp, (hFixed p (hJ hp) _ hl hu).mpr hp, hf⟩
  have hSlice : projectedRegionSlice movie lo whole = base \ physical := by
    ext v
    let u : Site 4 := Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie lo v
    have hUeq : u movie = lo := Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℤ) movie lo v
    have hVeq : Fin.removeNth movie u = v := Fin.removeNth_insertNth (α := fun _ : Fin 4 => ℤ) movie lo v
    have hLength : lo < lo + (length : ℤ) := lt_add_of_pos_right _ (by exact_mod_cast hLen)
    rw [mem_projectedRegionSlice]
    change u ∈ whole ↔ v ∈ base \ physical
    have hBase (hv : u ∈ whole) : u ∈ extrudedRegion movie lo length base := by
      have hu : u ∈ ambient.finsetCells := Finset.mem_sdiff.mp hv |>.1
      rw [mem_extrudedRegion, hUeq, hVeq]
      exact ⟨le_rfl, hLength, hVeq ▸ ((mem_box_of_slice movie u).mp hu).2⟩
    have he : u ∈ extrudedRegion movie lo length (base \ physical) ↔ v ∈ base \ physical := by
      rw [mem_extrudedRegion, hUeq, hVeq]
      simp only [le_refl, hLength, true_and]
    rw [← he, hRegion, Finset.mem_inter]
    exact ⟨fun hu => ⟨hu, hBase hu⟩, And.left⟩
  exact ⟨hRegion, hSlice, hSlice ▸ finiteRegionCharge_projectedSlice_eq_zero P movie lo whole hZero⟩

end ContinuousRectangleTilings

end

/-! Uniformly fill literal event-free slabs of an actual directional problem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule



theorem DirectionalHoleAdmissible.projected_width_bound {ambient B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g₀ B₀ G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g₀ B₀ G kind)
    (hKind : kind.isBaseRun = false) (j : Fin 3) :
    (projectedLatticeBox B movie).upper j - (projectedLatticeBox B movie).lower j ≤ (B₀ : ℤ) := by
  cases kind with
  | bounded => exact h.side_condition (movie.succAbove j)
  | movieLong => exact h.side_condition (movie.succAbove j) (Fin.succAbove_ne _ _)
  | baseRun => cases hKind

theorem DirectionalHoleKind.base_gap_of_not_run {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (hKind : kind.isBaseRun = false) (g₀ G : ℕ) (j : Fin 3) :
    kind.requiredGap g₀ G (movie.succAbove j) = G := by
  rw [DirectionalHoleKind.requiredGap.eq_def, if_neg (Fin.succAbove_ne _ _)]
  cases kind <;> first | rfl | cases hKind



end ContinuousRectangleTilings

end

/-! Read the exact normal intervals of movie clips into the phase processor. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings



namespace PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}













theorem normalLength_dvd (C : PeriodicMovieClip M movie) : (M : ℕ) ∣ C.normalLength := by
  apply Int.natCast_dvd_natCast.mp
  rw [C.normalLength_cast]
  exact C.periodic



/-- A family of clips can be read in the actual normal direction at each
level and phase, while retaining its original movie cell sets exactly. -/
theorem phaseSlice_neutral {P : Finset (Box 4)} {ι : Type*} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (I : Finset ι)
    (C : ι → PeriodicMovieClip M movie)
    (hApart : (I : Set ι).PairwiseDisjoint fun p =>
      extrudedRegion movie (C p).start (C p).width (C p).footprint.finsetCells)
    (hZero : finiteRegionCharge P (I.biUnion fun p =>
      extrudedRegion movie (C p).start (C p).width (C p).footprint.finsetCells) = 0)
    (axis : Fin 4) (phase level : ℤ) :
    let group := I.filter (fun p => (C p).axis = axis ∧ (C p).normalStart ≡ phase [ZMOD (M : ℤ)])
    let active := group.filter (fun p => (C p).normalStart ≤ level ∧ level < (C p).normalStart + ((C p).normalLength : ℤ))
    finiteRegionCharge (deleteAxisPalette P axis) (active.biUnion fun p => (C p).crossSection) = 0 := by
  apply hP.disjoint_streams_phase_union_charge_zero M hM I (fun p => (C p).axis)
    (fun p => (C p).normalStart) (fun p => (C p).normalLength) (fun p => (C p).crossSection)
    (fun p _ => (C p).normalLength_dvd) _ _ axis phase level
  · simpa only [normalReadback] using hApart
  · simpa only [normalReadback] using hZero

end PeriodicMovieClip
end ContinuousRectangleTilings

end

/-! The normal and movie descriptions of literal outgoing ports coincide. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ}
variable {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}



















theorem asPeriodicMovieClip_cover (S : LiteralMoviePorts M movie face upper bound forward U) :
    (Finset.univ : Finset (Fin S.count)).biUnion (fun p => (S.asPeriodicMovieClip p).movieCells) = U := by
  simpa only [S.asPeriodicMovieClip_cells] using S.cover

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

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

/-! Fixed finite periodic slabs for collector phase groups. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

namespace LiteralMovieChronology





end LiteralMovieChronology







theorem collectorPhaseIndex_injective (M : ℕ+) :
    Function.Injective (fun p : CollectorPhaseGroup M => (collectorPhaseIndex M p).val) := by
  intro p q he
  exact (collectorPhaseIndex M).injective (Fin.ext he)

theorem collectorPhaseIndex_exactly_once (M : ℕ+) (k : ℕ) (hk : k < 3 * (M : ℕ)) :
    ∃! p : CollectorPhaseGroup M, (collectorPhaseIndex M p).val = k := by
  refine ⟨(collectorPhaseIndex M).symm ⟨k, hk⟩, ?_, ?_⟩
  · exact congrArg Fin.val ((collectorPhaseIndex M).apply_symm_apply ⟨k, hk⟩)
  · intro p hp
    apply (collectorPhaseIndex M).injective
    rw [(collectorPhaseIndex M).apply_symm_apply]
    exact Fin.ext hp



namespace ProjectedArray.PositiveArrayStage



end ProjectedArray.PositiveArrayStage

namespace LiteralMovieChronology



end LiteralMovieChronology

end ContinuousRectangleTilings

end

/-! Exact outside charge for the actual free collector interval. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem mem_literalMovie_ambient (ambient : HalfOpenLatticeBox 4) (movie : Fin 4) (u : Site 4) :
    u ∈ ambient.finsetCells ↔
      ambient.lower movie ≤ u movie ∧ u movie < ambient.upper movie ∧
        movie.removeNth u ∈ (projectedLatticeBox ambient movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    exact ⟨(h movie).1, (h movie).2, fun j => h (movie.succAbove j)⟩
  · rintro ⟨hl, hu, ht⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact ⟨hl, hu⟩
    · exact ht k



end ContinuousRectangleTilings

end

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







theorem leftHeight_end : A.lower movie + (S.leftHeight : ℤ) = S.time.lo := by
  have h := S.time.within.1
  unfold leftHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem rightHeight_end : S.outsideStart + (S.rightHeight : ℤ) = A.upper movie := by
  have h := S.time.within.2
  unfold outsideStart rightHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega







end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! The actual complete run shells account for their exact positive
replacement and lie outside the stationary collector. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (R : ScheduledMovieRealization S)

theorem reserve_difference_cells :
    R.wrappedPhysical \ R.rawPhysical =
      (physicalRunInventory I kind).biUnion (fun p => (R.packet p).reserve.finsetCells \ (B p.val).finsetCells) := by
  ext u
  simp only [wrappedPhysical, rawPhysical, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨p, hp, hu⟩, hRaw⟩
    cases hr : (kind p).isBaseRun
    · exact False.elim (hRaw ⟨p, hp, R.physicalBox_eq_native p hr ▸ hu⟩)
    · let r : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have he : R.physicalBox p = (R.packet r).reserve := R.physicalBox_eq_run r
      rw [he] at hu
      exact ⟨r, mem_physicalRunInventory r, hu, fun hb => hRaw ⟨p, hp, hb⟩⟩
  · rintro ⟨r, _, hu, hHole⟩
    have he : R.physicalBox r.val = (R.packet r).reserve := R.physicalBox_eq_run r
    refine ⟨⟨r.val, r.property.1, he.symm ▸ hu⟩, ?_⟩
    rintro ⟨p, hp, hb⟩
    by_cases h : r.val = p
    · exact hHole (h.symm ▸ hb)
    · exact Finset.disjoint_left.mp (R.run_avoids_physical r p hp h) hu hb



theorem reserveDifference_subset_outside :
    let base := (projectedLatticeBox A movie).finsetCells
    R.wrappedPhysical \ R.rawPhysical ⊆
      extrudedRegion movie (A.lower movie) S.leftHeight base ∪
        extrudedRegion movie S.outsideStart S.rightHeight base := by
  intro base
  rw [R.reserve_difference_cells]
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  let packet := R.packet p
  have hReserve := Finset.mem_sdiff.mp hu |>.1
  have hU := (packet.reserve.mem_finsetCells_iff u).mp hReserve movie
  have hIn := (mem_literalMovie_ambient A movie u).mp (packet.geometry.in_ambient.finsetCells_subset hReserve)
  have hOwner := S.assigned p
  rw [← List.mem_toFinset, S.order_cover] at hOwner
  have hLeft := S.leftHeight_end
  have hRight := S.rightHeight_end
  have hW := packet.geometry.in_band
  change _ ≤ packet.reserve.lower movie ∧ packet.reserve.upper movie ≤ _ at hW
  rcases S.time.run_clear (S.assign p) hOwner with h | h
  · apply Finset.mem_union_right
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    refine ⟨?_, hRight.symm ▸ hIn.2.1, hIn.2.2⟩
    unfold ScheduledDirectionalMovie.outsideStart
    omega
  · apply Finset.mem_union_left
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    exact ⟨hIn.1, hLeft.symm ▸ (show u movie < S.time.lo by omega), hIn.2.2⟩



end ScheduledMovieRealization

end ContinuousRectangleTilings

/-! Assign exact absolute normal phases to the collector's scheduled slots. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}





theorem phaseResidue_readback (X : PeriodicMovieClip M movie) :
    ((X.phaseResidue.val : ℕ) : ℤ) = X.normalStart % (M : ℤ) := by
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')

theorem phaseGroup_eq_iff (X : PeriodicMovieClip M movie) (r : CollectorPhaseGroup M) :
    X.phaseGroup = r ↔ X.axis = movie.succAbove r.1 ∧ X.normalStart ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] := by
  have hrLo : (0 : ℤ) ≤ r.2.val := Int.natCast_nonneg _
  have hrHi : (r.2.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr r.2.isLt
  have hMod : (r.2.val : ℤ) % (M : ℤ) = (r.2.val : ℤ) := Int.emod_eq_of_lt hrLo hrHi
  constructor
  · intro h
    have ha : X.normal = r.1 := congrArg Prod.fst h
    have hp : X.phaseResidue = r.2 := congrArg Prod.snd h
    refine ⟨congrArg movie.succAbove ha, ?_⟩
    change X.normalStart % (M : ℤ) = (r.2.val : ℤ) % (M : ℤ)
    rw [hMod, ← X.phaseResidue_readback, hp]
  · rintro ⟨ha, hp⟩
    apply Prod.ext
    · exact Fin.succAbove_right_injective ha
    · apply Fin.ext
      apply Int.ofNat_inj.mp
      change ((X.phaseResidue.val : ℕ) : ℤ) = (r.2.val : ℤ)
      rw [X.phaseResidue_readback]
      rw [← hMod]
      exact hp

/-- The exact group assigned to a movie slab has neutral projected
charge on every actual lattice slice of its retained normal intervals. -/
theorem scheduledPhaseSlice_neutral {P : Finset (Box 4)} {ι : Type*}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (X : ι → PeriodicMovieClip M movie)
    (hDis : (I : Set ι).PairwiseDisjoint (fun p => (X p).movieCells))
    (hZero : finiteRegionCharge P (I.biUnion fun p => (X p).movieCells) = 0)
    (r : CollectorPhaseGroup M) (level : ℤ) :
    let group := I.filter (fun p => (X p).phaseGroup = r)
    let active := group.filter (fun p => (X p).normalStart ≤ level ∧ level < (X p).normalStart + ((X p).normalLength : ℤ))
    finiteRegionCharge (deleteAxisPalette P (movie.succAbove r.1))
      (active.biUnion fun p => (X p).crossSection) = 0 := by
  intro group active
  have hs := phaseSlice_neutral hP hM I X hDis hZero (movie.succAbove r.1) (r.2.val : ℤ) level
  simpa only [active, group, phaseGroup_eq_iff] using hs

end ContinuousRectangleTilings.PeriodicMovieClip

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

theorem residual_movie_clip_eq (movie : Fin 4) (base : Finset (Site 3))
    (reserved : Finset (Site 4)) :
    extrudedRegion movie start C.height base \ reserved =
      extrudedRegion movie start C.height base \
        reserved.filter (fun u => start ≤ u movie ∧ u movie < finish) := by
  ext u
  have hHeight := C.height_cast
  have he : start + (C.height : ℤ) = finish := by omega
  simp only [Finset.mem_sdiff, Finset.mem_filter, mem_extrudedRegion, he]
  tauto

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

/-! The exact continuing lanes on any collector slot can be held as
stationary physical holes without changing the projected charge. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem PeriodicMovieClip.footprint_charge_zero {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (C : PeriodicMovieClip M movie) (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    finiteRegionCharge (deleteAxisPalette P movie) C.footprint.finsetCells = 0 := by
  have hSides (Q : Box 3) (hQ : Q ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (Q j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hQ
    exact hM R hR (movie.succAbove j)
  exact (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hSides C.footprint
    C.ordered C.normal C.periodic

namespace StraightMovieBridge

theorem continuingCollectorLanes_projected_neutral {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι κ : Type} (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → ℕ)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (emit : κ → ℕ)
    (base physical : Finset (Site 3))
    (hRaw : finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0)
    (hJ : ∀ p ∈ J, (X p).outgoing.footprint.finsetCells ⊆ base \ physical)
    (hK : ∀ p ∈ K, (Y p).outgoing.footprint.finsetCells ⊆ base \ physical)
    (hSepJ : (J : Set ι).PairwiseDisjoint fun p => (X p).outgoing.footprint.finsetCells)
    (hSepK : (K : Set κ).PairwiseDisjoint fun p => (Y p).outgoing.footprint.finsetCells)
    (hCross : ∀ p ∈ J, ∀ q ∈ K, Disjoint (X p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells)
    (k : ℕ) :
    finiteRegionCharge (deleteAxisPalette P movie)
      (base \ (physical ∪ continuingCollectorLanes J X receive K Y emit k)) = 0 := by
  classical
  let J' := J.filter fun p => k < receive p
  let K' := K.filter fun p => emit p < k
  let A := J'.biUnion fun p => (X p).outgoing.footprint.finsetCells
  let B := K'.biUnion fun p => (Y p).outgoing.footprint.finsetCells
  have hF : A ∪ B ⊆ base \ physical :=
    Finset.union_subset (Finset.biUnion_subset.mpr fun p hp => hJ p (Finset.mem_filter.mp hp).1)
      (Finset.biUnion_subset.mpr fun p hp => hK p (Finset.mem_filter.mp hp).1)
  have hA : finiteRegionCharge (deleteAxisPalette P movie) A = 0 := by
    unfold A finiteRegionCharge
    rw [Finset.sum_biUnion (fun _ hp _ hq hne => hSepJ (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hne)]
    apply Finset.sum_eq_zero
    intro p _
    exact (X p).outgoing.footprint_charge_zero hP hM
  have hB : finiteRegionCharge (deleteAxisPalette P movie) B = 0 := by
    unfold B finiteRegionCharge
    rw [Finset.sum_biUnion (fun _ hp _ hq hne => hSepK (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hne)]
    apply Finset.sum_eq_zero
    intro p _
    exact (Y p).outgoing.footprint_charge_zero hP hM
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hCross p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1) hu hv
  have hRead : base \ (physical ∪ continuingCollectorLanes J X receive K Y emit k) =
      (base \ physical) \ (A ∪ B) := by
    ext u
    simp only [continuingCollectorLanes, J', K', A, B, Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hRead, finiteRegionCharge_sdiff_of_subset _ _ _ hF, hRaw,
    finiteRegionCharge_union _ _ _ hAB, hA, hB, add_zero, sub_zero]

end StraightMovieBridge
end ContinuousRectangleTilings

/-! On each actual collector slot both directions belong to the same
normal/residue group. Their neutrality uses the whole true family charge. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {ι κ : Type}

theorem activeCollectorClips_eq_phaseGroup
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M) :
    let terminal := Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)
    let receive := fun p => (collectorPhaseIndex M (X p).incoming.phaseGroup).val
    let emit := fun q => (collectorPhaseIndex M (Y q).outgoing.phaseGroup).val
    activeCollectorClips J X receive K Y emit (collectorPhaseIndex M r).val =
      ((J.disjSum K).filter (fun p => (terminal p).phaseGroup = r)).biUnion
        (fun p => (terminal p).movieCells) := by
  intro terminal receive emit
  have hJ (p : ι) : (collectorPhaseIndex M r).val = receive p ↔ (X p).incoming.phaseGroup = r := by
    constructor
    · intro h
      exact (collectorPhaseIndex_injective M h).symm
    · intro h
      change _ = (collectorPhaseIndex M (X p).incoming.phaseGroup).val
      rw [h]
  have hK (p : κ) : (collectorPhaseIndex M r).val = emit p ↔ (Y p).outgoing.phaseGroup = r := by
    constructor
    · intro h
      exact (collectorPhaseIndex_injective M h).symm
    · intro h
      change _ = (collectorPhaseIndex M (Y p).outgoing.phaseGroup).val
      rw [h]
  ext u
  simp only [activeCollectorClips, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, hJ, hK]
  constructor
  · rintro (⟨p, hp, hu⟩ | ⟨q, hq, hu⟩)
    · exact ⟨Sum.inl p, ⟨Finset.inl_mem_disjSum.mpr hp.1, hp.2⟩, hu⟩
    · exact ⟨Sum.inr q, ⟨Finset.inr_mem_disjSum.mpr hq.1, hq.2⟩, hu⟩
  · rintro ⟨p, hp, hu⟩
    cases p with
    | inl p => exact Or.inl ⟨p, ⟨Finset.inl_mem_disjSum.mp hp.1, hp.2⟩, hu⟩
    | inr p => exact Or.inr ⟨p, ⟨Finset.inr_mem_disjSum.mp hp.1, hp.2⟩, hu⟩

theorem twoEndedCollector_phaseSlot_neutral
    {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) :
    let I := J.disjSum K
    let terminal := Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)
    let receive := fun p => (collectorPhaseIndex M (X p).incoming.phaseGroup).val
    let emit := fun q => (collectorPhaseIndex M (Y q).outgoing.phaseGroup).val
    ((I : Set (ι ⊕ κ)).PairwiseDisjoint fun p => (terminal p).movieCells) →
    finiteRegionCharge P (I.biUnion (fun p => (terminal p).movieCells)) = 0 →
    ∀ (r : CollectorPhaseGroup M), let group := I.filter (fun p => (terminal p).phaseGroup = r)
      activeCollectorClips J X receive K Y emit (collectorPhaseIndex M r).val =
        group.biUnion (fun p => (terminal p).movieCells) ∧
      ∀ level : ℤ,
      let active := group.filter (fun p => (terminal p).normalStart ≤ level ∧
        level < (terminal p).normalStart + ((terminal p).normalLength : ℤ))
      finiteRegionCharge (deleteAxisPalette P (movie.succAbove r.1))
        (active.biUnion fun p => (terminal p).crossSection) = 0 := by
  intro I terminal receive emit hApart hZero r group
  exact ⟨activeCollectorClips_eq_phaseGroup J X K Y r,
    fun level => PeriodicMovieClip.scheduledPhaseSlice_neutral hP hM I terminal hApart hZero r level⟩

end ContinuousRectangleTilings.StraightMovieBridge

/-! Stitch the positive actual phase slots into one central processor,
retaining only the portions of the literal two-ended bridges in it. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {ι κ : Type} {P : Finset (Box 4)} {start finish : ℤ}

theorem tile_twoEndedCollector_of_phaseSlots
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (C : LiteralMovieChronology start finish M) (hCount : C.count = 3 * (M : ℕ))
    (base physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) :
    let all := J.disjSum K
    let terminal := Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)
    let receive := fun p => (collectorPhaseIndex M (X p).incoming.phaseGroup).val
    let emit := fun q => (collectorPhaseIndex M (Y q).outgoing.phaseGroup).val
    (((all : Set (ι ⊕ κ))).PairwiseDisjoint fun p => (terminal p).movieCells) →
    finiteRegionCharge P (all.biUnion (fun p => (terminal p).movieCells)) = 0 →
    finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 →
    (∀ p ∈ J, (X p).outgoing.footprint.finsetCells ⊆ base \ physical) →
    (∀ q ∈ K, (Y q).outgoing.footprint.finsetCells ⊆ base \ physical) →
    ((J : Set ι).PairwiseDisjoint fun p => (X p).outgoing.footprint.finsetCells) →
    ((K : Set κ).PairwiseDisjoint fun p => (Y p).outgoing.footprint.finsetCells) →
    (∀ p ∈ J, ∀ q ∈ K, Disjoint (X p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells) →
    (∀ p ∈ J, (X p).cut ≤ start ∧ (X p).arrival = (C.cell (receive p)).lower ∧
      (X p).arrivalWidth ≤ (C.cell (receive p)).width) →
    (∀ q ∈ K, (Y q).cut = (C.cell (emit q)).upper ∧ finish ≤ (Y q).arrival ∧
      (Y q).outgoing.width ≤ (C.cell (emit q)).width) →
    (∀ r : CollectorPhaseGroup M, let k := (collectorPhaseIndex M r).val
      let group := all.filter (fun p => (terminal p).phaseGroup = r)
      let old := physical ∪ continuingCollectorLanes J X receive K Y emit k
      finiteRegionCharge (deleteAxisPalette P movie) (base \ old) = 0 →
      (∀ level : ℤ, let active := group.filter (fun p => (terminal p).normalStart ≤ level ∧
          level < (terminal p).normalStart + ((terminal p).normalLength : ℤ))
        finiteRegionCharge (deleteAxisPalette P (movie.succAbove r.1))
          (active.biUnion fun p => (terminal p).crossSection) = 0) →
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width (base \ old) \
        group.biUnion (fun p => (terminal p).movieCells))) →
    let bridges := (J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun q => (Y q).cells)
    let reserve := bridges.filter (fun u => start ≤ u movie ∧ u movie < finish)
    reserve ⊆ extrudedRegion movie start C.height (base \ physical) ∧
      FiniteRegionTiling P (extrudedRegion movie start C.height (base \ physical) \ reserve) := by
  intro all terminal receive emit hTerminal hZero hRaw hJ hK hSepJ hSepK hCross hTimeL hTimeR fill bridges reserve
  let inputIndex (p : ι) : Fin C.count :=
    ⟨receive p, hCount.symm ▸ (collectorPhaseIndex M (X p).incoming.phaseGroup).isLt⟩
  let outputIndex (q : κ) : Fin C.count :=
    ⟨emit q, hCount.symm ▸ (collectorPhaseIndex M (Y q).outgoing.phaseGroup).isLt⟩
  have hSlab (k : ℕ) (hk : k < C.count) :
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
        (base \ (physical ∪ continuingCollectorLanes J X receive K Y emit k)) \
          activeCollectorClips J X receive K Y emit k) := by
    obtain ⟨r, hr, _⟩ := collectorPhaseIndex_exactly_once M k (hCount ▸ hk)
    subst k
    obtain ⟨hRead, hActive⟩ := twoEndedCollector_phaseSlot_neutral hP hM J X K Y hTerminal hZero r
    have hDomain := continuingCollectorLanes_projected_neutral hP hM J X receive K Y emit base physical
      hRaw hJ hK hSepJ hSepK hCross (collectorPhaseIndex M r).val
    rw [hRead]
    exact fill r hDomain hActive
  have hPositive := tile_twoEndedCollector_residual C base physical J X inputIndex K Y outputIndex
    (fun p hp => (hTimeL p hp).1) (fun p hp => (hTimeL p hp).2.1) (fun p hp => (hTimeL p hp).2.2)
    (fun q hq => (hTimeR q hq).1) (fun q hq => (hTimeR q hq).2.1) (fun q hq => (hTimeR q hq).2.2) hSlab
  have projected_of_bridge (V : StraightMovieBridge M movie) (u : Site 4) (h : u ∈ V.cells) :
      movie.removeNth u ∈ V.outgoing.footprint.finsetCells := by
    rw [V.exactCells] at h
    exact ((mem_extrudedRegion _ _ _ _ _).mp h).2.2
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨h, hl, hh⟩ := Finset.mem_filter.mp hu
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    refine ⟨hl, by have hw := C.height_cast; omega, ?_⟩
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp h
      exact hJ p hp (projected_of_bridge (X p) u hu)
    · obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp h
      exact hK q hq (projected_of_bridge (Y q) u hu)
  · change FiniteRegionTiling P (extrudedRegion movie start C.height (base \ physical) \
      bridges.filter (fun u => start ≤ u movie ∧ u movie < finish))
    rw [← C.residual_movie_clip_eq movie (base \ physical) bridges]
    exact hPositive

end ContinuousRectangleTilings.StraightMovieBridge

/-! The two-ended parked collector is solved using its actual singleton
terminal geometry. The source charge ledger is retained through both
orientations. Numerical solvers are selected here; there is no supplied
positive target-phase filler. The sole remaining filling input for each
geometric plan is its literal projected native cap-and-middle complement.
-/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped BigOperators Classical
open StraightMovieBridge



namespace SingletonParkedCollectorPhase

variable {τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
  {physical raw : Finset (Site 3)} {S : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
  {time : ℤ} {height : ℕ} {r : CollectorPhaseGroup M}
  {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}
  (D : SingletonParkedCollectorPhase P M movie A physical raw S clip upper time height r
    minimum nativeCount carrierCount oldBound oldClear C mesh)





end SingletonParkedCollectorPhase

namespace StraightMovieBridge

theorem twoEndedTerminal_pairwise {ι κ : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (K : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (hJ : (J : Set ι).PairwiseDisjoint fun p => (X p).outgoing.footprint.finsetCells)
    (hK : (K : Set κ).PairwiseDisjoint fun p => (Y p).outgoing.footprint.finsetCells)
    (hCross : ∀ p ∈ J, ∀ q ∈ K, Disjoint (X p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells) :
    (J.disjSum K : Set (ι ⊕ κ)).PairwiseDisjoint
      (fun p => ((Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)) p).movieCells) := by
  have hFrom (U V : PeriodicMovieClip M movie)
      (h : Disjoint U.footprint.finsetCells V.footprint.finsetCells) : Disjoint U.movieCells V.movieCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp h ((mem_extrudedRegion _ _ _ _ u).mp hu).2.2
      ((mem_extrudedRegion _ _ _ _ u).mp hv).2.2
  intro p hp q hq hpq
  cases p with
  | inl p =>
    have hp' := Finset.inl_mem_disjSum.mp hp
    cases q with
    | inl q => exact hFrom _ _ (hJ hp' (Finset.inl_mem_disjSum.mp hq) (fun h => hpq (congrArg Sum.inl h)))
    | inr q => exact hFrom _ _ (hCross p hp' q (Finset.inr_mem_disjSum.mp hq))
  | inr p =>
    have hp' := Finset.inr_mem_disjSum.mp hp
    cases q with
    | inl q => exact hFrom _ _ (hCross q (Finset.inl_mem_disjSum.mp hq) p hp').symm
    | inr q => exact hFrom _ _ (hK hp' (Finset.inr_mem_disjSum.mp hq) (fun h => hpq (congrArg Sum.inr h)))

theorem twoEndedTerminal_charge_zero_of_source_sum {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (K : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (sourceL : ι → Finset (Site 4)) (sourceR : κ → Finset (Site 4))
    (hDis : (J.disjSum K : Set (ι ⊕ κ)).PairwiseDisjoint
      (fun p => ((Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)) p).movieCells))
    (hSource : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) + (∑ p ∈ K, finiteRegionCharge P (sourceR p)) = 0)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (X p).incoming.movieCells = 0)
    (hR : ∀ p ∈ K, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (Y p).outgoing.movieCells = 0) :
    finiteRegionCharge P ((J.disjSum K).biUnion
      (fun p => ((Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)) p).movieCells)) = 0 := by
  have hSumL : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) +
      (∑ p ∈ J, finiteRegionCharge P (X p).incoming.movieCells) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hL
  have hSumR : (∑ p ∈ K, finiteRegionCharge P (sourceR p)) +
      (∑ p ∈ K, finiteRegionCharge P (Y p).outgoing.movieCells) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hR
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hDis, Finset.sum_disjSum]
  change (∑ p ∈ J, finiteRegionCharge P (X p).incoming.movieCells) +
    (∑ p ∈ K, finiteRegionCharge P (Y p).outgoing.movieCells) = 0
  linear_combination (norm := abel) hSumL + hSumR - hSource

end StraightMovieBridge



end ContinuousRectangleTilings

end

/-! A real central collector from the original globally parked left/right
keys. Machine outputs may be included in either original sum of keys.
Only literal source/physical positions and their true charge are supplied;
all per-axis numerical data and all phase fillings are derived internally. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped BigOperators Classical



theorem ParkedCollectorCenterBudget.tile_center
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) {M : ℕ+} {movie : Fin 4}
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {cutoff minimum capMinimum a oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (B : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum a oldBound pad physicalBound rawBound
      physicalCount sourceCount kb oldFat oldClear)
    {ι κ υ : Type} [Fintype υ] {start finish : ℤ} (C : LiteralMovieChronology start finish M)
    (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (boxes : υ → HalfOpenLatticeBox 3)
    (G : ParkedCollectorCenterPositions B C A physical J X K Y boxes)
    (hAmbient : finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0)
    (hCuts : ∀ p ∈ J, (X p).cut ≤ start)
    (hArrivals : ∀ p ∈ K, finish ≤ (Y p).arrival)
    (sourceL : ι → Finset (Site 4)) (sourceR : κ → Finset (Site 4))
    (hSource : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) +
      (∑ p ∈ K, finiteRegionCharge P (sourceR p)) = 0)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (X p).incoming.movieCells = 0)
    (hR : ∀ p ∈ K, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (Y p).outgoing.movieCells = 0) :
    let bridges := (J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells)
    let reserve := bridges.filter (fun u => start ≤ u movie ∧ u movie < finish)
    reserve ⊆ extrudedRegion movie start C.height (A.finsetCells \ physical) ∧
      FiniteRegionTiling P (extrudedRegion movie start C.height (A.finsetCells \ physical) \ reserve) := by
  intro bridges reserve
  have hGuard : (0 : ℤ) ≤ B.numerics.sourceGuard := Int.natCast_nonneg _
  have hJ (p : ι) (hp : p ∈ J) : (X p).outgoing.footprint.finsetCells ⊆ A.finsetCells \ physical := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨(G.hNest (.inl p) (Finset.inl_mem_disjSum.mpr hp)).finsetCells_subset hu, ?_⟩
    intro hPhys
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (G.hPhysicalSub hPhys)
    exact Finset.disjoint_left.mp ((G.hSourceBox (.inl p) (Finset.inl_mem_disjSum.mpr hp) i).disjoint_finsetCells hGuard) hu hi
  have hK (p : κ) (hp : p ∈ K) : (Y p).outgoing.footprint.finsetCells ⊆ A.finsetCells \ physical := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨(G.hNest (.inr p) (Finset.inr_mem_disjSum.mpr hp)).finsetCells_subset hu, ?_⟩
    intro hPhys
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (G.hPhysicalSub hPhys)
    exact Finset.disjoint_left.mp ((G.hSourceBox (.inr p) (Finset.inr_mem_disjSum.mpr hp) i).disjoint_finsetCells hGuard) hu hi
  have hSepJ : (J : Set ι).PairwiseDisjoint fun p => (X p).outgoing.footprint.finsetCells := by
    intro p hp q hq hne
    exact (G.hPair (Finset.inl_mem_disjSum.mpr hp) (Finset.inl_mem_disjSum.mpr hq)
      (fun h => hne (Sum.inl.inj h))).disjoint_finsetCells hGuard
  have hSepK : (K : Set κ).PairwiseDisjoint fun p => (Y p).outgoing.footprint.finsetCells := by
    intro p hp q hq hne
    exact (G.hPair (Finset.inr_mem_disjSum.mpr hp) (Finset.inr_mem_disjSum.mpr hq)
      (fun h => hne (Sum.inr.inj h))).disjoint_finsetCells hGuard
  have hCross (p : ι) (hp : p ∈ J) (q : κ) (hq : q ∈ K) :
      Disjoint (X p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells :=
    (G.hPair (Finset.inl_mem_disjSum.mpr hp) (Finset.inr_mem_disjSum.mpr hq) (by simp)).disjoint_finsetCells hGuard
  have hTerminal := twoEndedTerminal_pairwise J X K Y hSepJ hSepK hCross
  have hZero := twoEndedTerminal_charge_zero_of_source_sum J X K Y sourceL sourceR hTerminal hSource hL hR
  have hCell (axis : Fin 3) : 0 < (B.budget axis).C := by have h := (B.budget axis).coarse; omega
  have hSeeds (r : CollectorPhaseGroup M) := B.numerics.exists_seed_of_positions B.cutoff_period B.cap_pad hCell
    C G.hCount A physical J X K Y boxes minimum G.hAmbient G.hClock G.hLeft G.hRight G.hLeftWidth G.hRightWidth
    G.hPhysicalCount G.hSources G.hBoxNest G.hBoxSize G.hBoxWall G.hBoxPair G.hNest G.hNormalPositive
    G.hShort G.hShortWall G.hOwnWall G.hFar G.hPair G.hSourceBox G.hPhysicalSub G.hPatch r
  let seed (r : CollectorPhaseGroup M) := Classical.choice (hSeeds r)
  have hFrame (axis : Fin 3) : oldBound + 2 * oldClear axis ≤ oldBound + 2 * Finset.univ.sup oldClear :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Finset.le_sup (Finset.mem_univ axis))) oldBound
  apply tile_twoEndedCollector_of_phaseSlots hP hM C G.hCount A.finsetCells physical J X K Y hTerminal hZero
    hAmbient hJ hK hSepJ hSepK hCross
    (fun p hp => ⟨hCuts p hp, (G.hLeft p hp).1, (G.hLeft p hp).2⟩)
    (fun p hp => ⟨(G.hRight p hp).1, hArrivals p hp, (G.hRight p hp).2⟩)
  intro r _ _ _ _ _
  exact B.compiler M hM B.cutoff_period movie A physical J X K Y r
    (C.cell (collectorPhaseIndex M r).val).lower (C.cell (collectorPhaseIndex M r).val).width
    minimum (middleCollectorNativeCount physicalCount) (2 * sourceCount) oldBound (oldClear r.1)
    (B.budget r.1).C (B.budget r.1).mesh (oldBound + 2 * Finset.univ.sup oldClear)
    (seed r) (hFrame r.1) (B.target r.1) hAmbient hTerminal hZero

end ContinuousRectangleTilings

end

/-! The spatial part of the original collector catalogue comes from actual
parking choices. Its readback permits different movie widths and timestamps,
and preserves original sum tags when machine and outside sources are joined. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical





theorem CollectorSpatialCatalogue.congr_clips
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {source clip : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {cutoff minimum pad rawBound oldBound guard : ℕ}
    (G : CollectorSpatialCatalogue M movie A I source J obstacle cutoff minimum pad rawBound oldBound guard)
    (hFoot : ∀ p ∈ I, (clip p).footprint = (source p).footprint)
    (hNormal : ∀ p ∈ I, (clip p).normal = (source p).normal) :
    CollectorSpatialCatalogue M movie A I clip J obstacle cutoff minimum pad rawBound oldBound guard := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hFoot p hp]
    exact G.nested p hp
  · intro p hp
    rw [hFoot p hp, hNormal p hp]
    exact G.normal_positive p hp
  · intro p hp j hj
    rw [hNormal p hp] at hj
    rw [hFoot p hp]
    exact G.short_widths p hp j hj
  · intro p hp j hj
    rw [hNormal p hp] at hj
    rw [hFoot p hp]
    exact G.short_walls p hp j hj
  · intro p hp
    rw [hFoot p hp, hNormal p hp]
    exact G.normal_walls p hp
  · intro p hp
    rw [hFoot p hp, hNormal p hp]
    exact G.far p hp
  · intro p hp q hq hne
    rw [hFoot p hp, hFoot q hq]
    exact G.pair hp hq hne
  · intro p hp q hq
    rw [hFoot p hp]
    exact G.physical p hp q hq

theorem CollectorSpatialCatalogue.disjSum
    {ι β κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {left : ι → PeriodicMovieClip M movie} {K : Finset β} {right : β → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {cutoff minimum pad rawBound oldBound guard : ℕ}
    (L : CollectorSpatialCatalogue M movie A I left J obstacle cutoff minimum pad rawBound oldBound guard)
    (R : CollectorSpatialCatalogue M movie A K right J obstacle cutoff minimum pad rawBound oldBound guard)
    (hCross : ∀ p ∈ I, ∀ q ∈ K, (left p).footprint.SeparatedBy (right q).footprint (guard : ℤ)) :
    CollectorSpatialCatalogue M movie A (I.disjSum K) (Sum.elim left right) J obstacle cutoff minimum pad rawBound oldBound guard := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (p | q) hp
    · exact L.nested p (Finset.inl_mem_disjSum.mp hp)
    · exact R.nested q (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | q) hp
    · exact L.normal_positive p (Finset.inl_mem_disjSum.mp hp)
    · exact R.normal_positive q (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | q) hp j hj
    · exact L.short_widths p (Finset.inl_mem_disjSum.mp hp) j hj
    · exact R.short_widths q (Finset.inr_mem_disjSum.mp hp) j hj
  · rintro (p | q) hp j hj
    · exact L.short_walls p (Finset.inl_mem_disjSum.mp hp) j hj
    · exact R.short_walls q (Finset.inr_mem_disjSum.mp hp) j hj
  · rintro (p | q) hp
    · exact L.normal_walls p (Finset.inl_mem_disjSum.mp hp)
    · exact R.normal_walls q (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | q) hp
    · exact L.far p (Finset.inl_mem_disjSum.mp hp)
    · exact R.far q (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | p) hp (q | q) hq hne
    · exact L.pair (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq) (fun h => hne (congrArg Sum.inl h))
    · exact hCross p (Finset.inl_mem_disjSum.mp hp) q (Finset.inr_mem_disjSum.mp hq)
    · exact (hCross q (Finset.inl_mem_disjSum.mp hq) p (Finset.inr_mem_disjSum.mp hp)).symm
    · exact R.pair (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq) (fun h => hne (congrArg Sum.inr h))
  · rintro (p | q) hp j hj
    · exact L.physical p (Finset.inl_mem_disjSum.mp hp) j hj
    · exact R.physical q (Finset.inr_mem_disjSum.mp hp) j hj

end ContinuousRectangleTilings

end

/-! Direct central tiling from a real global parked source catalogue.
The native bounded physical rooms retain their exact restoration patch;
all source spatial facts can be read from actual fixed-parking plans. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped BigOperators Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {cutoff minimum capMinimum a oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
  {kb oldFat oldClear : Fin 3 → ℕ}



theorem ParkedCollectorCenterBudget.tile_center_of_catalogue
    (B : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum a oldBound pad physicalBound rawBound
      physicalCount sourceCount kb oldFat oldClear)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι κ υ : Type} [Fintype υ] {start finish : ℤ}
    (C : LiteralMovieChronology start finish M) (hCount : C.count = 3 * (M : ℕ))
    (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (boxes : υ → HalfOpenLatticeBox 3)
    (catalogue : CollectorSpatialCatalogue M movie A (J.disjSum K) (continuingLaneClip X Y)
      Finset.univ boxes cutoff minimum pad rawBound oldBound B.numerics.sourceGuard)
    (hAmbient : ∀ j, (B.numerics.ambientMinimum : ℤ) ≤ A.upper j - A.lower j)
    (hClock : ∀ k < C.count, B.numerics.movieMinimum ≤ (C.cell k).width)
    (hLeft : ∀ p ∈ J, (X p).arrival = (C.cell (actualCollectorReceive X p)).lower ∧
      (X p).arrivalWidth ≤ (C.cell (actualCollectorReceive X p)).width)
    (hRight : ∀ p ∈ K, (Y p).cut = (C.cell (actualCollectorEmit Y p)).upper ∧
      (Y p).outgoing.width ≤ (C.cell (actualCollectorEmit Y p)).width)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (X p).arrivalWidth ∧ (X p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ K, minimum ≤ (Y p).outgoing.width ∧ (Y p).outgoing.width ≤ oldBound)
    (hPhysicalCount : Fintype.card υ ≤ physicalCount) (hSources : J.card + K.card ≤ sourceCount)
    (hBoxNest : ∀ i, (boxes i).IsNestedIn A)
    (hBoxSize : ∀ i j, (B.spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
      (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ))
    (hBoxWall : ∀ i j,
      ((boxes i).lower j = A.lower j ∨ (B.numerics.sourceGuard : ℤ) ≤ (boxes i).lower j - A.lower j) ∧
      ((boxes i).upper j = A.upper j ∨ (B.numerics.sourceGuard : ℤ) ≤ A.upper j - (boxes i).upper j))
    (hBoxPair : Pairwise fun i j => (boxes i).SeparatedBy (boxes j) (B.numerics.sourceGuard : ℤ))
    (hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells))
    (hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical))
    (hCharge : finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0)
    (hCuts : ∀ p ∈ J, (X p).cut ≤ start) (hArrivals : ∀ p ∈ K, finish ≤ (Y p).arrival)
    (sourceL : ι → Finset (Site 4)) (sourceR : κ → Finset (Site 4))
    (hSource : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) + (∑ p ∈ K, finiteRegionCharge P (sourceR p)) = 0)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (X p).incoming.movieCells = 0)
    (hR : ∀ p ∈ K, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (Y p).outgoing.movieCells = 0) :
    let bridges := (J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells)
    let reserve := bridges.filter (fun u => start ≤ u movie ∧ u movie < finish)
    reserve ⊆ extrudedRegion movie start C.height (A.finsetCells \ physical) ∧
      FiniteRegionTiling P (extrudedRegion movie start C.height (A.finsetCells \ physical) \ reserve) := by
  have G : ParkedCollectorCenterPositions B C A physical J X K Y boxes := {
    hCount := hCount
    hAmbient := hAmbient
    hClock := hClock
    hLeft := hLeft
    hRight := hRight
    hLeftWidth := hLeftWidth
    hRightWidth := hRightWidth
    hPhysicalCount := hPhysicalCount
    hSources := hSources
    hBoxNest := hBoxNest
    hBoxSize := hBoxSize
    hBoxWall := hBoxWall
    hBoxPair := hBoxPair
    hNest := catalogue.nested
    hNormalPositive := catalogue.normal_positive
    hShort := catalogue.short_widths
    hShortWall := catalogue.short_walls
    hOwnWall := catalogue.normal_walls
    hFar := catalogue.far
    hPair := catalogue.pair
    hSourceBox := fun p hp i => catalogue.physical p hp i (Finset.mem_univ i)
    hPhysicalSub := hPhysicalSub
    hPatch := hPatch }
  exact B.tile_center hP hM C A physical J X K Y boxes G hCharge hCuts hArrivals sourceL sourceR hSource hL hR

end ContinuousRectangleTilings

end

/-! Move spatial catalogue readback to the actual original unary source
keys and charged arrival bridges. Only footprint and phase are used, so the
true per-port complementary movie widths and timestamps remain unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem CollectorSpatialCatalogue.pullback
    {ι σ κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {clip : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {cutoff minimum pad rawBound oldBound guard : ℕ}
    (G : CollectorSpatialCatalogue M movie A I clip J obstacle cutoff minimum pad rawBound oldBound guard)
    (K : Finset σ) (key : σ → ι) (hKey : ∀ p ∈ K, key p ∈ I)
    (hInjective : Set.InjOn key (K : Set σ)) :
    CollectorSpatialCatalogue M movie A K (clip ∘ key) J obstacle cutoff minimum pad rawBound oldBound guard := by
  refine ⟨fun p hp => G.nested _ (hKey p hp), fun p hp => G.normal_positive _ (hKey p hp),
    fun p hp j hj => G.short_widths _ (hKey p hp) j hj,
    fun p hp j hj => G.short_walls _ (hKey p hp) j hj,
    fun p hp => G.normal_walls _ (hKey p hp), fun p hp => G.far _ (hKey p hp), ?_,
    fun p hp q hq => G.physical _ (hKey p hp) q hq⟩
  intro p hp q hq hne
  exact G.pair (hKey p hp) (hKey q hq) (fun h => hne (hInjective hp hq h))





end ContinuousRectangleTilings

end

/-! Protecting a real whole held room protects every actual bounded
physical box inside it. The original parked positions are unchanged and
no per-atom late separation is required within one protected room. -/

set_option autoImplicit false
noncomputable section
namespace ContinuousRectangleTilings

theorem CollectorSpatialCatalogue.obstacles_of_nested
    {ι κ β : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {clip : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {cutoff minimum pad rawBound oldBound guard : ℕ}
    (G : CollectorSpatialCatalogue M movie A I clip J obstacle cutoff minimum pad rawBound oldBound guard)
    (K : Finset β) (boxes : β → HalfOpenLatticeBox 3) (owner : β → κ)
    (hOwner : ∀ p ∈ K, owner p ∈ J)
    (hNested : ∀ p ∈ K, (boxes p).IsNestedIn (obstacle (owner p))) :
    CollectorSpatialCatalogue M movie A I clip K boxes cutoff minimum pad rawBound oldBound guard := by
  refine ⟨G.nested, G.normal_positive, G.short_widths, G.short_walls, G.normal_walls, G.far, G.pair, ?_⟩
  intro p hp q hq
  exact ((G.physical p hp (owner q) (hOwner q hq)).symm.mono_endpoints
    (fun j => ⟨(hNested q hq j).1, (hNested q hq j).2.2⟩)).symm

end ContinuousRectangleTilings

end

/-! Read the literal stationary columns of every subwindow of the machine. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

private theorem mem_box_of_slice (Q : HalfOpenLatticeBox 4) (movie : Fin 4) (v : Site 4) :
    v ∈ Q.finsetCells ↔
      (Q.lower movie ≤ v movie ∧ v movie < Q.upper movie) ∧
      Fin.removeNth movie v ∈ (projectedLatticeBox Q movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
  · rintro ⟨h₀, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact h₀
    · exact h k

theorem stationary_machine_columns (W : ScheduledMovieRealization S) (hLen : 0 < length)
    (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0) :
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := S.time.active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 ∧
    ∀ t : ℤ, ∀ H : ℕ, S.time.lo ≤ t → t + (H : ℤ) ≤ S.time.lo + (length : ℤ) →
      W.wrappedPhysical ∩ extrudedRegion movie t H base = extrudedRegion movie t H physical := by
  intro base physical
  have hBounds := S.time.within
  obtain ⟨_, _, hNeutral⟩ := stationaryMovieInterval_exact A I B movie S.time.lo length S.time.active
    S.time.active_subset hLen ⟨by omega, by omega⟩ S.time.active_exact hZero
  refine ⟨hNeutral, ?_⟩
  intro t H ht hH
  ext u
  have hEq : W.rawPhysical ∩ extrudedRegion movie t H base = extrudedRegion movie t H physical := by
    ext v
    simp only [rawPhysical, physical, Finset.mem_biUnion, Finset.mem_inter, mem_extrudedRegion]
    constructor
    · rintro ⟨⟨p, hp, hbox⟩, hl, hu, _⟩
      obtain ⟨hv, hq⟩ := (mem_box_of_slice (B p) movie v).mp hbox
      exact ⟨hl, hu, p, (S.time.active_exact p hp _ (ht.trans hl) (hu.trans_le hH)).mp hv, hq⟩
    · rintro ⟨hl, hu, p, hp, hq⟩
      have hi := S.time.active_subset hp
      have hb : movie.removeNth v ∈ base :=
        (show (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) from
          fun j => hRaw p hi (movie.succAbove j)).finsetCells_subset hq
      exact ⟨⟨p, hi, (mem_box_of_slice (B p) movie v).mpr
        ⟨(S.time.active_exact p hi _ (ht.trans hl) (hu.trans_le hH)).mpr hp, hq⟩⟩, hl, hu, hb⟩
  rw [← hEq, Finset.mem_inter, Finset.mem_inter]
  refine ⟨?_, fun ⟨hR, hS⟩ => ⟨W.raw_subset_wrapped hR, hS⟩⟩
  rintro ⟨hW, hS⟩
  refine ⟨?_, hS⟩
  by_contra hR
  have hOut := W.reserveDifference_subset_outside (Finset.mem_sdiff.mpr ⟨hW, hR⟩)
  obtain ⟨hl, hu, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp hS
  rcases Finset.mem_union.mp hOut with h | h
  · have hp := ((mem_extrudedRegion _ _ _ _ u).mp h).2.1
    have he := S.leftHeight_end
    omega
  · have hp := ((mem_extrudedRegion _ _ _ _ u).mp h).1
    change S.time.lo + (length : ℤ) ≤ u movie at hp
    omega

/-- The original active machine inventory inherits the late transverse
wall and pair clearance, even though the latter was given in four axes. -/
theorem stationary_machine_geometry {g0 B0 G : ℕ}
    (hLen : 0 < length)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) :
    let K := S.time.active
    let base := projectedLatticeBox A movie
    let boxes := fun p => projectedLatticeBox (B p) movie
    (∀ p ∈ K, (boxes p).IsNestedIn base) ∧
    (∀ p ∈ K, ∀ j, (g0 : ℤ) ≤ (boxes p).upper j - (boxes p).lower j ∧
      (boxes p).upper j - (boxes p).lower j ≤ (B0 : ℤ)) ∧
    (∀ p ∈ K, ∀ j, ((boxes p).lower j = base.lower j ∨ (G : ℤ) ≤ (boxes p).lower j - base.lower j) ∧
      ((boxes p).upper j = base.upper j ∨ (G : ℤ) ≤ base.upper j - (boxes p).upper j)) ∧
    ((K : Set ι).Pairwise fun p q => (boxes p).SeparatedBy (boxes q) (G : ℤ)) := by
  intro K base boxes
  have hActive (p : ι) (hp : p ∈ K) :
      (B p).lower movie ≤ S.time.lo ∧ S.time.lo < (B p).upper movie :=
    (S.time.active_exact p (S.time.active_subset hp) S.time.lo le_rfl
      (lt_add_of_pos_right _ (Int.ofNat_lt.mpr hLen))).mpr hp
  refine ⟨fun p hp j => (hGeom p (S.time.active_subset hp)).nested (movie.succAbove j), ?_, ?_, ?_⟩
  · intro p hp j
    let h := hGeom p (S.time.active_subset hp)
    exact ⟨h.minimum_width (movie.succAbove j), h.projected_width_bound (S.time.active_nonrun p hp) j⟩
  · intro p hp j
    have h := (hGeom p (S.time.active_subset hp)).boundary_gaps (movie.succAbove j)
    rw [(kind p).base_gap_of_not_run (S.time.active_nonrun p hp) g0 G j] at h
    exact h
  · intro p hp q hq hn
    obtain ⟨j, hj⟩ := hSep (S.time.active_subset hp) (S.time.active_subset hq) hn
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · have hP := hActive p hp
      have hQ := hActive q hq
      have hG : 0 ≤ (G : ℤ) := Int.natCast_nonneg _
      rcases hj with h | h <;> omega
    · exact ⟨j, hj⟩

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Tile the actual center of a guarded machine. The bounded native
obstacles are the original stationary holes and the machine's unchanged
array footprints. The full-channel reserve is read on the same clock
as the collector, so sources outside that interval disappear there. -/

set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical BigOperators

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
    gap countBound maxWidth expansion a K}
  {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}

/-- The literal fixed native registry consists of actual active holes and
the exact live machine tracks. Its charge and geometry follow from their
original realizations. -/
theorem literal_machine_native_geometry
    (W : ScheduledMovieRealization S)
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) (hLen : 0 < H + middle + H)
    {g0 B0 G sourceWidth exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMachine : GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard)
    (minimum bound count : ℕ) (guard : ℤ) (hGuard : 0 ≤ guard)
    (hRoom : room.IsNestedIn (projectedLatticeBox A movie))
    (hRoomWall : ∀ j, (projectedLatticeBox A movie).lower j + guard ≤ room.lower j ∧
      room.upper j + guard ≤ (projectedLatticeBox A movie).upper j)
    (hRoomPhysical : ∀ p ∈ S.time.active, room.SeparatedBy (projectedLatticeBox (B p) movie) guard)
    (hGuardPhysical : guard ≤ (G : ℤ)) (hGuardTrack : guard ≤ (trackSpace : ℤ))
    (hMinPhysical : minimum ≤ g0) (hMinTrack : minimum ≤ scale)
    (hBoundPhysical : B0 ≤ bound) (hBoundTrack : scale * (M : ℕ) ≤ bound)
    (hCountPhysical : S.time.active.card + trackCount ≤ count) :
    let U := X.parts.middleInput
    let ambient := projectedLatticeBox A movie
    let phys := fun p => projectedLatticeBox (B p) movie
    let raw := (S.time.active.biUnion fun p => (phys p).finsetCells) ∪ U.footprintSupport
    let key := S.time.active.disjSum U.carriers
    let box := Sum.elim phys (fun p => arrayFootprint movie (U.atom p) scale)
    key.card ≤ count ∧
    (key.biUnion fun p => (box p).finsetCells) = raw ∧
    (∀ p ∈ key, (box p).IsNestedIn ambient) ∧
    (∀ p ∈ key, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (bound : ℤ)) ∧
    (∀ p ∈ key, ∀ j, ((box p).lower j = ambient.lower j ∨ guard ≤ (box p).lower j - ambient.lower j) ∧
      ((box p).upper j = ambient.upper j ∨ guard ≤ ambient.upper j - (box p).upper j)) ∧
    ((key : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) guard) ∧
    finiteRegionCharge (deleteAxisPalette P movie) (ambient.finsetCells \ raw) = 0 := by
  intro U ambient phys raw key box
  obtain ⟨hNested, hSizes, hWalls, hPair⟩ := stationary_machine_geometry (S := S) hLen hGeom hSep
  have hTrack : ∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).IsNestedIn room := by
    intro p hp j
    obtain ⟨hl, hu⟩ := (hMachine.2.1 p hp).2 j
    change room.lower j + (trackSpace : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).lower j at hl
    change (arrayFootprint movie (U.atom p) scale).upper j + (trackSpace : ℤ) ≤ room.upper j at hu
    have hspace : (0 : ℤ) ≤ trackSpace := Int.natCast_nonneg _
    have horder : (arrayFootprint movie (U.atom p) scale).lower j ≤
        (arrayFootprint movie (U.atom p) scale).upper j := by
      apply sub_nonneg.mp
      rw [arrayFootprint_width]
      positivity
    exact ⟨by omega, horder, by omega⟩
  obtain ⟨hCard, hUnion, hNest, hSize, hWall, hBoxes, hCharge⟩ :=
    U.nativeColumns_with_unchangedPhysical M hM ambient room S.time.active phys minimum bound count guard
      hMinTrack hBoundTrack hGuard ((Nat.add_le_add_left hMachine.1 _).trans hCountPhysical)
      hRoom hRoomWall hTrack (fun p hp q hq hne => (hMachine.2.2.1 hp hq hne).lower_gap hGuardTrack)
      hNested
      (fun p hp j => ⟨(Int.ofNat_le.mpr hMinPhysical).trans (hSizes p hp j).1,
        (hSizes p hp j).2.trans (Int.ofNat_le.mpr hBoundPhysical)⟩)
      (fun p hp j => ⟨(hWalls p hp j).1.imp_right (hGuardPhysical.trans ·),
        (hWalls p hp j).2.imp_right (hGuardPhysical.trans ·)⟩)
      (fun p hp q hq hne => (hPair hp hq hne).lower_gap hGuardPhysical) hRoomPhysical
  have hNeutral := (W.stationary_machine_columns hLen (fun p hp => (hGeom p hp).nested) hZero).1
  exact ⟨hCard, hUnion, hNest, hSize, hWall, hBoxes, hCharge hNeutral⟩

/-- The collector's stationary complement and clipped bridges are
exactly the restriction of the whole channel world to the center. -/
theorem literal_machine_center_residual
    (W : ScheduledMovieRealization S)
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (hLength : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (bridges firstParts lastParts : Finset (Site 4))
    (hPrefix : ∀ u ∈ firstParts, u movie < T.left.upper)
    (hSuffix : ∀ u ∈ lastParts, T.right.lower ≤ u movie) :
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let held := X.parts.middleInput.footprintSupport
    let world := W.wrappedPhysical ∪ ((firstParts ∪ lastParts) ∪ bridges)
    extrudedRegion movie T.left.upper center (base \ held) \ world =
      extrudedRegion movie T.left.upper C.height (base \ (physical ∪ held)) \
        bridges.filter (fun u => T.left.upper ≤ u movie ∧ u movie < T.right.lower) := by
  intro base physical held world
  have hCenter : C.height = center := by
    have h := C.height_cast
    have hr := T.right_lower
    omega
  have hStart : S.time.lo ≤ T.left.upper := by
    have h := T.left.ordered
    rw [T.left_lower] at h
    exact (le_add_of_nonneg_right (Int.natCast_nonneg H)).trans h
  have hEnd : T.left.upper + (center : ℤ) ≤ S.time.lo + ((H + middle + H : ℕ) : ℤ) := by
    rw [← T.right_lower]
    have h := T.right.ordered
    rw [T.right_upper] at h
    push_cast at h ⊢
    omega
  have hRead := (W.stationary_machine_columns hLength hRaw hZero).2 T.left.upper center hStart hEnd
  change W.wrappedPhysical ∩ extrudedRegion movie T.left.upper center base =
    extrudedRegion movie T.left.upper center physical at hRead
  rw [hCenter]
  ext u
  by_cases ht : T.left.upper ≤ u movie ∧ u movie < T.right.lower
  · have ht' : T.left.upper ≤ u movie ∧ u movie < T.left.upper + (center : ℤ) := by
      simpa only [← T.right_lower] using ht
    have hp : u ∉ firstParts := fun hp => (not_lt_of_ge ht.1 (hPrefix u hp)).elim
    have hs : u ∉ lastParts := fun hs => (not_lt_of_ge (hSuffix u hs) ht.2).elim
    have hc := Finset.ext_iff.mp hRead u
    simp only [Finset.mem_inter, mem_extrudedRegion, ht'.1, ht'.2, true_and] at hc
    simp only [world, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      mem_extrudedRegion, ht'.1, ht'.2, ht.2, true_and, and_true, hp, hs, false_or]
    tauto
  · have ht' : ¬ (T.left.upper ≤ u movie ∧ u movie < T.left.upper + (center : ℤ)) := by
      simpa only [← T.right_lower] using ht
    simp only [Finset.mem_sdiff, mem_extrudedRegion]
    exact ⟨fun h => (ht' ⟨h.1.1, h.1.2.1⟩).elim, fun h => (ht' ⟨h.1.1, h.1.2.1⟩).elim⟩

/-- Apply the checked positive collector to the literal middle of the
realized movie. The native obstacle patch is empty and the projected
charge vanishes after subtracting the actual tiled array footprints. -/
theorem tile_literal_machine_center
    (W : ScheduledMovieRealization S)
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {cutoff minimum capMinimum scale3 oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (budget : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum scale3 oldBound pad
      physicalBound rawBound physicalCount sourceCount kb oldFat oldClear)
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hLen : 0 < H + middle + H)
    {g0 B0 G sourceWidth exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMachine : GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard)
    (hRoom : room.IsNestedIn (projectedLatticeBox A movie))
    (hRoomWall : ∀ j,
      (projectedLatticeBox A movie).lower j + (budget.numerics.sourceGuard : ℤ) ≤ room.lower j ∧
      room.upper j + (budget.numerics.sourceGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j)
    (hRoomPhysical : ∀ p ∈ S.time.active,
      room.SeparatedBy (projectedLatticeBox (B p) movie) (budget.numerics.sourceGuard : ℤ))
    (hGuardPhysical : budget.numerics.sourceGuard ≤ G)
    (hGuardTrack : budget.numerics.sourceGuard ≤ trackSpace)
    (hMinPhysical : budget.spineMinimum ≤ g0) (hMinTrack : budget.spineMinimum ≤ scale)
    (hBoundPhysical : B0 ≤ physicalBound) (hBoundTrack : scale * (M : ℕ) ≤ physicalBound)
    (hCountPhysical : S.time.active.card + trackCount ≤ physicalCount)
    {α β κ : Type}
    (J : Finset α) (F : α → StraightMovieBridge M movie)
    (E : Finset β) (D : β → StraightMovieBridge M movie)
    (Q : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (catalogue : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (J.disjSum E) (continuingLaneClip F D) Q obstacle
      cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hRegPhysical : ∀ p ∈ S.time.active, ∃ q ∈ Q, (projectedLatticeBox (B p) movie).IsNestedIn (obstacle q))
    (hRegTrack : ∀ p ∈ X.parts.middleInput.carriers, ∃ q ∈ Q,
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).IsNestedIn (obstacle q))
    (hAmbient : ∀ j, (budget.numerics.ambientMinimum : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hClock : ∀ k < C.count, budget.numerics.movieMinimum ≤ (C.cell k).width)
    (hCount : C.count = 3 * (M : ℕ)) (hSources : J.card + E.card ≤ sourceCount)
    (hLeft : ∀ p ∈ J, (F p).arrival = (C.cell (actualCollectorReceive F p)).lower ∧
      (F p).arrivalWidth ≤ (C.cell (actualCollectorReceive F p)).width)
    (hRight : ∀ p ∈ E, (D p).cut = (C.cell (actualCollectorEmit D p)).upper ∧
      (D p).outgoing.width ≤ (C.cell (actualCollectorEmit D p)).width)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (F p).arrivalWidth ∧ (F p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ E, minimum ≤ (D p).outgoing.width ∧ (D p).outgoing.width ≤ oldBound)
    (hCuts : ∀ p ∈ J, (F p).cut ≤ T.left.upper) (hArrivals : ∀ p ∈ E, T.right.lower ≤ (D p).arrival)
    (sourceL : α → Finset (Site 4)) (sourceR : β → Finset (Site 4))
    (hSource : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) + (∑ p ∈ E, finiteRegionCharge P (sourceR p)) = 0)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (F p).incoming.movieCells = 0)
    (hR : ∀ p ∈ E, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (D p).outgoing.movieCells = 0)
    (firstParts lastParts : Finset (Site 4))
    (hPrefix : ∀ u ∈ firstParts, u movie < T.left.upper)
    (hSuffix : ∀ u ∈ lastParts, T.right.lower ≤ u movie) :
    let base := (projectedLatticeBox A movie).finsetCells
    let free := base \ X.parts.middleInput.footprintSupport
    let bridges := (J.biUnion fun p => (F p).cells) ∪ (E.biUnion fun p => (D p).cells)
    let world := W.wrappedPhysical ∪ ((firstParts ∪ lastParts) ∪ bridges)
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ world) := by
  intro base free bridges world
  let U := X.parts.middleInput
  let ambient := projectedLatticeBox A movie
  let phys (p : ι) := projectedLatticeBox (B p) movie
  let key := S.time.active.disjSum U.carriers
  let box : ι ⊕ ArrayCarrier P → HalfOpenLatticeBox 3 :=
    Sum.elim phys (fun p => arrayFootprint movie (U.atom p) scale)
  let physical := S.time.active.biUnion (fun p => (phys p).finsetCells)
  let raw := physical ∪ U.footprintSupport
  let g := budget.numerics.sourceGuard
  obtain ⟨hCard, hUnion, hNest, hSize, hWall, hBoxes, hZeroRaw⟩ :=
    W.literal_machine_native_geometry X hM hLen hGeom hSep hZero hMachine
      budget.spineMinimum physicalBound physicalCount (g : ℤ) (Int.natCast_nonneg g)
      hRoom hRoomWall hRoomPhysical (Int.ofNat_le.mpr hGuardPhysical) (Int.ofNat_le.mpr hGuardTrack)
      hMinPhysical hMinTrack hBoundPhysical hBoundTrack hCountPhysical
  let actual (p : ↥key) := box p.val
  have hActual : (Finset.univ.biUnion fun p : ↥key => (actual p).finsetCells) = raw := by
    change (Finset.univ.biUnion fun p : ↥key => (actual p).finsetCells) = physical ∪ U.footprintSupport
    change (Finset.univ.biUnion fun p : ↥key => (actual p).finsetCells) =
      (S.time.active.biUnion fun p => (phys p).finsetCells) ∪ U.footprintSupport
    rw [← hUnion]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp⟩ => ⟨p.val, p.property, hp⟩, fun ⟨p, hp, hu⟩ => ⟨⟨p, hp⟩, hu⟩⟩
  have hOwner (p : ↥key) : ∃ q ∈ Q, (actual p).IsNestedIn (obstacle q) := by
    rcases p with ⟨p | p, hp⟩
    · exact hRegPhysical p (Finset.inl_mem_disjSum.mp hp)
    · exact hRegTrack p (Finset.inr_mem_disjSum.mp hp)
  choose owner hOwnerMem hOwnerNest using hOwner
  have readCatalogue := catalogue.obstacles_of_nested (Finset.univ : Finset ↥key) actual owner
    (fun p _ => hOwnerMem p) (fun p _ => hOwnerNest p)
  have hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun p : ↥key => (actual p).finsetCells) \ raw) := by
    rw [hActual, Finset.sdiff_self]
    exact FiniteRegionTiling.empty _
  have hTiles := (budget.tile_center_of_catalogue hP hM C hCount ambient raw J F E D actual readCatalogue
    hAmbient hClock hLeft hRight hLeftWidth hRightWidth
    (by simpa only [Fintype.card_coe] using hCard) hSources
    (fun p => hNest p.val p.property) (fun p => hSize p.val p.property) (fun p => hWall p.val p.property)
    (fun p q hne => hBoxes p.property q.property (fun h => hne (Subtype.ext h)))
    (hActual.symm ▸ Finset.Subset.refl raw) hPatch hZeroRaw hCuts hArrivals sourceL sourceR hSource hL hR).2
  exact (W.literal_machine_center_residual X T C hLen (fun p hp => (hGeom p hp).nested) hZero
    bridges firstParts lastParts hPrefix hSuffix).symm ▸ hTiles

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Interleave original outside and machine source tags into the literal
left/right collector catalogues. Both the source-charge sum and full bridge
union are exact under this reindexing. No source is copied or dropped. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped BigOperators Classical



theorem collectorMachineShuffle_injective {α β μ ν : Type} :
    Function.Injective (collectorMachineShuffle (α := α) (β := β) (μ := μ) (ν := ν)) := by
  have hInv : Function.LeftInverse
      (collectorMachineShuffle (α := α) (β := μ) (μ := β) (ν := ν))
      (collectorMachineShuffle (α := α) (β := β) (μ := μ) (ν := ν)) := by
    rintro ((a | m) | (b | n)) <;> rfl
  exact hInv.injective

theorem collectorMachineShuffle_mem {α β μ ν : Type}
    (L : Finset α) (R : Finset β) (F : Finset μ) (B : Finset ν)
    (p : (α ⊕ μ) ⊕ (β ⊕ ν)) :
    p ∈ (L.disjSum F).disjSum (R.disjSum B) →
      collectorMachineShuffle p ∈ (L.disjSum R).disjSum (F.disjSum B) := by
  rintro hp
  rcases p with (a | m) | (b | n)
  all_goals simp only [collectorMachineShuffle, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hp ⊢
  all_goals exact hp

theorem CollectorSpatialCatalogue.interleave_machine
    {α β μ ν κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    (L : Finset α) (R : Finset β) (F : Finset μ) (B : Finset ν)
    (outsideLeft : α → PeriodicMovieClip M movie) (outsideRight : β → PeriodicMovieClip M movie)
    (machineLeft : μ → PeriodicMovieClip M movie) (machineRight : ν → PeriodicMovieClip M movie)
    (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3) (cutoff minimum pad rawBound oldBound guard : ℕ)
    (hOutside : CollectorSpatialCatalogue M movie A (L.disjSum R) (Sum.elim outsideLeft outsideRight)
      J obstacle cutoff minimum pad rawBound oldBound guard)
    (hMachine : CollectorSpatialCatalogue M movie A (F.disjSum B) (Sum.elim machineLeft machineRight)
      J obstacle cutoff minimum pad rawBound oldBound guard)
    (hCross : ∀ p ∈ L.disjSum R, ∀ q ∈ F.disjSum B,
      ((Sum.elim outsideLeft outsideRight) p).footprint.SeparatedBy
        ((Sum.elim machineLeft machineRight) q).footprint (guard : ℤ)) :
    CollectorSpatialCatalogue M movie A ((L.disjSum F).disjSum (R.disjSum B))
      (Sum.elim (Sum.elim outsideLeft machineLeft) (Sum.elim outsideRight machineRight))
      J obstacle cutoff minimum pad rawBound oldBound guard := by
  have G := hOutside.disjSum hMachine hCross
  have H := G.pullback ((L.disjSum F).disjSum (R.disjSum B)) collectorMachineShuffle
    (fun p hp => collectorMachineShuffle_mem L R F B p hp)
    (fun _ _ _ _ h => collectorMachineShuffle_injective h)
  apply H.congr_clips
  · rintro ((a | m) | (b | n)) _ <;> rfl
  · rintro ((a | m) | (b | n)) _ <;> rfl

theorem collectorMachineSource_card {α β μ ν : Type}
    (L : Finset α) (R : Finset β) (F : Finset μ) (B : Finset ν) :
    (L.disjSum F).card + (R.disjSum B).card = L.card + R.card + F.card + B.card := by
  simp only [Finset.card_disjSum]
  omega

theorem collectorMachineSource_sum {α β μ ν V : Type} [AddCommMonoid V]
    (L : Finset α) (R : Finset β) (F : Finset μ) (B : Finset ν)
    (outsideLeft : α → V) (outsideRight : β → V) (machineLeft : μ → V) (machineRight : ν → V) :
    (∑ p ∈ L.disjSum F, Sum.elim outsideLeft machineLeft p) +
      (∑ p ∈ R.disjSum B, Sum.elim outsideRight machineRight p) =
    ((∑ p ∈ L, outsideLeft p) + (∑ p ∈ R, outsideRight p)) +
      ((∑ p ∈ F, machineLeft p) + (∑ p ∈ B, machineRight p)) := by
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
  ac_rfl





end ContinuousRectangleTilings

end

/-! The actual machine parking registry contains the previously parked
outside sources. Its proved obstacle clearance supplies every cross guard
when the original machine/outside tags are interleaved. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace ContinuousRectangleTilings

theorem CollectorSpatialCatalogue.interleave_registered_machine
    {α β μ ν κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    (L : Finset α) (R : Finset β) (F : Finset μ) (B : Finset ν)
    (outsideLeft : α → PeriodicMovieClip M movie) (outsideRight : β → PeriodicMovieClip M movie)
    (machineLeft : μ → PeriodicMovieClip M movie) (machineRight : ν → PeriodicMovieClip M movie)
    (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3) (cutoff minimum pad rawBound oldBound guard : ℕ)
    (hOutside : CollectorSpatialCatalogue M movie A (L.disjSum R) (Sum.elim outsideLeft outsideRight)
      J obstacle cutoff minimum pad rawBound oldBound guard)
    (hMachine : CollectorSpatialCatalogue M movie A (F.disjSum B) (Sum.elim machineLeft machineRight)
      (J.disjSum (L.disjSum R))
      (Sum.elim obstacle (fun p => ((Sum.elim outsideLeft outsideRight) p).footprint))
      cutoff minimum pad rawBound oldBound guard) :
    CollectorSpatialCatalogue M movie A ((L.disjSum F).disjSum (R.disjSum B))
      (Sum.elim (Sum.elim outsideLeft machineLeft) (Sum.elim outsideRight machineRight))
      J obstacle cutoff minimum pad rawBound oldBound guard := by
  have machinePhysical : CollectorSpatialCatalogue M movie A (F.disjSum B) (Sum.elim machineLeft machineRight)
      J obstacle cutoff minimum pad rawBound oldBound guard := {
    nested := hMachine.nested
    normal_positive := hMachine.normal_positive
    short_widths := hMachine.short_widths
    short_walls := hMachine.short_walls
    normal_walls := hMachine.normal_walls
    far := hMachine.far
    pair := hMachine.pair
    physical := fun p hp q hq => hMachine.physical p hp (.inl q) (Finset.inl_mem_disjSum.mpr hq) }
  apply CollectorSpatialCatalogue.interleave_machine L R F B outsideLeft outsideRight machineLeft machineRight
    J obstacle cutoff minimum pad rawBound oldBound guard hOutside machinePhysical
  intro p hp q hq
  exact (hMachine.physical q hq (.inr p) (Finset.inr_mem_disjSum.mpr hp)).symm

end ContinuousRectangleTilings

end

/-! Split the cap-only movie's true original charge among its actual
left machine, right cap, and right machine source keys. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped BigOperators Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem trueCharge_eq_sum_originalKeys {face : ℤ} {upper bound : ℕ}
    {forward : Bool} {U : Finset (Site 4)} (S : LiteralMoviePorts M movie face upper bound forward U) :
    finiteRegionCharge P U = ∑ p : Fin S.count, finiteRegionCharge P (S.asPeriodicMovieClip p).movieCells := by
  calc
    _ = finiteRegionCharge P (Finset.univ.biUnion fun p => (S.asPeriodicMovieClip p).movieCells) :=
      (congrArg (finiteRegionCharge P) S.asPeriodicMovieClip_cover).symm
    _ = _ := by
      unfold finiteRegionCharge
      apply Finset.sum_biUnion
      intro p _ q _ hpq
      simpa only [S.asPeriodicMovieClip_cells] using S.disjoint hpq



end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Use the same actual original and parked channels in the center, the
outside stage reserves, and the final literal machine world. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical BigOperators

private theorem channel_unions {α β : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset α) (E : Finset β) (X Y : α → StraightMovieBridge M movie)
    (U V : β → StraightMovieBridge M movie) :
    (J.biUnion fun p => (X p).cells ∪ (Y p).cells) ∪ (E.biUnion fun p => (U p).cells ∪ (V p).cells) =
      ((J.biUnion fun p => (X p).cells) ∪ (E.biUnion fun p => (U p).cells)) ∪
        ((J.biUnion fun p => (Y p).cells) ∪ (E.biUnion fun p => (V p).cells)) := by
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion, exists_or, and_or_left]
  constructor
  · rintro ((hx | hy) | (hu | hv))
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hy)
    · exact Or.inl (Or.inr hu)
    · exact Or.inr (Or.inr hv)
  · rintro ((hx | hu) | (hy | hv))
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hu)
    · exact Or.inl (Or.inr hy)
    · exact Or.inr (Or.inr hv)

/-- The original outside sources and the two actual machine faces supply
the checked center, with the physical registry and original charges kept. -/
theorem tile_registered_literal_machine_center_p2mProof_cd04d25f4e03
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {cutoff minimum capMinimum scale3 oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (budget : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum scale3 oldBound pad
      physicalBound rawBound physicalCount sourceCount kb oldFat oldClear)
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hLen : 0 < H + middle + H)
    {g0 B0 G sourceWidth exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMachine : GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard)
    (hRoom : room.IsNestedIn (projectedLatticeBox A movie))
    (hRoomWall : ∀ j,
      (projectedLatticeBox A movie).lower j + (budget.numerics.sourceGuard : ℤ) ≤ room.lower j ∧
      room.upper j + (budget.numerics.sourceGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j)
    (hRoomPhysical : ∀ p ∈ S.time.active,
      room.SeparatedBy (projectedLatticeBox (B p) movie) (budget.numerics.sourceGuard : ℤ))
    (hGuardPhysical : budget.numerics.sourceGuard ≤ G)
    (hGuardTrack : budget.numerics.sourceGuard ≤ trackSpace)
    (hMinPhysical : budget.spineMinimum ≤ g0) (hMinTrack : budget.spineMinimum ≤ scale)
    (hBoundPhysical : B0 ≤ physicalBound) (hBoundTrack : scale * (M : ℕ) ≤ physicalBound)
    (hCountPhysical : S.time.active.card + trackCount ≤ physicalCount)
    {α β κ : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (sourceL : α → Finset (Site 4)) (sourceR : β → Finset (Site 4))
    {lw rw lb rb : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    (parkedL : Fin Sₗ.count → PeriodicMovieClip M movie) (parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie)
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (Q : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (hOutside : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (J.disjSum E) (continuingLaneClip YL YR) Q obstacle
      cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hRegistered : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      ((Finset.univ : Finset (Fin Sₗ.count)).disjSum (Finset.univ : Finset (Fin Sᵣ.count)))
      (Sum.elim parkedL parkedR) (Q.disjSum (J.disjSum E))
      (Sum.elim obstacle (fun p => (continuingLaneClip YL YR p).footprint))
      cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hRegPhysical : ∀ p ∈ S.time.active, ∃ q ∈ Q, (projectedLatticeBox (B p) movie).IsNestedIn (obstacle q))
    (hRegTrack : ∀ p ∈ X.parts.middleInput.carriers, ∃ q ∈ Q,
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).IsNestedIn (obstacle q))
    (hAmbient : ∀ j, (budget.numerics.ambientMinimum : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hClock : ∀ k < C.count, budget.numerics.movieMinimum ≤ (C.cell k).width)
    (hCount : C.count = 3 * (M : ℕ)) (hSources : J.card + E.card + Sₗ.count + Sᵣ.count ≤ sourceCount)
    (hWidth : minimum + (M : ℕ) ≤ oldBound)
    (hLeft : ∀ p ∈ J, (YL p).cut ≤ T.left.upper ∧
      (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, T.right.lower ≤ (YR p).arrival ∧
      (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (YL p).arrivalWidth ∧ (YL p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ E, minimum ≤ (YR p).outgoing.width ∧ (YR p).outgoing.width ≤ oldBound)
    (hSource : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) + (∑ p ∈ E, finiteRegionCharge P (sourceR p)) +
      finiteRegionCharge P (X.forward ∪ X.backward) = 0)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (YL p).incoming.movieCells = 0)
    (hR : ∀ p ∈ E, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (YR p).outgoing.movieCells = 0)
    (hPrefix : ∀ p ∈ J, ∀ u ∈ (XL p).cells, u movie < T.left.upper)
    (hSuffix : ∀ p ∈ E, ∀ u ∈ (XR p).cells, T.right.lower ≤ u movie) :
    let base := (projectedLatticeBox A movie).finsetCells
    let free := base \ X.parts.middleInput.footprintSupport
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ (W.wrappedPhysical ∪ streams)) := by
  intro base free channelL channelR streams
  let JL := J.disjSum (Finset.univ : Finset (Fin Sₗ.count))
  let JR := E.disjSum (Finset.univ : Finset (Fin Sᵣ.count))
  let left := Sum.elim YL F.bridge
  let right := Sum.elim YR D.bridge
  let first := JL.biUnion (fun p => ((Sum.elim XL F.original) p).cells)
  let last := JR.biUnion (fun p => ((Sum.elim XR D.original) p).cells)
  let sourcesL := Sum.elim sourceL (fun p => (Sₗ.box p).finsetCells)
  let sourcesR := Sum.elim sourceR (fun p => (Sᵣ.box p).finsetCells)
  have hSpatial := CollectorSpatialCatalogue.interleave_registered_machine J E Finset.univ Finset.univ
    (fun p => (YL p).outgoing) (fun p => (YR p).outgoing) parkedL parkedR
    Q obstacle cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard hOutside hRegistered
  have hCatalogue : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (JL.disjSum JR) (continuingLaneClip left right) Q obstacle cutoff minimum pad rawBound oldBound
      budget.numerics.sourceGuard := by
    apply hSpatial.congr_clips
    · rintro ((p | p) | (p | p)) _
      · rfl
      · exact F.footprint p
      · rfl
      · exact D.footprint p
    · rintro ((p | p) | (p | p)) _
      · rfl
      · exact F.normal p
      · rfl
      · exact D.normal p
  have hFaceDisjoint : Disjoint X.forward X.backward := by
    apply Finset.disjoint_left.mpr
    intro u hf hb
    rw [← Sₗ.cover] at hf
    rw [← Sᵣ.cover] at hb
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hb
    have hp' := ((Sₗ.box p).mem_finsetCells_iff u).mp hp movie
    have hq' := ((Sᵣ.box q).mem_finsetCells_iff u).mp hq movie
    have hl : (Sₗ.box p).upper movie = S.time.lo + (H : ℤ) := Sₗ.on_face p
    have hr : (Sᵣ.box q).lower movie = S.time.lo + ((H + middle : ℕ) : ℤ) := Sᵣ.on_face q
    omega
  have hSource' : (∑ p ∈ JL, finiteRegionCharge P (sourcesL p)) +
      (∑ p ∈ JR, finiteRegionCharge P (sourcesR p)) = 0 := by
    have hSumL : (∑ p ∈ JL, finiteRegionCharge P (sourcesL p)) =
        ∑ p ∈ JL, (Sum.elim (fun q => finiteRegionCharge P (sourceL q))
          (fun q => finiteRegionCharge P (Sₗ.box q).finsetCells)) p :=
      Finset.sum_congr rfl (fun p _ => by cases p <;> rfl)
    have hSumR : (∑ p ∈ JR, finiteRegionCharge P (sourcesR p)) =
        ∑ p ∈ JR, (Sum.elim (fun q => finiteRegionCharge P (sourceR q))
          (fun q => finiteRegionCharge P (Sᵣ.box q).finsetCells)) p :=
      Finset.sum_congr rfl (fun p _ => by cases p <;> rfl)
    rw [hSumL, hSumR, collectorMachineSource_sum]
    simp only [← LiteralMoviePorts.asPeriodicMovieClip_cells, ← LiteralMoviePorts.trueCharge_eq_sum_originalKeys]
    rwa [finiteRegionCharge_union _ _ _ hFaceDisjoint] at hSource
  have hStart : ∀ p ∈ JL, (left p).cut ≤ T.left.upper ∧
      (left p).arrival = (C.cell (actualCollectorReceive left p)).lower ∧
      (left p).arrivalWidth ≤ (C.cell (actualCollectorReceive left p)).width := by
    rintro (p | p) hp
    · exact hLeft p (Finset.inl_mem_disjSum.mp hp)
    · exact F.terminalTime p
  have hFinish : ∀ p ∈ JR, T.right.lower ≤ (right p).arrival ∧
      (right p).cut = (C.cell (actualCollectorEmit right p)).upper ∧
      (right p).outgoing.width ≤ (C.cell (actualCollectorEmit right p)).width := by
    rintro (p | p) hp
    · exact hRight p (Finset.inl_mem_disjSum.mp hp)
    · exact D.terminalTime p
  have hLeftWidth' : ∀ p ∈ JL, minimum ≤ (left p).arrivalWidth ∧ (left p).arrivalWidth ≤ oldBound := by
    rintro (p | p) hp
    · exact hLeftWidth p (Finset.inl_mem_disjSum.mp hp)
    · exact ⟨(F.width p).1, (F.width p).2.le.trans hWidth⟩
  have hRightWidth' : ∀ p ∈ JR, minimum ≤ (right p).outgoing.width ∧ (right p).outgoing.width ≤ oldBound := by
    rintro (p | p) hp
    · exact hRightWidth p (Finset.inl_mem_disjSum.mp hp)
    · exact ⟨(D.width p).1, (D.width p).2.le.trans hWidth⟩
  have hL' : ∀ p ∈ JL, finiteRegionCharge P (sourcesL p) + finiteRegionCharge P (left p).incoming.movieCells = 0 := by
    rintro (p | p) hp
    · exact hL p (Finset.inl_mem_disjSum.mp hp)
    · exact F.charge p
  have hR' : ∀ p ∈ JR, finiteRegionCharge P (sourcesR p) + finiteRegionCharge P (right p).outgoing.movieCells = 0 := by
    rintro (p | p) hp
    · exact hR p (Finset.inl_mem_disjSum.mp hp)
    · exact D.charge p
  have hFirst : ∀ u ∈ first, u movie < T.left.upper := by
    intro u hu
    obtain ⟨p | p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    · exact hPrefix p (Finset.inl_mem_disjSum.mp hp) u hu
    · exact F.originalAway p u hu
  have hLast : ∀ u ∈ last, T.right.lower ≤ u movie := by
    intro u hu
    obtain ⟨p | p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    · exact hSuffix p (Finset.inl_mem_disjSum.mp hp) u hu
    · exact D.originalAway p u hu
  have hStreams : streams = (first ∪ last) ∪ ((JL.biUnion fun p => (left p).cells) ∪ (JR.biUnion fun p => (right p).cells)) := by
    change (JL.biUnion channelL) ∪ (JR.biUnion channelR) = _
    have hChannelL : channelL = fun p => ((Sum.elim XL F.original) p).cells ∪ (left p).cells := by
      funext p
      cases p <;> rfl
    have hChannelR : channelR = fun p => ((Sum.elim XR D.original) p).cells ∪ (right p).cells := by
      funext p
      cases p <;> rfl
    rw [hChannelL, hChannelR]
    exact channel_unions JL JR (Sum.elim XL F.original) left (Sum.elim XR D.original) right
  rw [hStreams]
  exact W.tile_literal_machine_center X T C budget hP hM hLen hGeom hSep hZero hMachine hRoom hRoomWall
    hRoomPhysical hGuardPhysical hGuardTrack hMinPhysical hMinTrack hBoundPhysical hBoundTrack hCountPhysical
    JL left JR right Q obstacle hCatalogue hRegPhysical hRegTrack hAmbient hClock hCount
    (by simpa only [JL, JR, collectorMachineSource_card, Finset.card_univ, Fintype.card_fin] using hSources)
    (fun p hp => (hStart p hp).2) (fun p hp => (hFinish p hp).2) hLeftWidth' hRightWidth'
    (fun p hp => (hStart p hp).1) (fun p hp => (hFinish p hp).1) sourcesL sourcesR hSource' hL' hR'
    first last hFirst hLast

end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.tile_registered_literal_machine_center_p2mProof_cd04d25f4e03 := @ContinuousRectangleTilings.ScheduledMovieRealization.tile_registered_literal_machine_center_p2mProof_cd04d25f4e03
