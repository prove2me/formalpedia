-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveAttachedOutwardCap
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T14:03:42.679064+00:00
-- url     : https://prove2.me/submissions/2e63a799-6642-46df-9c20-1c0439be21b3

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
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_65.hex_68.Def_RectangleTilingsActualPreparedCapRooms
import Definitions.hex_16.hex_4d.Def_RectangleTilingsUpperCapLookaheadAcrossGap
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_85.hex_83.Def_RectangleTilingsPreparedNeutralCapGeometry
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_ac.hex_29.Def_RectangleTilingsPreparedNeutralCapPlan
import Definitions.hex_db.hex_4f.Def_RectangleTilingsSelectedCapArrayStock
import Definitions.hex_32.hex_b4.Def_RectangleTilingsPreparedWideCapArrays
import Definitions.hex_bf.hex_23.Def_RectangleTilingsCapNeutralNormalClamp
import Definitions.hex_8f.hex_3e.Def_RectangleTilingsWideNativeCapStock
import Definitions.hex_2a.hex_a1.Def_RectangleTilingsPreparedAttachedCapRoster
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_2d.hex_49.Def_RectangleTilingsCapLookaheadExtent
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_0e.hex_28.Def_RectangleTilingsWideCapBudget
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_5b.hex_e5.Def_RectangleTilingsSpacedCapCatalogueAssembly
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_2e.hex_8d.Def_RectangleTilingsPreparedPositiveOutwardCap
import Definitions.hex_39.hex_e2.Def_RectangleTilingsPreparedCapCatalogue
import Definitions.hex_5d.hex_b1.Def_RectangleTilingsTwoPeriodicCapAnnulus
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_eb.hex_cc.Def_RectangleTilingsCapWideEarlyCutoff
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_14.hex_1b.Def_RectangleTilingsFlexibleLateCapCollar
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Theorems.hex_48.hex_ba.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_exists_of_placed
import Theorems.hex_04.hex_5b.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_positiveOutward_from_spacedCatalogue
import Theorems.hex_f8.hex_4d.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_positiveCapCatalogue_of_roster
import Theorems.hex_de.hex_bb.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_UpperCapLookahead_wideNativeRest_positive_charge
import Theorems.hex_62.hex_f8.Thm_ContinuousRectangleTilings_TwoAxisCondition_positive_twoPeriodicCapBox_at_annulusCutoff_four
import Theorems.hex_6b.hex_97.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_neutralWideCapGeometry
import Theorems.hex_07.hex_74.Thm_ContinuousRectangleTilings_exists_spacedPeriodicEnclosureRoster

/-! Positive array outputs from the actual F/G rectangles of an event. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

theorem periodChargeIdeal_le_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ+) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    rectangleChargeIdeal (periodPalette M) ≤ rectangleChargeIdeal Q := by
  apply Ideal.span_le.mpr
  rintro f ⟨R, hR, rfl⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hR
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change rectangleCharge Q (fun k => (axisBar j M k : ℕ)) = 0
  rw [rectangleCharge_eq_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simpa only [axisBar_same] using hQ.singleAxisCharge_eq_zero j (M : ℕ) hM

theorem finiteRegionCharge_projected_zero_of_period_zero {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ+) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (U : Finset (Site 3)) (h : finiteRegionCharge (periodPalette M) U = 0) :
    finiteRegionCharge Q U = 0 := by
  let p : LaurentRing 3 := ∑ u ∈ U, latticeMonomial u
  have h₁ : p ∈ rectangleChargeIdeal (periodPalette M) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [p, map_sum, finiteRegionCharge] using h
  have h₂ := (Ideal.Quotient.eq_zero_iff_mem).mpr ((periodChargeIdeal_le_three hQ M hM) h₁)
  simpa only [p, map_sum, finiteRegionCharge] using h₂



end ContinuousRectangleTilings.ProjectedArray

end

/-! Join the actual outer cap core to its separate physical collars. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

/-- A disjoint family of enclosure complements and the interior collar
shells together leave exactly the original physical columns. -/
theorem collar_cores_cover_puncture {ι : Type*} (I : Finset ι) (base : Finset (Site 3))
    (outer inner : ι → Finset (Site 3))
    (hInside : ∀ p ∈ I, inner p ⊆ outer p) (hBase : ∀ p ∈ I, outer p ⊆ base)
    (hSep : (I : Set ι).PairwiseDisjoint outer) :
    let core := base \ I.biUnion outer
    let shell (p : ι) := outer p \ inner p
    Disjoint core (I.biUnion shell) ∧
    (I : Set ι).PairwiseDisjoint shell ∧
    core ∪ I.biUnion shell = base \ I.biUnion inner := by
  intro core shell
  refine ⟨?_, fun p hp q hq hn => (hSep hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_sdiff.mp hv).1⟩)
  · ext u
    simp only [core, shell, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro (⟨hb, hO⟩ | ⟨p, hp, hu, hi⟩)
      · exact ⟨hb, fun ⟨p, hp, h⟩ => hO ⟨p, hp, hInside p hp h⟩⟩
      · refine ⟨hBase p hp hu, ?_⟩
        rintro ⟨q, hq, hv⟩
        by_cases h : p = q
        · subst q; exact hi hv
        · exact Finset.disjoint_left.mp (hSep hp hq h) hu (hInside q hq hv)
    · rintro ⟨hb, hI⟩
      by_cases hO : ∃ p ∈ I, u ∈ outer p
      · obtain ⟨p, hp, hu⟩ := hO
        exact Or.inr ⟨p, hp, hu, fun h => hI ⟨p, hp, h⟩⟩
      · exact Or.inl ⟨hb, hO⟩



open ProjectedArray in
/-- Removing the neutral collar shells from a projected-neutral physical
slice leaves the cap core in the same projected charge class. -/
theorem cap_core_projected_zero_of_neutral_collars {Q : Finset (Box 3)} {ι : Type*}
    (hQ : TwoAxisCondition Q) (M : ℕ+) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (base : Finset (Site 3)) (outer inner : ι → Finset (Site 3))
    (hInside : ∀ p ∈ I, inner p ⊆ outer p) (hBase : ∀ p ∈ I, outer p ⊆ base)
    (hSep : (I : Set ι).PairwiseDisjoint outer)
    (hShells : ∀ p ∈ I, finiteRegionCharge (periodPalette M) (outer p \ inner p) = 0)
    (hZero : finiteRegionCharge Q (base \ I.biUnion inner) = 0) :
    finiteRegionCharge Q (base \ I.biUnion outer) = 0 := by
  obtain ⟨hDis, hPair, hCover⟩ := collar_cores_cover_puncture I base outer inner hInside hBase hSep
  have hShell : finiteRegionCharge Q (I.biUnion (fun p => outer p \ inner p)) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hPair]
    apply Finset.sum_eq_zero
    intro p hp
    exact finiteRegionCharge_projected_zero_of_period_zero hQ M hM _ (hShells p hp)
  rw [← hCover, finiteRegionCharge_union _ _ _ hDis, hShell, add_zero] at hZero
  exact hZero

end ContinuousRectangleTilings

end

/-! Actual projected geometry of cap-attached scheduled run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

theorem ProjectedRodExterior.nonspanning_two_of_short_sides
    (ambient inner : HalfOpenLatticeBox 3) (normal : Fin 3) (bound : ℤ)
    (hNest : inner.IsNestedIn ambient)
    (hShort : ∀ j ≠ normal, inner.upper j - inner.lower j ≤ bound)
    (hAmbient : ∀ j, bound < ambient.upper j - ambient.lower j) :
    ProjectedRodExterior.NonspanningTwo ambient inner := by
  have hGap (j : Fin 3) (hj : j ≠ normal) :
      ambient.lower j < inner.lower j ∨ inner.upper j < ambient.upper j := by
    have hn := hNest j
    have hs := hShort j hj
    have ha := hAmbient j
    omega
  refine ⟨normal.succAbove (0 : Fin 2), normal.succAbove (1 : Fin 2), ?_,
    hGap _ (Fin.succAbove_ne _ _), hGap _ (Fin.succAbove_ne _ _)⟩
  intro he
  have hh : (0 : Fin 2) = 1 := Fin.succAbove_right_injective he
  cases hh



namespace ScheduledRunReserve

variable {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {bottom top expansion : ℕ} {band : EventInterval}







end ScheduledRunReserve

end ContinuousRectangleTilings

end

/-! Every raw physical footprint meeting a scheduled short band is
separated in actual base space, including its admissible one-axis runs. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings











theorem physicalMovieBandInventory_projected_separation {ι : Type*}
    (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval)
    (G : ℤ) (hWidth : band.upper - band.lower ≤ G)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) G) :
    (physicalMovieBandInventory I B movie band : Set ι).Pairwise
      fun p q => (projectedLatticeBox (B p) movie).SeparatedBy (projectedLatticeBox (B q) movie) G := by
  intro p hp q hq hpq
  obtain ⟨hIp, z, hz, hzp⟩ := (mem_physicalMovieBandInventory I B movie band p).mp hp
  obtain ⟨hIq, t, ht, htq⟩ := (mem_physicalMovieBandInventory I B movie band q).mp hq
  exact (hSep hIp hIq hpq).projected_of_shortMovieBand movie band.lower band.upper z t hWidth
    ⟨hz.1, hz.2, hzp.1, hzp.2⟩ ⟨ht.1, ht.2, htq.1, htq.2⟩



end ContinuousRectangleTilings

end

/-! The cap and its adjacent event band share the same transverse
separation of the original physical boxes. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings



theorem mem_attachedMovieBand_of_band {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ) (band : EventInterval)
    {p : ι} (hp : p ∈ physicalMovieBandInventory I B movie band) :
    p ∈ physicalMovieBandInventory I B movie (attachedMovieBand A movie bottom top band) := by
  obtain ⟨hI, z, hBand, hP⟩ := (mem_physicalMovieBandInventory I B movie band p).mp hp
  apply (mem_physicalMovieBandInventory I B movie _ p).mpr
  refine ⟨hI, z, ⟨?_, ?_⟩, hP⟩
  · change runBandLower A movie bottom band ≤ z
    unfold runBandLower
    have hB := Int.natCast_nonneg bottom
    split <;> omega
  · change z < runBandUpper A movie top band
    unfold runBandUpper
    have hT := Int.natCast_nonneg top
    split <;> omega

theorem mem_attachedMovieBand_of_cap {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ) (band : EventInterval)
    (upper : Bool) (hBottom : 0 < bottom) (hTop : 0 < top)
    (hAt : if upper then band.upper = A.upper movie - (top : ℤ)
      else band.lower = A.lower movie + (bottom : ℤ))
    {p : ι} (hp : p ∈ physicalCapInventory I A B movie upper)
    (hPos : (B p).lower movie < (B p).upper movie) :
    p ∈ physicalMovieBandInventory I B movie (attachedMovieBand A movie bottom top band) := by
  obtain ⟨hI, hTouch⟩ := (mem_physicalCapInventory I A B movie upper p).mp hp
  have hb : (0 : ℤ) < bottom := by exact_mod_cast hBottom
  have ht : (0 : ℤ) < top := by exact_mod_cast hTop
  have hOrder := band.ordered
  apply (mem_physicalMovieBandInventory I B movie _ p).mpr
  refine ⟨hI, ?_⟩
  cases upper
  · change band.lower = A.lower movie + (bottom : ℤ) at hAt
    change (B p).lower movie = A.lower movie at hTouch
    refine ⟨A.lower movie, ⟨?_, ?_⟩, by omega, by omega⟩
    · change runBandLower A movie bottom band ≤ A.lower movie
      simp [runBandLower, hAt]
    · change A.lower movie < runBandUpper A movie top band
      unfold runBandUpper
      split <;> omega
  · change band.upper = A.upper movie - (top : ℤ) at hAt
    change (B p).upper movie = A.upper movie at hTouch
    refine ⟨A.upper movie - 1, ⟨?_, ?_⟩, by omega, by omega⟩
    · change runBandLower A movie bottom band ≤ A.upper movie - 1
      unfold runBandLower
      split <;> omega
    · change A.upper movie - 1 < runBandUpper A movie top band
      simp [runBandUpper, hAt]







end ContinuousRectangleTilings

/-! Extending the final event's cap lookahead across a short stationary
gap does not add any absent physical owner. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)





theorem upperCapReachBand_width (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hNear : A.upper movie - (top : ℤ) - (S.recodingHeight : ℤ) < (S.band C).upper) :
    (S.upperCapReachBand C hC).width ≤ maxWidth + S.recodingHeight := by
  have hb := (S.band C).width_cast
  have hMax : ((S.band C).width : ℤ) ≤ maxWidth := Int.ofNat_le.mpr (S.band_bounds C hC).2.2.2
  apply Int.ofNat_le.mp
  rw [(S.upperCapReachBand C hC).width_cast]
  change A.upper movie - (top : ℤ) - (S.band C).lower ≤ (((maxWidth + S.recodingHeight : ℕ) : ℤ))
  push_cast
  omega



end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! The actual upper cap uses either a standalone inward collar or
the collector-facing collar of the unique last event core. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)



end ScheduledDirectionalMovie

namespace UpperCapRecodingWindow



variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}



theorem crossing_eq_reachBand (R : UpperCapRecodingWindow S)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hDir : S.towardCollector C = false) (hWindow : R.window = S.recodingInterval C) :
    R.crossing = S.upperCapReachBand C hC := by
  apply EventInterval.ext
  · change R.window.upper = (S.band C).lower
    rw [hWindow]
    simp only [ScheduledDirectionalMovie.recodingInterval, hDir, EventInterval.recodingWindow,
      Bool.false_eq_true, if_false]
  · rfl

theorem crossing_width_le (R : UpperCapRecodingWindow S) : R.crossing.width ≤ maxWidth + S.recodingHeight := by
  rcases R.location with ⟨hFinish, _⟩ | ⟨C, hC, hNear, hDir, hWindow, _⟩
  · have hZero : R.crossing.width = 0 := by
      apply Int.ofNat_inj.mp
      rw [R.crossing.width_cast]
      change A.upper movie - (top : ℤ) - R.window.upper = (0 : ℤ)
      rw [hFinish, sub_self]
    rw [hZero]
    exact Nat.zero_le _
  · rw [R.crossing_eq_reachBand C hC hDir hWindow]
    exact S.upperCapReachBand_width C hC hNear



end UpperCapRecodingWindow
end ContinuousRectangleTilings

end

/-! The actual machine dimensions determine the late room and bank
thresholds. The width-first scheduler can choose an ambient box only
after those thresholds have been computed. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualOutsideRoomFloors







end ActualOutsideRoomFloors



namespace ActualMachineGridBankScalars



/-- The lane interior uses the local parking gap. The larger projected
exterior separation affects placement of the boxes, and may be chosen
after their transverse widths. -/
theorem choose_lane_width (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    B.slack = max F.bankSlack F.laneGap ∧
      B.bankSide = (bankMesh : ℕ) *
        (max F.laneSide (E.rawBound + (M : ℕ) + 2 * max F.bankSlack F.laneGap) + 1) :=
  ⟨rfl, rfl⟩









end ActualMachineGridBankScalars



end ContinuousRectangleTilings

end

/-! Select the actual cap atoms in the prescribed shared room before
choosing their outer lattice enclosures. The number and scale of the
literal arrays both precede the late outlet separation. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical





theorem selectActualCapArrayStock
    {P : Finset (Box 4)} (M : ℕ+) (movie : Fin 4)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) (capCount : ℕ)
    {ι : Type} (B : HalfOpenLatticeBox 3) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 3)
    (hCount : I.card ≤ capCount) (hNest : ∀ p ∈ I, (hole p).IsNestedIn B)
    (hApart : (I : Set ι).PairwiseDisjoint fun p => (hole p).finsetCells)
    (scale height gap : ℕ) (hScale : 0 < scale) (hPhase : Nat.ModEq (M : ℕ) scale 1)
    (room : HalfOpenLatticeBox 3) :
    let core := B.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)
    let bound := capArraySelectionBound M movie hM capCount
    finiteRegionCharge (deleteAxisPalette P movie) core = 0 →
    (∀ j, (footprintPackingWidth (M : ℕ) scale gap bound : ℤ) ≤ room.upper j - room.lower j) →
    room.finsetCells ⊆ core →
    Nonempty (SelectedCapArrayStock (P := P) M movie scale height gap bound room core) := by
  intro core bound hZero hRoom hInside
  let select := exists_uniform_outerCapArrays_diagonal_in_room.{0} M movie hM capCount
  obtain ⟨n, hn, A, hHeight, hInset, hOrder, hCharge⟩ := select.choose_spec
    B I hole hCount hNest hApart hZero scale gap height room hPhase hRoom hInside
  let boxes (p : Fin n) := arrayFootprint movie (A p) scale
  have hPair : Pairwise fun p q : Fin n => (boxes p).SeparatedBy (boxes q) (gap : ℤ) := by
    intro p q hne
    have hne' : p.val ≠ q.val := fun he => hne (Fin.ext he)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ⟨0, Or.inl (hOrder p q h 0)⟩
    · exact ⟨0, Or.inr (hOrder q p h 0)⟩
  obtain ⟨U, hCard, hTo, _, _, hFrom⟩ := ArrayBoundary.exists_of_placed Finset.univ A hScale
    (fun _ _ _ _ hpq => (hPair hpq).disjoint_finsetCells (Int.natCast_nonneg _))
  have hRead : (Finset.univ.biUnion fun p => (boxes p).finsetCells) = U.footprintSupport := by
    ext x
    simp only [ArrayBoundary.footprintSupport, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨hp, he⟩ := hTo q (Finset.mem_univ q)
      exact ⟨((A q).tile, (A q).anchor), hp, by rw [he]; exact hq⟩
    · rintro ⟨p, hp, hx⟩
      obtain ⟨q, _, he⟩ := hFrom p hp
      exact ⟨q, by rw [he] at hx; exact hx⟩
  have hSub : U.footprintSupport ⊆ core := by
    rw [← hRead]
    apply Finset.biUnion_subset.mpr
    intro p _ x hx
    apply hInside
    apply (room.mem_finsetCells_iff x).mpr
    intro j
    have hm := hInset p j
    have hs := ((boxes p).mem_finsetCells_iff x).mp hx j
    change room.lower j + (gap : ℤ) ≤ (boxes p).lower j ∧ (boxes p).upper j + (gap : ℤ) ≤ room.upper j at hm
    have hg := Int.natCast_nonneg gap
    omega
  have hRest : finiteRegionCharge (periodPalette M) (core \ U.footprintSupport) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, ← hRead]
    exact sub_eq_zero.mpr hCharge.symm
  refine ⟨⟨n, hn, A, U, fun q => hTo q (Finset.mem_univ _), ?_, ?_, ?_, hInset, hOrder, hRead, hSub, hRest⟩⟩
  · intro p hp
    obtain ⟨q, _, he⟩ := hFrom p hp
    exact ⟨q, he⟩
  · exact hCard.trans_le (by simpa only [Finset.card_univ, Fintype.card_fin] using hn)
  · intro p hp
    obtain ⟨q, _, he⟩ := hFrom p hp
    exact (congrArg Atom.height he).trans (hHeight q)


namespace SelectedCapArrayStock

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {scale height gap countBound : ℕ} {room : HalfOpenLatticeBox 3} {core : Finset (Site 3)}
  (X : SelectedCapArrayStock (P := P) M movie scale height gap countBound room core)







end SelectedCapArrayStock

end ContinuousRectangleTilings.ProjectedArray

end

/-! Select the literal upper-cap inventory in its actual endpoint room
with the wider guards, before any of the cap outlets are placed. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000

noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)



theorem exists_wideCapArrays : Nonempty V.WideCapArrays := by
  let room := V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)
  let base := projectedLatticeBox A movie
  have hCount : W.upperCapOwners.card ≤ 2 * K + 3 + (M : ℕ) := by
    have hc := V.nativeCap.card_le.trans V.card_le
    omega
  have hGap : (0 : ℤ) ≤ 6 * (L.D.capCoarse : ℤ) + 1 := by positivity
  have hApart : (W.upperCapOwners : Set (ι ⊕ ι)).PairwiseDisjoint (fun p => (V.nativeCap.footprint p).finsetCells) := by
    intro p hp q hq hn
    have h := V.nativeCap.chart.separated hp hq hn
    have hD := h.disjoint_finsetCells hGap
    exact hD.mono (V.nativeCap.chart.inner p hp).finsetCells_subset (V.nativeCap.chart.inner q hq).finsetCells_subset
  have hNested (p : ι ⊕ ι) (hp : p ∈ W.upperCapOwners) :
      (V.nativeCap.footprint p).IsNestedIn base := by
    intro j
    have ho := V.nativeCap.chart.nested p hp j
    have hi := V.nativeCap.chart.inner p hp j
    exact ⟨ho.1.trans hi.1, hi.2.1, hi.2.2.trans ho.2.2⟩
  apply selectActualCapArrayStock M movie U.palette_period (2 * K + 3 + (M : ℕ)) base W.upperCapOwners
    V.nativeCap.footprint hCount hNested hApart U.scale top L.wideCap.arrayGap U.scale_pos U.scale_period room
  · exact V.nativeCap.neutral
  · intro j
    rw [V.grid.roomWidth]
    exact Int.ofNat_le.mpr ((footprintPackingWidth_mono _ _ _ L.cap_array_budget).trans L.cap_array_room)
  · intro x hx
    have hm := (V.grid.roomNested _).finsetCells_subset hx
    refine Finset.mem_sdiff.mpr ⟨V.grid.nested.finsetCells_subset hm, ?_⟩
    rintro h
    obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.mp h
    have ho := W.upperCapOwners_mem p hp
    have hi := ((mem_physicalCapInventory I A B movie true (Sum.elim id id p)).mp ho).1
    rw [V.nativeCap.owner_exact p hp] at hpx
    have hDis := (V.grid.originalAvoid (Sum.elim id id p) hi).disjoint_finsetCells
      (Int.natCast_nonneg _)
    exact Finset.disjoint_left.mp hDis hm hpx

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

/-! A stationary neutral long box may have an early-size normal gap to
an ambient wall. Fill that gap to the literal wall before the common
late roster. The two periodic transverse lengths stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace ContinuousRectangleTilings

namespace HalfOpenLatticeBox



theorem capNeutralNormalClamp_transverse (B X : HalfOpenLatticeBox 3) (normal j : Fin 3) (reach : ℕ)
    (h : j ≠ normal) : (B.capNeutralNormalClamp X normal reach).lower j = X.lower j ∧
      (B.capNeutralNormalClamp X normal reach).upper j = X.upper j := by
  simp [capNeutralNormalClamp, h]

theorem capNeutralNormalClamp_nested {B X : HalfOpenLatticeBox 3} (h : X.IsNestedIn B)
    (normal : Fin 3) (reach : ℕ) : X.IsNestedIn (B.capNeutralNormalClamp X normal reach) ∧
      (B.capNeutralNormalClamp X normal reach).IsNestedIn B := by
  constructor <;> intro j <;> have hn := h j <;> simp only [capNeutralNormalClamp] <;>
    split <;> split <;> omega

theorem capNeutralNormalClamp_normal (B X : HalfOpenLatticeBox 3) (normal : Fin 3) (reach : ℕ) :
    let F := B.capNeutralNormalClamp X normal reach
    (F.lower normal = B.lower normal ∨ (reach : ℤ) ≤ F.lower normal - B.lower normal) ∧
      (F.upper normal = B.upper normal ∨ (reach : ℤ) ≤ B.upper normal - F.upper normal) := by
  dsimp only [capNeutralNormalClamp]
  constructor <;> split
  · exact Or.inl rfl
  · exact Or.inr (by omega)
  · exact Or.inl rfl
  · exact Or.inr (by omega)



theorem capNeutralNormalClamp_separation_growth (B X F : HalfOpenLatticeBox 3)
    (normal : Fin 3) (reach : ℕ)
    (hLow : ∀ j, (B.capNeutralNormalClamp X normal reach).lower j = B.lower j → F.lower j = B.lower j)
    (hHigh : ∀ j, (B.capNeutralNormalClamp X normal reach).upper j = B.upper j → F.upper j = B.upper j)
    (hGrow : ∀ j, let G := B.capNeutralNormalClamp X normal reach
      G.lower j - F.lower j ≤ (reach : ℤ) ∧ F.upper j - G.upper j ≤ (reach : ℤ)) :
    ∀ j, X.lower j - F.lower j ≤ (reach : ℤ) ∧ F.upper j - X.upper j ≤ (reach : ℤ) := by
  intro j
  have hs := hGrow j
  constructor
  · by_cases hc : j = normal ∧ X.lower j - B.lower j < (reach : ℤ)
    · rw [hLow j (by simp only [capNeutralNormalClamp, if_pos hc])]
      exact hc.2.le
    · simpa only [capNeutralNormalClamp, if_neg hc] using hs.1
  · by_cases hc : j = normal ∧ B.upper j - X.upper j < (reach : ℤ)
    · rw [hHigh j (by simp only [capNeutralNormalClamp, if_pos hc])]
      exact hc.2.le
    · simpa only [capNeutralNormalClamp, if_neg hc] using hs.2

end HalfOpenLatticeBox

end ContinuousRectangleTilings

end

/-! The wide roof reserves the original active columns and the complete
lookahead of absent owners. Regular lookahead prisms are neutral, and an
absent run can use its actual periodic wrapper before late expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  (Y : UpperCapLookahead X T regularGuard lookWidth lookReach)















theorem wideNativeKeys_card : Y.wideNativeKeys.card ≤ I.card := Finset.card_le_card Y.wideNativeKeys_subset

theorem wideNativeOriginal_nested {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (p : ι) (hp : p ∈ Y.wideNativeKeys) :
    (projectedLatticeBox (B p) movie).IsNestedIn (Y.wideNativeBase p) ∧
      (Y.wideNativeBase p).IsNestedIn (projectedLatticeBox A movie) := by
  let hI := Y.wideNativeKeys_subset hp
  have hPhysical : (B p).IsNestedIn (W.physicalBox p) :=
    W.original_nested_physicalBox p (fun j => ((geom p hI).nested j).2.1)
  unfold wideNativeBase
  split_ifs with hc
  · refine ⟨?_, (Y.extent p hc.1).nested⟩
    intro j
    have hp := hPhysical (movie.succAbove j)
    have he := Y.contains_physical p hc.1 j
    have hu := (Y.extent p hc.1).contains j
    exact ⟨hu.1.trans (he.1.trans hp.1), hp.2.1, hp.2.2.trans (he.2.2.trans hu.2.2)⟩
  · exact ⟨fun j => hPhysical (movie.succAbove j),
      fun j => W.physicalBox_nested (fun q hq => (geom q hq).nested) p hI (movie.succAbove j)⟩

theorem wideNativeBase_growth {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (p : ι) (hp : p ∈ Y.wideNativeKeys) (j : Fin 3) :
    let F := projectedLatticeBox (B p) movie
    let Z := Y.wideNativeBase p
    F.lower j - Z.lower j ≤ (max W.expansion lookReach : ℕ) ∧
      Z.upper j - F.upper j ≤ (max W.expansion lookReach : ℕ) := by
  dsimp only [wideNativeBase]
  split_ifs with hc
  · exact ⟨(Y.extent p hc.1).growth j |>.1.trans (Int.ofNat_le.mpr (le_max_right _ _)),
      (Y.extent p hc.1).growth j |>.2.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩
  · cases h : (kind p).isBaseRun
    · rw [W.physicalBox_eq_native p h]
      constructor <;> omega
    · let r : PhysicalRunIndex I kind := ⟨p, Y.wideNativeKeys_subset hp, h⟩
      rw [W.physicalBox_eq_run r]
      have he := (W.runFootprint r).geometry.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
      exact ⟨he.1.trans (Int.ofNat_le.mpr (le_max_left _ _)), he.2.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩

theorem wideNativeActive_exact (p : ι) (hp : p ∈ Y.wideActive) :
    Y.wideNativeBase p = projectedLatticeBox (W.physicalBox p) movie := by
  have hn : p ∉ Y.wideCross := fun he => ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp he).2 hp
  simp [wideNativeBase, hn]

theorem wideNativeBase_pair {minimum bound clearance reserve : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hMinimum : 0 < minimum) (hBottom : 0 < bottom) (hTop : 0 < top)
    (hBand : ((T.crossing.width + bottom + top : ℕ) : ℤ) ≤ (clearance : ℤ))
    (hGap : reserve + 2 * max W.expansion lookReach ≤ clearance)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) :
    (Y.wideNativeKeys : Set ι).Pairwise fun p q => (Y.wideNativeBase p).SeparatedBy (Y.wideNativeBase q) (reserve : ℤ) := by
  let V := attachedMovieBand A movie bottom top T.crossing
  have hpick (p : ι) (hp : p ∈ Y.wideNativeKeys) : p ∈ physicalMovieBandInventory I B movie V := by
    rcases Finset.mem_union.mp hp with ha | hl
    · exact mem_attachedMovieBand_of_cap I A B movie bottom top T.crossing true hBottom hTop rfl ha
        (sub_pos.mp ((Int.ofNat_lt.mpr hMinimum).trans_le ((geom p (Y.wideNativeKeys_subset hp)).minimum_width movie)))
    · exact mem_attachedMovieBand_of_band I A B movie bottom top T.crossing
        ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp hl).1
  have hWidth : V.upper - V.lower ≤ (clearance : ℤ) :=
    (runBand_width A movie bottom top T.crossing).trans hBand
  intro p hp q hq hne
  have h := physicalMovieBandInventory_projected_separation I B movie V clearance hWidth hSep
    (hpick p hp) (hpick q hq) hne
  have hGap' : (reserve : ℤ) + (max W.expansion lookReach : ℕ) + (max W.expansion lookReach : ℕ) ≤ clearance := by
    exact_mod_cast (show reserve + max W.expansion lookReach + max W.expansion lookReach ≤ clearance by omega)
  exact (h.lower_gap hGap').expanded_both (Y.wideNativeBase_growth geom p hp) (Y.wideNativeBase_growth geom q hq)

theorem wideNativeBase_run {p : ι} (hp : p ∈ Y.wideNativeKeys) (h : (kind p).isBaseRun = true) :
    Y.wideNativeBase p = projectedLatticeBox (W.runFootprint ⟨p, Y.wideNativeKeys_subset hp, h⟩).reserve movie := by
  have hne : (kind p).isBaseRun ≠ false := by rw [h]; decide
  rw [wideNativeBase, if_neg (fun hs => hne hs.2), W.physicalBox_eq_run ⟨p, Y.wideNativeKeys_subset hp, h⟩]
  rfl

theorem wideNativeBase_growth_physical (p : ι) (j : Fin 3) :
    let F := projectedLatticeBox (W.physicalBox p) movie
    let Z := Y.wideNativeBase p
    F.lower j - Z.lower j ≤ (lookReach : ℤ) ∧ Z.upper j - F.upper j ≤ (lookReach : ℤ) := by
  dsimp only [wideNativeBase]
  split_ifs with he
  · rw [W.physicalBox_eq_native p he.2]
    exact (Y.extent p he.1).growth j
  · constructor <;> omega

theorem wideNativeBase_regular_short {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (p : ι) (hp : p ∈ Y.wideNativeKeys) (h : (kind p).isBaseRun = false) (j : Fin 3) :
    (Y.wideNativeBase p).upper j - (Y.wideNativeBase p).lower j ≤ (bound : ℤ) + 2 * (lookReach : ℤ) := by
  have hSide := (geom p (Y.wideNativeKeys_subset hp)).side_condition
  have hShort : (B p).upper (movie.succAbove j) - (B p).lower (movie.succAbove j) ≤ (bound : ℤ) := by
    cases h' : kind p with
    | bounded => rw [h'] at hSide; exact hSide _
    | movieLong => rw [h'] at hSide; exact hSide _ (Fin.succAbove_ne _ _)
    | baseRun axis hAxis => simp [h', DirectionalHoleKind.isBaseRun] at h
  have hg := Y.wideNativeBase_growth_physical p j
  dsimp only at hg
  rw [W.physicalBox_eq_native p h] at hg
  change (B p).lower (movie.succAbove j) - (Y.wideNativeBase p).lower j ≤ _ ∧
    (Y.wideNativeBase p).upper j - (B p).upper (movie.succAbove j) ≤ _ at hg
  omega

theorem wideNativeOuter_nonspanning {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach : ℕ) (p : ι) (hp : p ∈ Y.wideNativeKeys) (E : HalfOpenLatticeBox 3)
    (hNest : E.IsNestedIn (projectedLatticeBox A movie))
    (hGrow : ∀ j, (Y.wideNativeBase p).lower j - E.lower j ≤ (reach : ℤ) ∧
      E.upper j - (Y.wideNativeBase p).upper j ≤ (reach : ℤ))
    (hAmbient : ∀ j, (bound : ℤ) + (W.expansion : ℤ) + 2 * (lookReach : ℤ) + 2 * (reach : ℤ) <
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) :
    ProjectedRodExterior.NonspanningTwo (projectedLatticeBox A movie) E := by
  have hShort : ∃ normal : Fin 3, ∀ j ≠ normal,
      (Y.wideNativeBase p).upper j - (Y.wideNativeBase p).lower j ≤ (bound : ℤ) + (W.expansion : ℤ) + 2 * (lookReach : ℤ) := by
    cases h : (kind p).isBaseRun
    · refine ⟨0, fun j _ => ?_⟩
      have hh := Y.wideNativeBase_regular_short geom p hp h j
      omega
    · let r : PhysicalRunIndex I kind := ⟨p, Y.wideNativeKeys_subset hp, h⟩
      obtain ⟨n, hn⟩ := Fin.exists_succAbove_eq (physicalRunAxis r).property
      refine ⟨n, fun j hj => ?_⟩
      have hh := (W.runFootprint r).geometry.transverse_width (movie.succAbove j) (Fin.succAbove_ne _ _)
        (fun he => hj (Fin.succAbove_right_injective (he.trans hn.symm)))
      rw [Y.wideNativeBase_run hp h]
      change (W.runFootprint r).reserve.upper (movie.succAbove j) - (W.runFootprint r).reserve.lower (movie.succAbove j) ≤ _
      omega
  obtain ⟨normal, hNormal⟩ := hShort
  apply ProjectedRodExterior.nonspanning_two_of_short_sides _ E normal
    ((bound : ℤ) + (W.expansion : ℤ) + 2 * (lookReach : ℤ) + 2 * (reach : ℤ)) hNest _ hAmbient
  intro j hj
  have hh := hNormal j hj
  have hg := hGrow j
  omega

theorem wideNativeInner_nested {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach : ℕ) (p : ι) (hp : p ∈ Y.wideNativeKeys) :
    (Y.wideNativeBase p).IsNestedIn (Y.wideNativeInner reach p) ∧
      (Y.wideNativeInner reach p).IsNestedIn (projectedLatticeBox A movie) := by
  have hn := (Y.wideNativeOriginal_nested geom p hp).2
  cases h : kind p with
  | baseRun ax hax =>
    simpa only [wideNativeInner, h] using HalfOpenLatticeBox.capNeutralNormalClamp_nested hn
      (Classical.choose (Fin.exists_succAbove_eq hax)) reach
  | bounded | movieLong =>
    simpa only [wideNativeInner, h] using And.intro
      (show (Y.wideNativeBase p).IsNestedIn (Y.wideNativeBase p) from fun j => ⟨le_rfl, (hn j).2.1, le_rfl⟩) hn

theorem wideNativeInner_fat {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach : ℕ) (p : ι) (hp : p ∈ Y.wideNativeKeys) (j : Fin 3) :
    (minimum : ℤ) ≤ (Y.wideNativeInner reach p).upper j - (Y.wideNativeInner reach p).lower j := by
  have hraw := (geom p (Y.wideNativeKeys_subset hp)).minimum_width (movie.succAbove j)
  change (minimum : ℤ) ≤ (projectedLatticeBox (B p) movie).upper j - (projectedLatticeBox (B p) movie).lower j at hraw
  have ha := (Y.wideNativeOriginal_nested geom p hp).1 j
  have hb := (Y.wideNativeInner_nested geom reach p hp).1 j
  omega

theorem wideNativeInner_walls {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach : ℕ) (hClear : reach + max W.expansion lookReach ≤ clearance)
    (p : ι) (hp : p ∈ Y.wideNativeKeys) (j : Fin 3) :
    let Z := Y.wideNativeInner reach p
    let F := projectedLatticeBox A movie
    (Z.lower j = F.lower j ∨ (reach : ℤ) ≤ Z.lower j - F.lower j) ∧
      (Z.upper j = F.upper j ∨ (reach : ℤ) ≤ F.upper j - Z.upper j) := by
  let F := projectedLatticeBox A movie
  let R := projectedLatticeBox (B p) movie
  let Z := Y.wideNativeBase p
  have hRegular (h : (kind p).requiredGap minimum clearance (movie.succAbove j) = clearance) :
      (Z.lower j = F.lower j ∨ (reach : ℤ) ≤ Z.lower j - F.lower j) ∧
        (Z.upper j = F.upper j ∨ (reach : ℤ) ≤ F.upper j - Z.upper j) := by
    have hg := (geom p (Y.wideNativeKeys_subset hp)).boundary_gaps (movie.succAbove j)
    rw [h] at hg
    change (R.lower j = F.lower j ∨ (clearance : ℤ) ≤ R.lower j - F.lower j) ∧
      (R.upper j = F.upper j ∨ (clearance : ℤ) ≤ F.upper j - R.upper j) at hg
    have hn := Y.wideNativeOriginal_nested geom p hp
    have hR := hn.1 j
    have hF := hn.2 j
    have hv := Y.wideNativeBase_growth geom p hp j
    have hc : (reach : ℤ) + (max W.expansion lookReach : ℕ) ≤ clearance := by exact_mod_cast hClear
    dsimp only [F, R, Z] at hg hR hF hv ⊢
    exact ⟨hg.1.imp (by omega) (by omega), hg.2.imp (by omega) (by omega)⟩
  cases h : kind p with
  | bounded | movieLong =>
    rw [wideNativeInner, h]
    exact hRegular (by simp [DirectionalHoleKind.requiredGap, h, Fin.succAbove_ne])
  | baseRun ax hax =>
    let normal := Classical.choose (Fin.exists_succAbove_eq hax)
    have hNormal : movie.succAbove normal = ax := Classical.choose_spec (Fin.exists_succAbove_eq hax)
    rw [wideNativeInner, h]
    change ((F.capNeutralNormalClamp Z normal reach).lower j = F.lower j ∨ _) ∧
      ((F.capNeutralNormalClamp Z normal reach).upper j = F.upper j ∨ _)
    rcases eq_or_ne j normal with rfl | hne
    · exact F.capNeutralNormalClamp_normal Z normal reach
    · obtain ⟨hl, hu⟩ := F.capNeutralNormalClamp_transverse Z normal j reach hne
      rw [hl, hu]
      exact hRegular (by simp [DirectionalHoleKind.requiredGap, h, Fin.succAbove_ne,
        show movie.succAbove j ≠ ax from fun he => hne (Fin.succAbove_right_injective (he.trans hNormal.symm))])

theorem wideNativeInner_neutral {p : ι} (hp : p ∈ Y.wideNativeKeys) (reach : ℕ)
    (hEmit : Y.wideNativeEmits p = false) :
    ∃ i j : Fin 3, i ≠ j ∧ (M : ℤ) ∣ (Y.wideNativeInner reach p).upper i - (Y.wideNativeInner reach p).lower i ∧
      (M : ℤ) ∣ (Y.wideNativeInner reach p).upper j - (Y.wideNativeInner reach p).lower j := by
  cases h : kind p with
  | bounded | movieLong =>
    have hr : (kind p).isBaseRun = false := by simp [h, DirectionalHoleKind.isBaseRun]
    have hc : p ∈ Y.wideCross := by
      rcases Finset.mem_union.mp hp with ha | hc
      · simp [wideNativeEmits, ha, hr] at hEmit
      · exact hc
    rw [wideNativeInner, h, wideNativeBase, if_pos ⟨hc, hr⟩]
    exact (Y.extent p hc).period
  | baseRun ax hax =>
    have hr : (kind p).isBaseRun = true := by simp [h, DirectionalHoleKind.isBaseRun]
    let normal := Classical.choose (Fin.exists_succAbove_eq hax)
    let run : PhysicalRunIndex I kind := ⟨p, Y.wideNativeKeys_subset hp, hr⟩
    rw [wideNativeInner, h]
    let Z := Y.wideNativeBase p
    let F := projectedLatticeBox A movie
    have hPer (j : Fin 3) (hj : j ≠ normal) : (M : ℤ) ∣ (F.capNeutralNormalClamp Z normal reach).upper j -
        (F.capNeutralNormalClamp Z normal reach).lower j := by
      obtain ⟨hl, hu⟩ := F.capNeutralNormalClamp_transverse Z normal j reach hj
      rw [hl, hu]
      change (M : ℤ) ∣ (Y.wideNativeBase p).upper j - (Y.wideNativeBase p).lower j
      rw [Y.wideNativeBase_run hp hr]
      exact (W.runFootprint run).periodic_base (movie.succAbove j) (Fin.succAbove_ne _ _)
    refine ⟨normal.succAbove (0 : Fin 2), normal.succAbove (1 : Fin 2), ?_,
      hPer _ (Fin.succAbove_ne _ _), hPer _ (Fin.succAbove_ne _ _)⟩
    exact fun he => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective he)

theorem wideNativeOuter_growth {reach : ℕ} {E : HalfOpenLatticeBox 3} (p : ι)
    (hNested : E.IsNestedIn (projectedLatticeBox A movie))
    (hKeep : (Y.wideNativeInner reach p).IsNestedIn E)
    (hGrow : ∀ j, (Y.wideNativeInner reach p).lower j - E.lower j ≤ (reach : ℤ) ∧
      E.upper j - (Y.wideNativeInner reach p).upper j ≤ (reach : ℤ)) :
    ∀ j, (Y.wideNativeBase p).lower j - E.lower j ≤ (reach : ℤ) ∧
      E.upper j - (Y.wideNativeBase p).upper j ≤ (reach : ℤ) := by
  cases h : kind p with
  | bounded | movieLong => simpa only [wideNativeInner, h] using hGrow
  | baseRun ax hax =>
    rw [show Y.wideNativeInner reach p = (projectedLatticeBox A movie).capNeutralNormalClamp
      (Y.wideNativeBase p) (Classical.choose (Fin.exists_succAbove_eq hax)) reach by rw [wideNativeInner, h]] at hKeep hGrow
    apply HalfOpenLatticeBox.capNeutralNormalClamp_separation_growth _ _ _ _ reach _ _ hGrow
    · intro j he
      exact le_antisymm ((hKeep j).1.trans_eq he) (hNested j).1
    · intro j he
      exact le_antisymm (hNested j).2.2 (he.symm.trans_le (hKeep j).2.2)





theorem wideOwnerMap_mem (p : (ι ⊕ ι) ⊕ ι) (hp : p ∈ Y.owners) : Y.wideOwnerMap p ∈ Y.wideNativeKeys := by
  rcases p with p | p
  · exact Finset.mem_union_left _ (W.upperCapOwners_mem p (Finset.inl_mem_disjSum.mp hp))
  · exact Finset.mem_union_right _ (Finset.inr_mem_disjSum.mp hp)

theorem wideOwnerMap_growth {legacy : ℕ} (hActive : capWidth + 4 * coarse + W.expansion ≤ legacy)
    (hCross : lookReach ≤ legacy) (p : (ι ⊕ ι) ⊕ ι) (hp : p ∈ Y.owners) (j : Fin 3) :
    let original := projectedLatticeBox (B (Y.wideOwnerMap p)) movie
    original.lower j - (Y.chart.outer p).lower j ≤ (legacy : ℤ) ∧
      (Y.chart.outer p).upper j - original.upper j ≤ (legacy : ℤ) := by
  rcases p with p | p
  · rw [Y.active_outer]
    exact ⟨(X.growth p (Finset.inl_mem_disjSum.mp hp) j).1.trans (Int.ofNat_le.mpr hActive),
      (X.growth p (Finset.inl_mem_disjSum.mp hp) j).2.trans (Int.ofNat_le.mpr hActive)⟩
  · rw [Y.lookahead_outer]
    exact ⟨((Y.extent p (Finset.inr_mem_disjSum.mp hp)).growth j).1.trans (Int.ofNat_le.mpr hCross),
      ((Y.extent p (Finset.inr_mem_disjSum.mp hp)).growth j).2.trans (Int.ofNat_le.mpr hCross)⟩





theorem wideNativeRemoved_subset {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach : ℕ) (p : ι) (hp : p ∈ Y.wideNativeKeys) :
    Y.wideNativeRemoved p ⊆ (Y.wideNativeInner reach p).finsetCells := by
  by_cases ha : p ∈ Y.wideActive
  · rw [wideNativeRemoved, if_pos ha, ← Y.wideNativeActive_exact p ha]
    exact (Y.wideNativeInner_nested geom reach p hp).1.finsetCells_subset
  · simp [wideNativeRemoved, ha]

theorem wideNativeRemoved_union :
    Y.wideNativeKeys.biUnion Y.wideNativeRemoved = Y.owners.biUnion (fun p => (Y.footprint p).finsetCells) := by
  rw [show (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) =
    W.upperCapOwners.biUnion (fun p => (X.footprint p).finsetCells) from Y.physical_exact]
  ext u
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, _, hu⟩
    by_cases ha : p ∈ Y.wideActive
    · rw [wideNativeRemoved, if_pos ha] at hu
      cases hr : (kind p).isBaseRun
      · have hOwn : Sum.inl p ∈ W.upperCapOwners := Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨ha, hr⟩)
        exact ⟨.inl p, hOwn, (X.owner_exact _ hOwn).symm ▸ hu⟩
      · have hOwn : Sum.inr p ∈ W.upperCapOwners := Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨ha, hr⟩)
        exact ⟨.inr p, hOwn, (X.owner_exact _ hOwn).symm ▸ hu⟩
    · simp [wideNativeRemoved, ha] at hu
  · rintro ⟨q, hq, hu⟩
    let p := Sum.elim id id q
    have hp := W.upperCapOwners_mem q hq
    rw [X.owner_exact q hq] at hu
    exact ⟨p, Finset.mem_union_left _ hp, by rwa [wideNativeRemoved, if_pos hp]⟩



end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

end

/-! Read the neutral cap obstacles from the actual fixed bank, event
envelopes, and upper endpoint room. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ScheduledMovieRealization
open scoped Classical



namespace NeutralCapBoxGeometry

variable {M : ℕ+} {base X : HalfOpenLatticeBox 3} {reach minimumWidth : ℕ}
  (G : NeutralCapBoxGeometry M base X reach minimumWidth)

include G



theorem period_charge : finiteRegionCharge (periodPalette M) X.finsetCells = 0 := by
  obtain ⟨i, _, _, hPeriod, _, _, _⟩ := G.periodic_short
  exact (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M (periodPalette_side_dvd M) X
    (fun j => (G.nested j).2.1) i hPeriod



end NeutralCapBoxGeometry

namespace ActualDirectionalMoviePlan.Prepared

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)













end ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings

end

/-! Specialize neutral cap obstacle geometry to the exact widths and
clearances already selected by the directional movie plan. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)





theorem neutralWideCapGeometry_from_plan (event : Fin (ActualOutsideMovieScalars.eventSlots K)) :
    V.NeutralWideCapGeometry event L.wideCap.reach (wideNeutralGap (L := L)) (wideNeutralCutoff (U := U)) := by
  have hBank : L.rooms.laneSide ≤ L.machine.spatial.bankSide := by
    have h := ActualMachineGridBankScalars.choose_lane_width M L.bankMesh U.machine L.machine.collars L.rooms B0
      L.machine.width L.machine.depth L.machine.exteriorFat L.machine.exteriorClearance
      L.machine.budget.numerics.sourceGuard L.machine.budget.numerics.ambientMinimum
    rw [← L.machine.spatial_eq] at h
    rw [h.2]
    exact ((le_max_left _ _).trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ L.bankMesh.pos)
  have hMacro : L.machine.spatial.bankSide ≤ wideMacroSide (L := L) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hWidth : wideNeutralCutoff (U := U) ≤ L.wideCap.reach := by
    have hReach : L.wideCap.collarMargin ≤ L.wideCap.reach := by
      rw [L.wideCap_eq]
      exact Nat.le_add_right _ _
    exact ((le_max_left _ _).trans L.wide_cap_shoulder).trans hReach
  have hArray : L.wideCap.reach ≤ L.wideCap.arrayGap := by
    have h := L.wide_cap_array_pair
    omega
  have hPack : L.wideCap.arrayGap ≤ footprintPackingWidth M U.scale L.wideCap.arrayGap L.D.capArrays := by
    unfold footprintPackingWidth
    omega
  have hRoom : wideNeutralCutoff (U := U) ≤ L.machine.side :=
    (hWidth.trans hArray).trans (hPack.trans L.cap_array_room)
  have hAvailable : L.wideCap.reach ≤ L.machine.ambient := by
    have h := L.wide_cap_ambient_full
    omega
  exact V.neutralWideCapGeometry event _ _ _ L.wide_cap_bank_margin
    (by have h := L.wide_cap_wall_full; omega) ((Nat.le_add_right _ _).trans L.wide_cap_bank_gap)
    L.wide_cap_room_margin_full (L.wide_cap_lane_side.trans (hBank.trans hMacro)) hRoom
    (fun j => (Int.ofNat_le.mpr (hWidth.trans (hAvailable.trans (L.machine.scheduleAmbient.trans V.size_le)))).trans
      (V.ambient (movie.succAbove j)))

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

/-! Read the selected cap room dimensions from the actual shared plan. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}



theorem cap_macro_width (L : ActualDirectionalMoviePlan U R K B0) :
    (M : ℕ) ∣ L.macroWidth ∧ 2 * L.cap.space ≤ L.macroWidth ∧
      max (max U.cap.attachedTop U.cap.standaloneTop) (max U.cap.capPad L.D.capCoarse) ≤ L.macroWidth := by
  have hM : (M : ℕ) ∣ (L.bankMesh : ℕ) := L.ordinary.hMeshM.trans L.bank_period_ordinary
  have hWidth := ActualMachineGridBankScalars.choose_lane_width M L.bankMesh U.machine L.machine.collars L.rooms
    B0 L.machine.width L.machine.depth L.machine.exteriorFat L.machine.exteriorClearance
    L.machine.budget.numerics.sourceGuard L.machine.budget.numerics.ambientMinimum
  rw [← L.machine.spatial_eq] at hWidth
  have hSide : (M : ℕ) ∣ L.machine.spatial.bankSide := by
    rw [hWidth.2]
    exact hM.trans (dvd_mul_right _ _)
  have hReserve : L.machine.spatial.reserveGap ≤ L.machine.spatial.bankGap := by
    rw [L.machine.spatial_eq]
    exact le_max_right _ _
  have hGap := (L.cap_space_reserve.trans hReserve).trans
    (Nat.le_mul_of_pos_left L.machine.spatial.bankGap L.bankMesh.pos)
  have hSize : 2 * L.cap.space ≤ L.macroWidth := by
    exact hGap.trans ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  exact ⟨dvd_mul_of_dvd_right (dvd_add hSide (hM.trans (dvd_mul_right _ _))) _, hSize,
    L.cap_space_floor.trans ((by omega : L.cap.space ≤ 2 * L.cap.space).trans hSize)⟩





end ContinuousRectangleTilings.ActualDirectionalMoviePlan

end

/-! Exact positive restoration of the disjoint interior stock kept
outside the cap's wide primitive chart. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace ContinuousRectangleTilings

theorem finiteRegionTiling_extruded_disjointStock_difference
    {ι : Type} {P : Finset (Box 4)} (I : Finset ι) (stock reserved : ι → Finset (Site 3))
    (hApart : (I : Set ι).PairwiseDisjoint stock) (hInside : ∀ p ∈ I, reserved p ⊆ stock p)
    (movie : Fin 4) (start : ℤ) (height : ℕ)
    (hTile : ∀ p ∈ I, FiniteRegionTiling P (extrudedRegion movie start height (stock p \ reserved p))) :
    FiniteRegionTiling P (extrudedRegion movie start height (I.biUnion stock \ I.biUnion reserved)) := by
  classical
  let pieces (p : ι) := stock p \ reserved p
  have hRead : I.biUnion stock \ I.biUnion reserved = I.biUnion pieces := by
    ext x
    simp only [pieces, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨p, hp, hx⟩, hNo⟩
      exact ⟨p, hp, hx, fun h => hNo ⟨p, hp, h⟩⟩
    · rintro ⟨p, hp, hx, hNo⟩
      refine ⟨⟨p, hp, hx⟩, ?_⟩
      rintro ⟨q, hq, hq'⟩
      by_cases he : p = q
      · subst q
        exact hNo hq'
      · exact Finset.disjoint_left.mp (hApart hp hq he) hx (hInside q hq hq')
  rw [hRead, extrudedRegion_biUnion]
  exact FiniteRegionTiling.biUnion I (fun p => extrudedRegion movie start height (pieces p))
    (fun _ hp _ hq hn => extrudedRegion_disjoint _ _ _
      ((hApart hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset)) hTile


open ProjectedArray in
theorem capStock_corePeriod_and_restoration {ι : Type} {P : Finset (Box 4)}
    (M : ℕ+) (I : Finset ι) (base : Finset (Site 3)) (stock reserved : ι → Finset (Site 3))
    (hApart : (I : Set ι).PairwiseDisjoint stock) (hInside : ∀ p ∈ I, reserved p ⊆ stock p)
    (hBase : ∀ p ∈ I, stock p ⊆ base)
    (movie : Fin 4) (start : ℤ) (height : ℕ)
    (hCharge : finiteRegionCharge (periodPalette M) (base \ I.biUnion reserved) = 0)
    (hStock : ∀ p ∈ I, finiteRegionCharge (periodPalette M) (stock p \ reserved p) = 0)
    (hTile : ∀ p ∈ I, FiniteRegionTiling P (extrudedRegion movie start height (stock p \ reserved p))) :
    finiteRegionCharge (periodPalette M) (base \ I.biUnion stock) = 0 ∧
      FiniteRegionTiling P (extrudedRegion movie start height (I.biUnion stock \ I.biUnion reserved)) :=
  ⟨cap_core_projected_zero_of_neutral_collars (periodPalette_twoAxisCondition M) M (periodPalette_side_dvd M)
    I base stock reserved hInside hBase hApart hStock hCharge,
   finiteRegionTiling_extruded_disjointStock_difference I stock reserved hApart hInside movie start height hTile⟩

end ContinuousRectangleTilings

/-! The attached roof's roster is built from the actual cap inventory,
the three stationary bank compartments, the given neighboring event
rooms, and the literally placed cap arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000

noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization StationaryColumnCollar
open ProjectedRodExterior
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)













theorem attachedWideKeys_card {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays) :
    (V.attachedWideKeys Y D).card ≤ capRosterCount (K := K) (M := M) + L.D.capArrays := by
  have hNative := Y.wideNativeKeys_card.trans V.card_le
  have hArray := D.count_le.trans L.cap_array_budget
  simp only [attachedWideKeys, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
  dsimp [capRosterCount]
  omega

theorem attachedWideRemoved_union {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T)
    (D : V.WideCapArrays) : (V.attachedWideKeys Y D).biUnion (V.attachedWideRemoved Y D) =
      (Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) ∪ D.boundary.footprintSupport := by
  rw [← Y.wideNativeRemoved_union, ← D.support]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨p | p⟩ | ⟨q | q⟩, hp, hu⟩
    · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp), hu⟩
    · exact False.elim (Finset.notMem_empty _ hu)
    · exact False.elim (Finset.notMem_empty _ hu)
    · exact Or.inr ⟨q, hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨q, hu⟩)
    · exact ⟨.inl (.inl p), Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hp), hu⟩
    · exact ⟨.inr (.inr q), Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)), hu⟩



theorem attachedWideRosters_nativeGrowth {T : UpperCapRecodingWindow S} {Y : V.AttachedCapLook T} {D : V.WideCapArrays}
    {event : Fin (ActualOutsideMovieScalars.eventSlots K)} (C : V.AttachedWideRoster Y D event)
    (p : ι) (hp : p ∈ Y.wideNativeKeys) (j : Fin 3) :
    let q : V.AttachedWideOwner D := .inl (.inl p)
    (Y.wideNativeBase p).lower j - (C.outer q).lower j ≤ (L.wideCap.reach : ℤ) ∧
      (C.outer q).upper j - (Y.wideNativeBase p).upper j ≤ (L.wideCap.reach : ℤ) := by
  intro q
  have hq : q ∈ V.attachedWideKeys Y D := Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hp)
  have he : L.wideCap.reach = L.wideCap.collarMargin + endpointAvoidanceWidth
      (capWideLevelBound (capRosterCount (K := K) (M := M)) L.D.capArrays) M L.wideCap.spacing := by
    rw [L.wideCap_eq]
    rfl
  have hGrowth (i : Fin 3) := C.growth q hq i
  have hRec : ∀ i, (Y.wideNativeInner L.wideCap.reach p).lower i - (C.outer q).lower i ≤ (L.wideCap.reach : ℤ) ∧
      (C.outer q).upper i - (Y.wideNativeInner L.wideCap.reach p).upper i ≤ (L.wideCap.reach : ℤ) := by
    intro i
    rw [congrArg (fun n : ℕ => (n : ℤ)) he]
    simpa only [q, attachedWideBounds, if_true] using hGrowth i
  exact Y.wideNativeOuter_growth p (C.enclosed q hq).2 (C.enclosed q hq).1 hRec j

theorem wideCapArray_nested (D : V.WideCapArrays) (p : Fin D.count) :
    (arrayFootprint movie (D.atom p) U.scale).IsNestedIn V.wideCapRoom := by
  intro j
  have hi := D.inset p j
  change (V.wideCapRoom).lower j + (L.wideCap.arrayGap : ℤ) ≤ (arrayFootprint movie (D.atom p) U.scale).lower j ∧
    (arrayFootprint movie (D.atom p) U.scale).upper j + (L.wideCap.arrayGap : ℤ) ≤ (V.wideCapRoom).upper j at hi
  exact ⟨by omega, arrayFootprint_ordered _ _ _ _, by omega⟩

theorem wideCapArray_fat (D : V.WideCapArrays) (p : Fin D.count) (j : Fin 3) :
    (U.scale : ℤ) ≤ (arrayFootprint movie (D.atom p) U.scale).upper j - (arrayFootprint movie (D.atom p) U.scale).lower j := by
  rw [arrayFootprint_width]
  exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ (deleteAxisBox movie (D.atom p).tile.val j).pos)

theorem attachedWide_inner_geometry {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) :
    let F := projectedLatticeBox A movie
    let reach := L.wideCap.reach
    let stock := V.attachedWideBounds Y D event true
    let J := V.attachedWideKeys Y D
    (∀ p ∈ J, (stock p).IsNestedIn F) ∧
    (∀ p ∈ J, ∀ j, ((stock p).lower j = F.lower j ∨ (reach : ℤ) ≤ (stock p).lower j - F.lower j) ∧
      ((stock p).upper j = F.upper j ∨ (reach : ℤ) ≤ F.upper j - (stock p).upper j)) ∧
    (∀ p ∈ J, ∀ j, (max 1 (wideNeutralCutoff (U := U)) : ℕ) ≤ (stock p).upper j - (stock p).lower j) ∧
    (∀ p ∈ J, V.attachedWideEmit Y D p = false → ∃ i j : Fin 3, i ≠ j ∧
      (M : ℤ) ∣ (stock p).upper i - (stock p).lower i ∧ (M : ℤ) ∣ (stock p).upper j - (stock p).lower j) := by
  intro F reach stock J
  let N := V.neutralWideCapGeometry_from_plan event
  have hExp := V.expansion.trans L.expansion_eq
  have hLook : max W.expansion (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse)) ≤ L.lookReach := by
    rw [hExp, L.lookReach_eq]
    exact max_le ((by omega : L.runExpansion ≤ L.capWidth + 4 * L.D.capCoarse + L.runExpansion).trans (le_max_left _ _))
      (le_max_right _ _)
  have hClear : reach + max W.expansion (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse)) ≤ clearance := by
    have h := L.wide_cap_clearance_full.trans V.clear
    dsimp only [reach]
    omega
  have hArrayNest (p : Fin D.count) : (arrayFootprint movie (D.atom p) U.scale).IsNestedIn V.grid.machine := by
    intro j
    have ha := V.wideCapArray_nested D p j
    have hg := V.grid.roomNested (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top) j
    exact ⟨hg.1.trans ha.1, ha.2.1, ha.2.2.trans hg.2.2⟩
  have hArrayWall (p : Fin D.count) (j : Fin 3) :
      (reach : ℤ) + 1 ≤ (arrayFootprint movie (D.atom p) U.scale).lower j - F.lower j ∧
        (reach : ℤ) + 1 ≤ F.upper j - (arrayFootprint movie (D.atom p) U.scale).upper j := by
    have hn := hArrayNest p j
    have hw := V.grid.wall j
    have hg : (reach : ℤ) + 1 ≤ L.machine.spatial.outerMargin := by
      have h := L.wide_cap_wall_full
      dsimp only [reach]
      exact_mod_cast (show L.wideCap.reach + 1 ≤ L.machine.spatial.outerMargin by omega)
    change F.lower j + (L.machine.spatial.outerMargin : ℤ) ≤ V.grid.machine.lower j ∧
      V.grid.machine.upper j + (L.machine.spatial.outerMargin : ℤ) ≤ F.upper j at hw
    omega
  have hMacroWidth : 0 < wideMacroSide (L := L) := by
    have h := L.cap_macro_width.2.2
    exact U.cap_aperture_pos.trans_le (((le_max_left _ _).trans U.cap_recoding_pad).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans h)))
  have hMacroShort (n j : Fin 3) (hn : j ≠ n) : (V.wideMacro n).lower j < (V.wideMacro n).upper j := by
    have h := V.macroBank.transverse_width ((), n) (Finset.mem_univ ()) j hn
    apply sub_pos.mp
    rw [h]
    exact Int.ofNat_lt.mpr hMacroWidth
  have hAmbientPos (j : Fin 3) : F.lower j < F.upper j := by
    have hj := hMacroShort (nextAxis j) j (nextAxis_ne j).symm
    have hn := (N.macro_box (nextAxis j)).nested j
    exact hn.1.trans_lt (hj.trans_le hn.2.2)
  have hF : ∀ p ∈ J, ∀ j, ((stock p).lower j < (stock p).upper j) ∧
      ((wideNeutralCutoff (U := U) : ℕ) : ℤ) ≤ (stock p).upper j - (stock p).lower j := by
    intro p hp j
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · have hP := Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)
      have h := Y.wideNativeInner_fat V.geom reach p hP j
      exact ⟨sub_pos.mp ((Int.ofNat_lt.mpr U.early.minimum_pos).trans_le h),
        (Int.ofNat_le.mpr U.wide_cap_cutoff_physical).trans h⟩
    · refine ⟨?_, (N.macro_box n).minimum j⟩
      rcases eq_or_ne j n with rfl | he
      · change (V.wideMacro j).lower j < (V.wideMacro j).upper j
        rw [(N.macro_normal j).1, (N.macro_normal j).2]
        exact hAmbientPos j
      · exact hMacroShort n j he
    · have hRoom := V.grid.roomWidth (some event, true, r) j
      have hSide : (0 : ℤ) < L.machine.side := Int.ofNat_lt.mpr L.machine.sidePos
      refine ⟨?_, (N.event_box r).minimum j⟩
      change (V.grid.room (some event, true, r)).lower j - (L.cap.eventPadding : ℤ) <
        (V.grid.room (some event, true, r)).upper j + (L.cap.eventPadding : ℤ)
      omega
    · have h := V.wideCapArray_fat D p j
      exact ⟨sub_pos.mp ((Int.ofNat_lt.mpr U.scale_pos).trans_le h),
        (Int.ofNat_le.mpr U.wide_cap_cutoff_scale).trans h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact (Y.wideNativeInner_nested V.geom reach p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))).2
    · exact (N.macro_box n).nested
    · exact (N.event_box r).nested
    · intro j
      have r := hArrayNest p j
      have h := V.grid.nested j
      exact ⟨h.1.trans r.1, r.2.1, r.2.2.trans h.2.2⟩
  · intro p hp j
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact Y.wideNativeInner_walls V.geom reach hClear p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)) j
    · exact (N.macro_box n).wall j
    · exact (N.event_box r).wall j
    · exact ⟨Or.inr (le_trans (by omega) (hArrayWall p j).1), Or.inr (le_trans (by omega) (hArrayWall p j).2)⟩
  · intro p hp j
    have h := hF p hp j
    rw [Nat.cast_max]
    exact max_le (show (1 : ℤ) ≤ (stock p).upper j - (stock p).lower j by have hp := h.1; omega) h.2
  · intro p hp he
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact Y.wideNativeInner_neutral (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)) reach he
    · obtain ⟨i, j, hij, hi, hj, _, _⟩ := (N.macro_box n).periodic_short
      exact ⟨i, j, hij, hi, hj⟩
    · obtain ⟨i, j, hij, hi, hj, _, _⟩ := (N.event_box r).periodic_short
      exact ⟨i, j, hij, hi, hj⟩
    · cases he

theorem attachedWide_raw_pair {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) :
    (V.attachedWideKeys Y D : Set (V.AttachedWideOwner D)).Pairwise fun p q =>
      (V.attachedWideBounds Y D event false p).SeparatedBy (V.attachedWideBounds Y D event false q)
      (wideNeutralGap (L := L) : ℤ) := by
  let need := wideNeutralGap (L := L)
  let N := V.neutralWideCapGeometry_from_plan event
  let raw := V.attachedWideBounds Y D event false
  let J := V.attachedWideKeys Y D
  let old := max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse)
  have hExp := V.expansion.trans L.expansion_eq
  have hReach : max W.expansion old ≤ L.lookReach := by
    dsimp only [old]
    rw [hExp, L.lookReach_eq]
    exact max_le ((by omega : L.runExpansion ≤ L.capWidth + 4 * L.D.capCoarse + L.runExpansion).trans (le_max_left _ _))
      (le_max_right _ _)
  have hNat : (Y.wideNativeKeys : Set ι).Pairwise fun p q => (Y.wideNativeBase p).SeparatedBy (Y.wideNativeBase q) (need : ℤ) := by
    have hTime := T.crossing_width_le
    rw [V.recoding] at hTime
    have hTop := V.top_lt.le
    have hBig := L.wide_cap_crossing_clearance.trans V.clear
    have hGap := L.wide_cap_clearance_full.trans V.clear
    apply Y.wideNativeBase_pair V.geom U.early.minimum_pos U.bottom_pos (U.cap_top_pos.trans_le (U.cap_top.trans V.top_le)) _ _ V.separated
    · exact Int.ofNat_le.mpr (by omega)
    · change need + 2 * max W.expansion old ≤ clearance
      dsimp only [need, wideNeutralGap]
      omega
  have hEnlarge {F : HalfOpenLatticeBox 3} (p : ι)
      (h : F.SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) ((need + old : ℕ) : ℤ)) :
      F.SeparatedBy (Y.wideNativeBase p) (need : ℤ) := by
    apply HalfOpenLatticeBox.SeparatedBy.expanded_both
      (show F.SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) ((need : ℤ) + 0 + (old : ℤ)) by push_cast at h; simpa only [add_zero] using h)
      (fun j => by simp) (Y.wideNativeBase_growth_physical p)
  have hBank (p : ι) (hp : p ∈ Y.wideNativeKeys) (n : Fin 3) :
      (Y.wideNativeBase p).SeparatedBy (V.wideMacro n) (need : ℤ) := by
    have hSep := V.macroBank.clears_obstacles ((), n) (Finset.mem_univ _) (.inl p)
      (Finset.inl_mem_disjSum.mpr (Y.wideNativeKeys_subset hp))
    change (V.wideMacro n).SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) _ at hSep
    have hL := L.wide_cap_bank_gap
    exact (hEnlarge p (hSep.lower_gap (Int.ofNat_le.mpr (by dsimp only [need, wideNeutralGap]; omega)))).symm
  have hMachine (p : ι) (hp : p ∈ Y.wideNativeKeys) : (Y.wideNativeBase p).SeparatedBy V.grid.machine (need : ℤ) := by
    have hSep := V.grid.originalAvoid p (Y.wideNativeKeys_subset hp)
    have hL := L.wide_cap_reserve_full
    exact (hEnlarge p (hSep.lower_gap (Int.ofNat_le.mpr (by dsimp only [need, wideNeutralGap]; omega)))).symm
  have hArray (p : Fin D.count) : (arrayFootprint movie (D.atom p) U.scale).IsNestedIn V.grid.machine := by
    intro j
    have ha := V.wideCapArray_nested D p j
    have hg := V.grid.roomNested (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top) j
    exact ⟨hg.1.trans ha.1, ha.2.1, ha.2.2.trans hg.2.2⟩
  have hSub {F E E' : HalfOpenLatticeBox 3} (h : F.SeparatedBy E (need : ℤ)) (hn : E'.IsNestedIn E) :
      F.SeparatedBy E' (need : ℤ) := (h.symm.subbox_left hn).symm
  have hArrayPair : Pairwise fun p q : Fin D.count => (arrayFootprint movie (D.atom p) U.scale).SeparatedBy
        (arrayFootprint movie (D.atom q) U.scale) (need : ℤ) := by
    intro p q hne
    have hg : (need : ℤ) ≤ L.wideCap.arrayGap := Int.ofNat_le.mpr L.wide_cap_array_pair
    rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hl | hr
    · exact ⟨0, Or.inl (by have h := D.ordered p q hl 0; omega)⟩
    · exact ⟨0, Or.inr (by have h := D.ordered q p hr 0; omega)⟩
  have hCross (p : ι) (hp : p ∈ Y.wideNativeKeys) (q : V.AttachedWideOwner D) :
      q ∈ J → q ≠ .inl (.inl p) → (Y.wideNativeBase p).SeparatedBy (raw q) (need : ℤ) := by
    intro h hneq
    rcases q with ⟨q | n⟩ | ⟨r | q⟩
    · exact hNat hp (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp h)) (fun e => hneq (e ▸ rfl))
    · exact hBank p hp n
    · exact hSub (hMachine p hp) (N.event_nested r)
    · exact hSub (hMachine p hp) (hArray q)
  intro p hp q hq hn
  rcases p with ⟨p | n⟩ | ⟨r | p⟩
  · exact hCross p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)) q hq hn.symm
  · rcases q with ⟨q | m⟩ | ⟨s | q⟩
    · exact HalfOpenLatticeBox.SeparatedBy.symm (hCross q (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hq)) _ hp (by intro e; cases e))
    · exact N.macro_pair (fun he => hn (he ▸ rfl))
    · exact N.macro_event n s
    · exact hSub (N.macro_cap n) (V.wideCapArray_nested D q)
  · rcases q with ⟨q | n⟩ | ⟨s | q⟩
    · exact HalfOpenLatticeBox.SeparatedBy.symm (hCross q (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hq)) _ hp (by intro e; cases e))
    · exact (N.macro_event n r).symm
    · exact N.event_pair (fun he => hn (he ▸ rfl))
    · exact hSub (N.cap_event r).symm (V.wideCapArray_nested D q)
  · rcases q with ⟨q | n⟩ | ⟨r | q⟩
    · exact HalfOpenLatticeBox.SeparatedBy.symm (hCross q (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hq)) _ hp (by intro e; cases e))
    · exact (hSub (N.macro_cap n) (V.wideCapArray_nested D p)).symm
    · exact (hSub (N.cap_event r).symm (V.wideCapArray_nested D p)).symm
    · exact hArrayPair (fun he => hn (he ▸ rfl))

theorem attachedWide_exists_roster {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) :
    ∃ C : V.AttachedWideRoster Y D event,
      ((V.attachedWideKeys Y D : Set (V.AttachedWideOwner D)).Pairwise fun p q =>
        (C.outer p).SeparatedBy (C.outer q) ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ)) ∧
      (∀ p ∈ V.attachedWideKeys Y D, NonspanningTwo (projectedLatticeBox A movie) (C.outer p)) := by
  let J := V.attachedWideKeys Y D
  let F := projectedLatticeBox A movie
  let X := V.attachedWideBounds Y D event true
  let raw := V.attachedWideBounds Y D event false
  let N := V.neutralWideCapGeometry_from_plan event
  let reach := L.wideCap.reach
  let budget := capWideLevelBound (capRosterCount (K := K) (M := M)) L.D.capArrays
  have hCount := V.attachedWideKeys_card Y D
  have hNum (j : Fin 3) : (capFixedEnds F j).card + 2 * J.card ≤ budget := by
    dsimp only [capFixedEnds]
    have h := Finset.card_insert_le (F.lower j) ({F.upper j} : Finset ℤ)
    simp only [Finset.card_singleton] at h
    dsimp only [budget, capWideLevelBound, J]
    omega
  have hAmbient (j : Fin 3) : (2 * (reach + L.lookReach) + B0 + L.runExpansion + L.wideCap.spacing + 2 * L.cap.space : ℕ) ≤
      F.upper j - F.lower j := by
    exact (Int.ofNat_le.mpr (L.wide_cap_ambient_full.trans (L.machine.scheduleAmbient.trans V.size_le))).trans (V.ambient (movie.succAbove j))
  have hFixed (j : Fin 3) : F.lower j ∈ capFixedEnds F j ∧ F.upper j ∈ capFixedEnds F j := by simp [capFixedEnds]
  have hFixedGap (j : Fin 3) : ∀ x ∈ capFixedEnds F j, ∀ y ∈ capFixedEnds F j, x < y →
      (L.wideCap.spacing : ℤ) ≤ y - x := by
    intro x hx y hy hxy
    simp only [capFixedEnds, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have h := hAmbient j
    push_cast at h
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  have hReach : reach = L.wideCap.collarMargin + endpointAvoidanceWidth budget M L.wideCap.spacing := by
    dsimp only [reach, budget]
    rw [L.wideCap_eq]
    rfl
  obtain ⟨hNest, hWalls, _, _⟩ := V.attachedWide_inner_geometry Y D event
  obtain ⟨C⟩ := exists_spacedPeriodicEnclosureRoster J F X (capFixedEnds F) M L.wideCap.collarMargin
    L.wideCap.spacing budget M.pos hNum hFixedGap hFixed hNest (by rw [← hReach]; exact hWalls)
  have hGrow (p : V.AttachedWideOwner D) (hp : p ∈ J) (j : Fin 3) :
      (raw p).lower j - (C.outer p).lower j ≤ (reach : ℤ) ∧
        (C.outer p).upper j - (raw p).upper j ≤ (reach : ℤ) := by
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact V.attachedWideRosters_nativeGrowth C p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)) j
    · rw [hReach]
      exact C.growth _ hp j
    · rw [hReach]
      exact C.growth _ hp j
    · rw [hReach]
      exact C.growth _ hp j
  have hPair : (J : Set (V.AttachedWideOwner D)).Pairwise fun p q => (C.outer p).SeparatedBy (C.outer q)
      ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ) := by
    intro p hp q hq hne
    have h := V.attachedWide_raw_pair Y D event hp hq hne
    have hh : ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ) + (reach : ℤ) + (reach : ℤ) = (wideNeutralGap (L := L) : ℤ) := by
      dsimp only [reach, wideNeutralGap]
      push_cast
      omega
    exact HalfOpenLatticeBox.SeparatedBy.expanded_both (hh.symm ▸ h) (hGrow p hp) (hGrow q hq)
  have hShort (p : V.AttachedWideOwner D) (hp : p ∈ J) (i j : Fin 3) (hij : i ≠ j)
      (hi : (raw p).upper i - (raw p).lower i + 2 * (reach : ℤ) < F.upper i - F.lower i)
      (hj : (raw p).upper j - (raw p).lower j + 2 * (reach : ℤ) < F.upper j - F.lower j) :
      NonspanningTwo F (C.outer p) := by
    have ho (k : Fin 3) (hk : (raw p).upper k - (raw p).lower k + 2 * (reach : ℤ) < F.upper k - F.lower k) :
        F.lower k < (C.outer p).lower k ∨ (C.outer p).upper k < F.upper k := by
      have hG := hGrow p hp k
      have hn := (C.enclosed p hp).2 k
      omega
    exact ⟨i, j, hij, ho i hi, ho j hj⟩
  have hAway {p : V.AttachedWideOwner D} (hp : p ∈ J) (hn : (raw p).IsNestedIn V.grid.machine) :
      NonspanningTwo F (C.outer p) := by
    have hw (j : Fin 3) : F.lower j < (C.outer p).lower j := by
      have hW := V.grid.wall j
      have h := hGrow p hp j
      have hN := hn j
      have hm : (reach : ℤ) + 1 ≤ L.machine.spatial.outerMargin := by
        have hh := L.wide_cap_wall_full
        dsimp only [reach]
        exact_mod_cast (show L.wideCap.reach + 1 ≤ L.machine.spatial.outerMargin by omega)
      change F.lower j + (L.machine.spatial.outerMargin : ℤ) ≤ V.grid.machine.lower j ∧ _ at hW
      omega
    exact ⟨0, 1, by decide, Or.inl (hw 0), Or.inl (hw 1)⟩
  refine ⟨C, hPair, ?_⟩
  intro p hp
  rcases p with ⟨p | n⟩ | ⟨r | p⟩
  · have hKey := Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)
    have hEx := V.expansion.trans L.expansion_eq
    have hL := L.lookReach_eq
    have hReachL : max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse) ≤ L.lookReach := by
      rw [hEx, hL]
      exact le_max_right _ _
    have hSpacing : 0 < L.wideCap.spacing := by
      rw [L.wideCap_eq]
      exact Nat.mul_pos (by omega) (Nat.zero_lt_of_lt (Nat.lt_add_of_pos_right M.pos))
    apply Y.wideNativeOuter_nonspanning V.geom reach p hKey _ (C.enclosed _ hp).2 (hGrow _ hp)
    intro j
    have hA := hAmbient j
    have hExp : (W.expansion : ℤ) = (L.runExpansion : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) hEx
    have hLook : (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse) : ℕ) ≤ (L.lookReach : ℤ) :=
      Int.ofNat_le.mpr hReachL
    have hStrict : (0 : ℤ) < L.wideCap.spacing := Int.natCast_pos.mpr hSpacing
    change _ < F.upper j - F.lower j
    push_cast at hA
    omega
  · obtain ⟨i, j, hij, _, _, hi, hj⟩ := (N.macro_box n).periodic_short
    exact hShort _ hp i j hij hi hj
  · exact hAway hp (N.event_nested r)
  · apply hAway hp
    intro j
    have ha := V.wideCapArray_nested D p j
    have hg := V.grid.roomNested (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top) j
    exact ⟨hg.1.trans ha.1, ha.2.1, ha.2.2.trans hg.2.2⟩

theorem attachedWide_stock_restoration {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) (C : V.AttachedWideRoster Y D event)
    (hPair : (V.attachedWideKeys Y D : Set (V.AttachedWideOwner D)).Pairwise fun p q =>
      (C.outer p).SeparatedBy (C.outer q) ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ)) :
    let J := V.attachedWideKeys Y D
    let F := projectedLatticeBox A movie
    let stock := V.attachedWideBounds Y D event true
    let reserved := (Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) ∪ D.boundary.footprintSupport
    reserved ⊆ J.biUnion (fun p => (stock p).finsetCells) ∧
    finiteRegionCharge (periodPalette M) (F.finsetCells \ J.biUnion (fun p => (stock p).finsetCells)) = 0 ∧
    FiniteRegionTiling P (extrudedRegion movie (A.upper movie - (top : ℤ)) top
      ((J.biUnion (fun p => (stock p).finsetCells)) \ reserved)) := by
  intro J F stock reserved
  let start := A.upper movie - (top : ℤ)
  let body := V.attachedWideRemoved Y D
  let N := V.neutralWideCapGeometry_from_plan event
  let cutoff := (U.palette_twoAxis.exists_positive_twoPeriodicCapAnnulus_four M U.palette_period).choose
  have hTime : cutoff ≤ top := (le_max_right _ _).trans (U.wide_cap_cutoff_top.trans V.top_le)
  have hMin : cutoff ≤ U.early.minimum := (le_max_right _ _).trans U.wide_cap_cutoff_physical
  have hPosNeutral {Q : HalfOpenLatticeBox 3} (box : NeutralCapBoxGeometry M F Q L.wideCap.reach (wideNeutralCutoff (U := U))) :
      FiniteRegionTiling P (extrudedRegion movie start top Q.finsetCells) := by
    obtain ⟨i, j, hij, hi, hj, _, _⟩ := box.periodic_short
    exact U.palette_twoAxis.positive_twoPeriodicCapBox_at_annulusCutoff_four M U.palette_period movie start top Q i j hij
      hTime (fun k => (Int.ofNat_le.mpr (le_max_right _ _)).trans (box.minimum k)) hi hj
  have hSub (p : V.AttachedWideOwner D) (hp : p ∈ J) : body p ⊆ (stock p).finsetCells := by
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact Y.wideNativeRemoved_subset V.geom L.wideCap.reach p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))
    · exact Finset.empty_subset _
    · exact Finset.empty_subset _
    · exact Finset.Subset.rfl
  have hPart (p : V.AttachedWideOwner D) (hp : p ∈ J) :
      FiniteRegionTiling P (extrudedRegion movie start top ((stock p).finsetCells \ body p)) ∧
      finiteRegionCharge (periodPalette M) ((stock p).finsetCells \ body p) = 0 := by
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact Y.wideNativeRest_positive_charge V.geom U.palette_twoAxis U.palette_period L.wideCap.reach start top
        hTime hMin p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))
    · simpa only [stock, body, attachedWideBounds, attachedWideRemoved, Finset.sdiff_empty] using
        And.intro (hPosNeutral (N.macro_box n)) (N.macro_box n).period_charge
    · simpa only [stock, body, attachedWideBounds, attachedWideRemoved, Finset.sdiff_empty] using
        And.intro (hPosNeutral (N.event_box r)) (N.event_box r).period_charge
    · change FiniteRegionTiling P (extrudedRegion movie start top ((arrayFootprint movie (D.atom p) U.scale).finsetCells \
        (arrayFootprint movie (D.atom p) U.scale).finsetCells)) ∧ _
      have hEmpty : extrudedRegion movie start top ∅ = ∅ := by
        ext u
        simp [mem_extrudedRegion]
      simp only [stock, body, attachedWideBounds, attachedWideRemoved, Finset.sdiff_self, hEmpty]
      exact ⟨FiniteRegionTiling.empty P, by simp [finiteRegionCharge]⟩
  have hUnion : J.biUnion body = reserved := V.attachedWideRemoved_union Y D
  have hInitial : finiteRegionCharge (periodPalette M) (F.finsetCells \ J.biUnion body) = 0 := by
    rw [hUnion]
    change finiteRegionCharge (periodPalette M) (F.finsetCells \ ((Y.owners.biUnion fun p => (Y.footprint p).finsetCells) ∪ _)) = 0
    rw [show (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) = _ from Y.physical_exact]
    have hSet : F.finsetCells \ ((W.upperCapOwners.biUnion fun p => (V.nativeCap.footprint p).finsetCells) ∪ D.boundary.footprintSupport) =
        (F.finsetCells \ W.upperCapOwners.biUnion (fun p => (V.nativeCap.footprint p).finsetCells)) \ D.boundary.footprintSupport := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    exact hSet.symm ▸ D.neutral_complement
  have hApart : (J : Set (V.AttachedWideOwner D)).PairwiseDisjoint fun p => (stock p).finsetCells := by
    intro p hp q hq hne
    have h : (C.outer p).SeparatedBy (C.outer q) ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ) := hPair hp hq hne
    exact (h.disjoint_finsetCells (Int.natCast_nonneg _)).mono (C.enclosed p hp).1.finsetCells_subset
      (C.enclosed q hq).1.finsetCells_subset
  obtain ⟨hCharge, hPositive⟩ := capStock_corePeriod_and_restoration M J F.finsetCells (fun p => (stock p).finsetCells) body hApart hSub
    (fun p hp => ((C.enclosed p hp).1.finsetCells_subset.trans (C.enclosed p hp).2.finsetCells_subset)) movie start top
    hInitial (fun p hp => (hPart p hp).2) (fun p hp => (hPart p hp).1)
  rw [hUnion] at hPositive
  refine ⟨?_, hCharge, hPositive⟩
  rw [← hUnion]
  exact Finset.biUnion_subset.mpr (fun p hp =>
    (hSub p hp).trans (Finset.subset_biUnion_of_mem (fun q => (stock q).finsetCells) hp))

theorem exists_positiveAttachedOutwardCap_p2mProof_6a9975c8b1cb (T : UpperCapRecodingWindow S)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) : Nonempty (V.PositiveOutwardCap T (some event)) := by
  obtain ⟨Y⟩ := V.lookahead T
  obtain ⟨D⟩ := V.exists_wideCapArrays
  let F := projectedLatticeBox A movie
  let J := V.attachedWideKeys Y D
  let stock := V.attachedWideBounds Y D event true
  let emit := V.attachedWideEmit Y D
  let reserved := (Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) ∪ D.boundary.footprintSupport
  obtain ⟨C, hPair, hSpan⟩ := V.attachedWide_exists_roster Y D event
  obtain ⟨hNest, hWall, hStock, hNeutral⟩ := V.attachedWide_inner_geometry Y D event
  obtain ⟨hReserved, hCharge, hPositive⟩ := V.attachedWide_stock_restoration Y D event C hPair
  have hEmitRegular {p : ι} (he : emit (.inl (.inl p)) = true) : (kind p).isBaseRun = false := by
    have h : p ∈ Y.wideActive ∧ (kind p).isBaseRun = false := of_decide_eq_true he
    exact h.2
  have hWidth (p : V.AttachedWideOwner D) (hp : p ∈ J) (he : emit p = true) (j : Fin 3) :
      (min U.early.minimum U.scale : ℕ) ≤ (stock p).upper j - (stock p).lower j := by
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact (Int.ofNat_le.mpr (min_le_left _ _)).trans (Y.wideNativeInner_fat V.geom L.wideCap.reach p
        (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)) j)
    · cases he
    · cases he
    · exact (Int.ofNat_le.mpr (min_le_right _ _)).trans (V.wideCapArray_fat D p j)
  have hEmittingWall (p : V.AttachedWideOwner D) (hp : p ∈ J) (he : emit p = true) (j : Fin 3) :
      (U.cap.capPad : ℤ) ≤ (stock p).upper j - (stock p).lower j :=
    (Int.ofNat_le.mpr (le_min U.wide_cap_pad_physical U.wide_cap_pad_scale)).trans (hWidth p hp he j)
  have hThin (p : V.AttachedWideOwner D) (hp : p ∈ J) (he : emit p = true) (j : Fin 3) :
      (2 * max U.cap.capGuard U.cap.aperture : ℕ) + 2 * (U.cap.aperture : ℤ) + 2 * (M : ℤ) ≤
        (stock p).upper j - (stock p).lower j := by
    have h := (Int.ofNat_le.mpr (le_min U.wide_cap_physical U.wide_cap_scale)).trans (hWidth p hp he j)
    exact_mod_cast h
  have hUnpin (p : V.AttachedWideOwner D) (hp : p ∈ J) (he : emit p = true) (j : Fin 3) :
      (stock p).lower j ≠ F.lower j ∨ (stock p).upper j ≠ F.upper j := by
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · have hr := hEmitRegular he
      have hInner : Y.wideNativeInner L.wideCap.reach p = Y.wideNativeBase p := by
        cases h : kind p with
        | bounded | movieLong => simp [UpperCapLookahead.wideNativeInner, h]
        | baseRun a ha => simp [h, DirectionalHoleKind.isBaseRun] at hr
      have hs := Y.wideNativeBase_regular_short V.geom p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)) hr j
      have hExp := V.expansion.trans L.expansion_eq
      have hReach := L.lookReach_eq
      have hBound : (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse) : ℕ) ≤ (L.lookReach : ℤ) := by
        exact Int.ofNat_le.mpr (by rw [hExp, hReach]; exact le_max_right _ _)
      have hA := L.wide_cap_ambient_full.trans (L.machine.scheduleAmbient.trans V.size_le)
      have hWide := (Int.ofNat_le.mpr hA).trans (V.ambient (movie.succAbove j))
      have hStrict : 0 < L.wideCap.spacing := by
        rw [L.wideCap_eq]
        exact Nat.mul_pos (by omega) (Nat.zero_lt_of_lt (Nat.lt_add_of_pos_right M.pos))
      have hStrictZ : (0 : ℤ) < L.wideCap.spacing := Int.natCast_pos.mpr hStrict
      change (Y.wideNativeInner L.wideCap.reach p).lower j ≠ F.lower j ∨
        (Y.wideNativeInner L.wideCap.reach p).upper j ≠ F.upper j
      rw [hInner]
      push_cast at hWide
      change _ ≤ F.upper j - F.lower j at hWide
      by_contra! hn
      omega
    · cases he
    · cases he
    · have ha := V.wideCapArray_nested D p j
      have hg := V.grid.roomNested (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top) j
      have hLower : V.grid.machine.lower j ≤ (arrayFootprint movie (D.atom p) U.scale).lower j := hg.1.trans ha.1
      have hw := V.grid.wall j
      have hMargin : (0 : ℤ) < L.machine.spatial.outerMargin :=
        Int.ofNat_lt.mpr ((Nat.succ_pos _).trans_le L.wide_cap_wall_full)
      change F.lower j + (L.machine.spatial.outerMargin : ℤ) ≤ V.grid.machine.lower j ∧ _ at hw
      exact Or.inl (by change (arrayFootprint movie (D.atom p) U.scale).lower j ≠ F.lower j; omega)
  have hFace (p : V.AttachedWideOwner D) (hp : p ∈ J) (he : emit p = true) (j : Fin 3) :
      ∃ b : Bool, (j, b) ∈ availableFaces (C.outer p) (stock p) := by
    have hShoulder : (0 : ℤ) < L.wideCap.collarMargin := by
      exact Int.natCast_pos.mpr ((Nat.mul_pos (by decide : 0 < 4) M.pos).trans_le
        ((Nat.le_add_left _ _).trans L.wide_cap_collar_stock))
    rcases hUnpin p hp he j with hl | hu
    · refine ⟨false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change (C.outer p).lower j < (stock p).lower j
      have h := (C.lower_pad p hp j).resolve_left (fun hs => hl hs.2)
      change (L.wideCap.collarMargin : ℤ) ≤ (stock p).lower j - (C.outer p).lower j ∧ _ at h
      omega
    · refine ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change (stock p).upper j < (C.outer p).upper j
      have h := (C.upper_pad p hp j).resolve_left (fun hs => hu hs.2)
      change (L.wideCap.collarMargin : ℤ) ≤ (C.outer p).upper j - (stock p).upper j ∧ _ at h
      omega
  obtain ⟨Q, _⟩ := V.exists_positiveCapCatalogue_of_roster J stock C emit (V.attachedWideKeys_card Y D)
    hStock hEmittingWall hThin hFace hNeutral hSpan hPair hCharge reserved hReserved hPositive
  have hArrayPhysical : Disjoint D.boundary.footprintSupport (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) := by
    rw [show (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) = _ from Y.physical_exact]
    exact Finset.disjoint_left.mpr (fun _ hu hv => (Finset.mem_sdiff.mp (D.subset_core hu)).2 hv)
  refine V.exists_positiveOutward_from_spacedCatalogue T (some event) Y D J stock Q L.cap_array_budget hArrayPhysical ?_ ?_ ?_ ?_ ?_
  · intro p hp
    let q : ι := Sum.elim id id p
    have hAct := W.upperCapOwners_mem p hp
    have hKey : q ∈ Y.wideNativeKeys := Finset.mem_union_left _ hAct
    refine ⟨.inl (.inl q), Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hKey), ?_⟩
    have hn := (Y.wideNativeInner_nested V.geom L.wideCap.reach q hKey).1
    rw [Y.wideNativeActive_exact q hAct] at hn
    exact hn
  · intro p _
    let q := Y.wideOwnerMap p.val
    have hKey := Y.wideOwnerMap_mem p.val p.property
    refine ⟨.inl (.inl q), Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hKey), ?_⟩
    intro j
    have hExp := V.expansion.trans L.expansion_eq
    have ha : L.capWidth + 4 * L.D.capCoarse + W.expansion ≤ L.lookReach := by
      rw [hExp, L.lookReach_eq]
      exact le_max_left _ _
    have hc : max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse) ≤ L.lookReach := by
      rw [hExp, L.lookReach_eq]
      exact le_max_right _ _
    have h := Y.wideOwnerMap_growth ha hc p.val p.property j
    have hs := (Y.wideNativeOriginal_nested V.geom q hKey).1 j
    have hi := (Y.wideNativeInner_nested V.geom L.wideCap.reach q hKey).1 j
    change (Y.wideNativeInner L.wideCap.reach q).lower j - (Y.chart.outer p.val).lower j ≤ (L.lookReach : ℤ) ∧
      (Y.chart.outer p.val).upper j - (Y.wideNativeInner L.wideCap.reach q).upper j ≤ (L.lookReach : ℤ)
    change (projectedLatticeBox (B q) movie).lower j - (Y.chart.outer p.val).lower j ≤ _ ∧
      (Y.chart.outer p.val).upper j - (projectedLatticeBox (B q) movie).upper j ≤ _ at h
    omega
  · intro p hp
    obtain ⟨q, he⟩ := D.exhaust p hp
    refine ⟨.inr (.inr q), Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)), ?_⟩
    rw [he]
    exact fun j => ⟨le_rfl, arrayFootprint_ordered _ _ _ _, le_rfl⟩
  · intro j
    refine ⟨.inl (.inr j), Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)), ?_⟩
    exact fun k => ⟨le_rfl, ((C.enclosed _ (Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)))).1 k).2.1, le_rfl⟩
  · intro event' he r
    cases he
    refine ⟨.inr (.inl r), Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)), ?_⟩
    exact fun k => ⟨le_rfl, ((C.enclosed _ (Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)))).1 k).2.1, le_rfl⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveAttachedOutwardCap_p2mProof_6a9975c8b1cb := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveAttachedOutwardCap_p2mProof_6a9975c8b1cb
