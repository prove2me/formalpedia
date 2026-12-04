-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.uniformEventInputs_from_reflectedActualSubband
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:12:49.591108+00:00
-- url     : https://prove2.me/submissions/e20b12f6-e488-43c4-8a80-8076314ff48c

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_a4.hex_6e.Def_RectangleTilingsLiteralStageLimits
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Theorems.hex_78.hex_0f.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_eventSubbandWrapped_readback
import Theorems.hex_c6.hex_f2.Thm_ContinuousRectangleTilings_actualNativeSlice_charge_eq_ambient
import Theorems.hex_9d.hex_ad.Thm_ContinuousRectangleTilings_LiteralCohortTags_cohortPrefixBase_charge_zero_of_adjacentSlices

/-!
# Exact projected charge at literal slice heights

The normal exponent remains an integer Laurent exponent. Only the
transverse coefficients are reduced modulo the projected tile ideal.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

























section Footprints

variable {ι : Type*}







theorem projectedRegionSlice_extrudedRegion_biUnion (i : Fin 4) (z : ℤ)
    (ports : Finset ι) (start : ι → ℤ) (len : ι → ℕ) (base : ι → Finset (Site 3)) :
    projectedRegionSlice i z (ports.biUnion (fun r => extrudedRegion i (start r) (len r) (base r))) =
      (activeProjectedPorts ports start len z).biUnion base := by
  ext v
  simp only [mem_projectedRegionSlice, Finset.mem_biUnion, activeProjectedPorts, Finset.mem_filter]
  constructor
  · rintro ⟨r, hr, hv⟩
    have h := (mem_projectedRegionSlice_extrudedRegion i (start r) z (len r) (base r) v).mp
      ((mem_projectedRegionSlice i z _ v).mpr hv)
    exact ⟨r, ⟨hr, h.1⟩, h.2⟩
  · rintro ⟨r, ⟨hr, hz⟩, hv⟩
    exact ⟨r, hr, (mem_projectedRegionSlice i z _ v).mp
      ((mem_projectedRegionSlice_extrudedRegion i (start r) z (len r) (base r) v).mpr ⟨hz, hv⟩)⟩





end Footprints

end ContinuousRectangleTilings

end

/-!
# Open-corner absorption arenas

The two actual terminals of a hole use disjoint open arms. The
orientation can change independently on each base coordinate, allowing
literal contact at mixed upper and lower outer faces.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

















namespace OpenCornerArenas















end OpenCornerArenas









theorem openCornerArenas_recovers_footprint (F : HalfOpenLatticeBox 3) (reverse : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hf : ∀ j, F.upper j - F.lower j = (f j : ℤ)) :
    (openCornerArenas (openCornerAnchor F reverse) reverse f L).footprint = F := by
  have he : (![f 0, f 1, f 2] : Site 3) = fun j => (f j : ℤ) := by
    funext j
    fin_cases j <;> rfl
  change openCornerBox (openCornerAnchor F reverse) reverse ![0, 0, 0]
    (![f 0, f 1, f 2] : Site 3) = F
  rw [he]
  apply HalfOpenLatticeBox.ext <;> funext j
  · have h := hf j
    have hZero : (![0, 0, 0] : Site 3) j = 0 := by fin_cases j <;> rfl
    cases hr : reverse j
    · simp [openCornerBox, openCornerAnchor, hr, hZero]
    · simp [openCornerBox, openCornerAnchor, hr]
      omega
  · have h := hf j
    have hZero : (![0, 0, 0] : Site 3) j = 0 := by fin_cases j <;> rfl
    cases hr : reverse j
    · simp [openCornerBox, openCornerAnchor, hr]
      omega
    · simp [openCornerBox, openCornerAnchor, hr, hZero]













































end ContinuousRectangleTilings

end

/-! Literal port inventories retaining protected widths and actual row sources. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical



theorem projectedLatticeBox_reflect_movie (B : HalfOpenLatticeBox 4) (movie : Fin 4) (center : ℤ) :
    projectedLatticeBox (B.reflect movie center) movie = projectedLatticeBox B movie := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [projectedLatticeBox, Fin.removeNth, HalfOpenLatticeBox.reflect]



end ContinuousRectangleTilings.ProjectedArray

end

/-! Mixed native holes and actual complete run wrappers retain the
original owner labels and form a disjoint family. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
    (R : ScheduledMovieRealization S)











/-- Raw owner disjointness suffices: no assumption about a separately
supplied mixed family is needed. -/
theorem physicalBox_pairwise
    (hRaw : (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells)) :
    (I : Set ι).PairwiseDisjoint (fun p => (R.physicalBox p).finsetCells) := by
  intro p hp q hq hpq
  change Disjoint (R.physicalBox p).finsetCells (R.physicalBox q).finsetCells
  cases hrp : (kind p).isBaseRun <;> cases hrq : (kind q).isBaseRun
  · rw [R.physicalBox_eq_native p hrp, R.physicalBox_eq_native q hrq]
    exact hRaw hp hq hpq
  · rw [R.physicalBox_eq_native p hrp, R.physicalBox_eq_run ⟨q, hq, hrq⟩]
    exact (R.run_avoids_physical ⟨q, hq, hrq⟩ p hp (Ne.symm hpq)).symm
  · rw [R.physicalBox_eq_run ⟨p, hp, hrp⟩, R.physicalBox_eq_native q hrq]
    exact R.run_avoids_physical ⟨p, hp, hrp⟩ q hq hpq
  · rw [R.physicalBox_eq_run ⟨p, hp, hrp⟩, R.physicalBox_eq_run ⟨q, hq, hrq⟩]
    exact R.run_disjoint (fun h => hpq (congrArg Subtype.val h))







end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Join the two actual outside pieces to the exact collector and
restore whole scheduled runs across their shared cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem wrappedPhysical_subset_ambient (hRaw : ∀ p ∈ I, (B p).IsNestedIn A) :
    W.wrappedPhysical ⊆ A.finsetCells := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  cases hr : (kind p).isBaseRun
  · exact (hRaw p hp).finsetCells_subset (by simpa [physicalBox, hr] using hu)
  · have he : W.physicalBox p = (W.packet ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
    rw [he] at hu
    exact (W.packet ⟨p, hp, hr⟩).geometry.in_ambient.finsetCells_subset hu



end ContinuousRectangleTilings.ScheduledMovieRealization

/-! Run wrapping preserves the projected charge at every exact movie
slice, even when a wrapper is present before the original run starts. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem ScheduledRunFootprint.original_projected_neutral
    {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M bottom top expansion : ℕ} {band : EventInterval}
    (F : ScheduledRunFootprint A B movie normal M bottom top expansion band) (hne : normal ≠ movie)
    (M₁ : ℕ+) (hEq : (M₁ : ℕ) = M) (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ M) :
    finiteRegionCharge (deleteAxisPalette P movie) (projectedLatticeBox B movie).finsetCells = 0 := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
  have hMQ (T : Box 3) (hT : T ∈ deleteAxisPalette P movie) (j : Fin 3) : (T j : ℕ) ∣ (M₁ : ℕ) := by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    rw [hEq]
    exact hM U hU (movie.succAbove j)
  apply (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M₁ hMQ
    (projectedLatticeBox B movie) (fun j => (F.geometry.contains_hole (movie.succAbove j)).2.1) k
  change ((M₁ : ℕ) : ℤ) ∣ B.upper (movie.succAbove k) - B.lower (movie.succAbove k)
  rw [hEq, hk, ← F.geometry.normal_exact.1, ← F.geometry.normal_exact.2]
  exact F.periodic_base normal hne

private theorem projectedRegionSlice_biUnion_charge {Q : Finset (Box 3)} {α : Type}
    (movie : Fin 4) (z : ℤ) (I : Finset α) (U : α → Finset (Site 4))
    (hU : (I : Set α).PairwiseDisjoint U) :
    finiteRegionCharge Q (projectedRegionSlice movie z (I.biUnion U)) =
      ∑ p ∈ I, finiteRegionCharge Q (projectedRegionSlice movie z (U p)) := by
  have h := show projectedRegionSlice movie z (I.biUnion U) =
      I.biUnion (fun p => projectedRegionSlice movie z (U p)) from by
    ext v
    simp only [mem_projectedRegionSlice, Finset.mem_biUnion]
  rw [h]
  unfold finiteRegionCharge
  apply Finset.sum_biUnion
  intro p hp q hq hpq
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact Finset.disjoint_left.mp (hU hp hq hpq) ((mem_projectedRegionSlice _ _ _ _).mp hv)
    ((mem_projectedRegionSlice _ _ _ _).mp hw)

private theorem projectedRegionSlice_charge_zero_of_box {Q : Finset (Box 3)}
    (movie : Fin 4) (z : ℤ) (B : HalfOpenLatticeBox 4)
    (hQ : finiteRegionCharge Q (projectedLatticeBox B movie).finsetCells = 0) :
    finiteRegionCharge Q (projectedRegionSlice movie z B.finsetCells) = 0 := by
  rw [← runGeometryCells_eq_finsetCells_palette]
  by_cases hz : B.lower movie ≤ z ∧ z < B.upper movie
  · rw [projectedRegionSlice_box _ _ _ hz]
    exact hQ
  · rw [projectedRegionSlice_box_empty _ _ _ hz]
    simp only [finiteRegionCharge, Finset.sum_empty]

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (R : ScheduledMovieRealization S)

theorem wrappedProjectedSlice_charge_eq_raw (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells) (z : ℤ) :
    finiteRegionCharge (deleteAxisPalette P movie) (projectedRegionSlice movie z R.wrappedPhysical) =
      finiteRegionCharge (deleteAxisPalette P movie) (projectedRegionSlice movie z R.rawPhysical) := by
  let Q := deleteAxisPalette P movie
  change finiteRegionCharge Q (projectedRegionSlice movie z (I.biUnion fun p => (R.physicalBox p).finsetCells)) =
    finiteRegionCharge Q (projectedRegionSlice movie z (I.biUnion fun p => (B p).finsetCells))
  rw [projectedRegionSlice_biUnion_charge movie z I _ (R.physicalBox_pairwise hRaw),
    projectedRegionSlice_biUnion_charge movie z I _ hRaw]
  apply Finset.sum_congr rfl
  intro p hp
  change finiteRegionCharge Q (projectedRegionSlice movie z (R.physicalBox p).finsetCells) =
    finiteRegionCharge Q (projectedRegionSlice movie z (B p).finsetCells)
  cases hr : (kind p).isBaseRun
  · rw [R.physicalBox_eq_native p hr]
  · let q : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
    have hqr : R.physicalBox p = (R.runFootprint q).reserve := R.physicalBox_eq_run q
    have hReserve := projectedRegionSlice_charge_zero_of_box movie z (R.runFootprint q).reserve
      ((R.runFootprint q).projected_neutral hP hM)
    have hOriginal := projectedRegionSlice_charge_zero_of_box movie z (B p)
      ((R.runFootprint q).original_projected_neutral (physicalRunAxis q).property M rfl hP hM)
    rw [hqr, hReserve, hOriginal]

theorem projectedSlice_wrappedResidual_charge_zero (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ R.rawPhysical) = 0) (z : ℤ) :
    finiteRegionCharge (deleteAxisPalette P movie)
      (projectedRegionSlice movie z (A.finsetCells \ R.wrappedPhysical)) = 0 := by
  have hAWrap := R.wrappedPhysical_subset_ambient hNest
  have hSub {U : Finset (Site 4)} (hU : U ⊆ A.finsetCells) :
      projectedRegionSlice movie z U ⊆ projectedRegionSlice movie z A.finsetCells := by
    intro u hu
    exact (mem_projectedRegionSlice _ _ _ _).mpr (hU ((mem_projectedRegionSlice _ _ _ _).mp hu))
  have hRawSlice := finiteRegionCharge_projectedSlice_eq_zero P movie z _ hZero
  rw [projectedRegionSlice_sdiff, finiteRegionCharge_sdiff_of_subset _ _ _
    (hSub (R.raw_subset_wrapped.trans hAWrap))] at hRawSlice
  rw [projectedRegionSlice_sdiff, finiteRegionCharge_sdiff_of_subset _ _ _ (hSub hAWrap),
    R.wrappedProjectedSlice_charge_eq_raw hP hM hRaw]
  exact hRawSlice

end ScheduledMovieRealization

end ContinuousRectangleTilings

/-! A complete realized wrapper has the literal final projected slice of its event band. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- At the last lattice height, the clipped event holes are exactly
the stationary footprints and the literal parked native footprint
family. This handles top-contact originals without trimming a tiling. -/
theorem finalBandResidual_slice_eq {ι : Type}
    (movie : Fin 4) (A : HalfOpenLatticeBox 4) (wrapped : Finset (Site 4))
    (S : Finset ι) (start : ℤ) (height : ℕ) (hHeight : 0 < height)
    (level : ι → ℤ) (len : ι → ℕ) (F : ι → Finset (Site 3))
    (stationary : Finset (Site 3)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let top := start + (height : ℤ)
    A.lower movie ≤ top - 1 ∧ top - 1 < A.upper movie →
    wrapped ∩ extrudedRegion movie start height base =
      physicalBandPunctures S movie start height level len F ∪ extrudedRegion movie start height stationary →
    projectedRegionSlice movie (top - 1) (A.finsetCells \ wrapped) =
      base \ ((parkedBandPorts S start height level len).biUnion F ∪ stationary) := by
  classical
  intro base top hA hClip
  let z := top - 1
  let inside (x : Site 3) : Site 4 := movie.insertNth z x
  have hTime : start ≤ z ∧ z < start + (height : ℤ) := by
    have hPos := Int.natCast_pos.mpr hHeight
    dsimp [z, top]
    omega
  have hPhysical (x : Site 3) :
      inside x ∈ physicalBandPunctures S movie start height level len F ↔
        x ∈ (parkedBandPorts S start height level len).biUnion F := by
    simp only [physicalBandPunctures, Finset.mem_biUnion, Finset.mem_inter, mem_extrudedRegion, inside,
      Fin.insertNth_apply_same, Fin.removeNth_insertNth, parkedBandPorts, Finset.mem_filter]
    constructor
    · rintro ⟨p, hp, ⟨hl, hu, hx⟩, _⟩
      have hh : (0 : ℤ) ≤ (len p : ℤ) := Int.natCast_nonneg _
      change level p ≤ start + (height : ℤ) - 1 at hl
      change start + (height : ℤ) - 1 < level p + (len p : ℤ) at hu
      exact ⟨p, ⟨hp, by omega, by omega, by omega⟩, hx⟩
    · rintro ⟨p, ⟨hp, hpL, hl, hu⟩, hx⟩
      refine ⟨p, hp, ⟨?_, ?_, hx⟩, hTime.1, hTime.2, hx⟩
      · change level p ≤ start + (height : ℤ) - 1
        omega
      · change start + (height : ℤ) - 1 < level p + (len p : ℤ)
        omega
  have hAmbient (x : Site 3) : inside x ∈ A.finsetCells ↔ x ∈ base := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · intro h j
      simpa only [inside, Fin.insertNth_apply_succAbove] using h (movie.succAbove j)
    · intro h j
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · simpa only [inside, Fin.insertNth_apply_same] using hA
      · simpa only [inside, Fin.insertNth_apply_succAbove] using h k
  have hWrapped (x : Site 3) (hx : x ∈ base) :
      inside x ∈ wrapped ↔ x ∈ (parkedBandPorts S start height level len).biUnion F ∪ stationary := by
    have hBand : inside x ∈ extrudedRegion movie start height base := by
      simpa only [mem_extrudedRegion, inside, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using
        And.intro hTime.1 (And.intro hTime.2 hx)
    have hh := congrArg (fun U : Finset (Site 4) => inside x ∈ U) hClip
    simpa only [Finset.mem_inter, hBand, and_true, Finset.mem_union, hPhysical, mem_extrudedRegion, inside,
      Fin.insertNth_apply_same, Fin.removeNth_insertNth, hTime.1, hTime.2, true_and] using Iff.of_eq hh
  ext x
  rw [mem_projectedRegionSlice, Finset.mem_sdiff, Finset.mem_sdiff]
  change (inside x ∈ A.finsetCells ∧ inside x ∉ wrapped) ↔ _
  rw [hAmbient]
  exact and_congr_right fun hx => not_congr (hWrapped x hx)

end ContinuousRectangleTilings.LiteralCohortTags

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open LiteralCohortTags

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}



end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Read the literal original footprint and periodic carrier from each actual native enclosure. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags





theorem openCornerCarrier_charge_zero_for_periodic_lengths
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ+)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (hPeriod : (M : ℕ) ∣ L 1) :
    finiteRegionCharge Q (openCornerArenas a s f L).carrier.finsetCells = 0 := by
  apply hQ.latticeBoxCharge_zero_of_one_multiple_side_three M hM _ _ 1
  · change (M : ℤ) ∣ (openCornerBox a s ![0, 0, 0] ![(f 0 : ℤ), (L 1 : ℤ), (L 2 : ℤ)]).upper 1 -
      (openCornerBox a s ![0, 0, 0] ![(f 0 : ℤ), (L 1 : ℤ), (L 2 : ℤ)]).lower 1
    rw [openCornerBox_width]
    simpa using Int.natCast_dvd_natCast.mpr hPeriod
  · intro j
    apply sub_nonneg.mp
    change (0 : ℤ) ≤ (openCornerBox a s ![0, 0, 0] ![(f 0 : ℤ), (L 1 : ℤ), (L 2 : ℤ)]).upper j -
      (openCornerBox a s ![0, 0, 0] ![(f 0 : ℤ), (L 1 : ℤ), (L 2 : ℤ)]).lower j
    rw [openCornerBox_width]
    fin_cases j <;> simp

end ContinuousRectangleTilings

end

/-! Earlier actual outputs can be held in the projected event exterior without changing its charge. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- A stored boundary retains the union of the actual tiled array
footprints. The heights have no effect on this projected tiling. -/
theorem ProjectedArray.ArrayBoundary.footprintSupport_positive
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} (A : ArrayBoundary P movie scale) :
    FiniteRegionTiling (deleteAxisPalette P movie) A.footprintSupport := by
  unfold ArrayBoundary.footprintSupport
  apply FiniteRegionTiling.biUnion
  · intro p hp q hq hn
    exact A.disjoint hp hq hn
  · intro p _
    exact arrayFootprint_positive movie (A.atom p) scale

/-- The literal stationary footprint of each parked clip is neutral
in the movie-deleted palette by its inherited nonmovie period. -/
theorem PeriodicMovieClip.footprint_projectedCharge_zero
    {P : Finset (Box 4)} {movie : Fin 4} {M : ℕ+}
    (C : PeriodicMovieClip M movie) (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    finiteRegionCharge (deleteAxisPalette P movie) C.footprint.finsetCells = 0 := by
  have hSides (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hR
    exact hM B hB (movie.succAbove j)
  exact (hP.deleteAxisPalette movie).latticeBoxCharge_zero_of_one_multiple_side_three M hSides
    C.footprint C.ordered C.normal C.periodic

/-- The next event may preserve its already allocated parked lanes
and live array support. Removing these actual disjoint supports leaves
the same projected neutrality of the available region. -/
theorem eventAvailable_projectedCharge_zero_with_history
    {P : Finset (Box 4)} {movie : Fin 4} {M : ℕ+} {scale : ℕ}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (stored : ArrayBoundary P movie scale) {κ : Type}
    (I : Finset κ) (clips : κ → PeriodicMovieClip M movie)
    (base excluded : Finset (Site 3))
    (hZero : finiteRegionCharge (deleteAxisPalette P movie) (base \ excluded) = 0)
    (hPair : (I : Set κ).PairwiseDisjoint fun p => (clips p).footprint.finsetCells) :
    let lanes := I.biUnion fun p => (clips p).footprint.finsetCells
    Disjoint stored.footprintSupport lanes →
    stored.footprintSupport ∪ lanes ⊆ base \ excluded →
    finiteRegionCharge (deleteAxisPalette P movie) (base \ (excluded ∪ (stored.footprintSupport ∪ lanes))) = 0 := by
  intro lanes hClear hFit
  let Q := deleteAxisPalette P movie
  have hLane : finiteRegionCharge Q lanes = 0 := by
    change finiteRegionCharge Q (I.biUnion fun p => (clips p).footprint.finsetCells) = 0
    rw [finiteRegionCharge_biUnion_disjoint _ _ _ hPair]
    exact Finset.sum_eq_zero fun p _ => (clips p).footprint_projectedCharge_zero hP hM
  have hAll :
      finiteRegionCharge Q (stored.footprintSupport ∪ lanes) = 0 := by
    rw [finiteRegionCharge_union _ _ _ hClear, stored.footprintSupport_positive.charge_eq_zero, hLane, add_zero]
  have hEq : base \ (excluded ∪ (stored.footprintSupport ∪ lanes)) =
      (base \ excluded) \ (stored.footprintSupport ∪ lanes) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hEq, finiteRegionCharge_sdiff_of_subset _ _ _ hFit, hZero, hAll, sub_zero]

end ContinuousRectangleTilings

end

/-! Reflect the whole compiled event into a literal backward interface. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

namespace LiteralCohortTags



/-- The reflected physical band has exactly the reflected original holes,
with literal clipped times and unchanged projected footprints. -/
theorem physicalBandPunctures_reflect {ι : Type} (S : Finset ι) (movie : Fin 4)
    (center start : ℤ) (H : ℕ) (level : ι → ℤ) (len : ι → ℕ) (F : ι → Finset (Site 3)) :
    reflectRegion movie center (physicalBandPunctures S movie start H level len F) =
      physicalBandPunctures S movie (center - (start + (H : ℤ))) H
        (fun p => center - (level p + (len p : ℤ))) len F := by
  unfold physicalBandPunctures
  rw [reflectRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro t _
  have hInter (U V : Finset (Site 4)) : reflectRegion movie center (U ∩ V) =
      reflectRegion movie center U ∩ reflectRegion movie center V := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  rw [hInter, reflectRegion_movie_extruded, reflectRegion_movie_extruded]

end LiteralCohortTags

namespace ProjectedArray.PositiveArrayStage



end ProjectedArray.PositiveArrayStage

end ContinuousRectangleTilings

end

/-! Read the reflected event from the same actual scheduled realization. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings



namespace ScheduledMovieRealization

open LiteralCohortTags ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}

/-- The same realization supplies reflected literal slot charges and
the true physical mask for the reverse event. The reflected coordinates
are based on the two exact endpoints of this original subband. -/
theorem uniformEventInputs_from_reflectedActualSubband_p2mProof_ff5e1492b574 {scale : ℕ} {κ : Type}
    (R : ScheduledMovieRealization S) (hP : ContinuousRectangleTilings.TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ R.rawPhysical) = 0)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.ordered)
    (sub : EventInterval) (hSub : (S.band C).lower ≤ sub.lower ∧ sub.upper ≤ (S.band C).upper)
    (hSubPos : sub.lower < sub.upper)
    (minimum clearance : ℕ)
    (hGeom : ∀ i ∈ I, DirectionalHoleAdmissible A (B i) movie M minimum maxWidth clearance (kind i))
    (held : ArrayBoundary P movie scale) (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
    (side : ι → Fin 3 → Bool) (L : ι → Fin 3 → ℕ) :
    let J := regularPhysicalMovieBandInventory I B movie kind sub
    let center := sub.lower + sub.upper
    let oldLevel (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := center - (oldLevel p + (len p : ℤ))
    let Fbox (p : ι) := projectedLatticeBox (B p) movie
    let f (p : ι) (j : Fin 3) := ((Fbox p).upper j - (Fbox p).lower j).toNat
    let anchor (p : ι) := openCornerAnchor (Fbox p) (side p)
    let arena (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (arena p).footprint.finsetCells
    let carrier (p : ι) := (arena p).carrier.finsetCells
    let base := (projectedLatticeBox A movie).finsetCells
    let lanes := clipIndex.biUnion (fun p => (clips p).footprint.finsetCells)
    let station := R.eventRunStationary C ∪ (held.footprintSupport ∪ lanes)
    let parked := (parkedBandPorts J sub.lower sub.width level len).biUnion F ∪ station
    (∀ p ∈ J, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
    (J : Set ι).PairwiseDisjoint carrier →
    (clipIndex : Set κ).PairwiseDisjoint (fun p => (clips p).footprint.finsetCells) →
    Disjoint held.footprintSupport lanes →
    held.footprintSupport ∪ lanes ⊆ base \ ((parkedBandPorts J sub.lower sub.width level len).biUnion F ∪
      R.eventRunStationary C) →
    (∀ p ∈ J, F p = (Fbox p).finsetCells) ∧
    (∀ p ∈ J, (arena p).Partitions) ∧
    (∀ p ∈ J, 0 < len p ∧ level p < sub.lower + (sub.width : ℤ) ∧ sub.lower < level p + (len p : ℤ)) ∧
    finiteRegionCharge (deleteAxisPalette P movie) (base \ parked) = 0 ∧
    (∀ z : Cut J level len sub.lower (sub.lower + (sub.width : ℤ)),
      finiteRegionCharge (deleteAxisPalette P movie)
        (cohortPrefixBase J level len sub.lower (sub.lower + (sub.width : ℤ)) F carrier z) = 0) ∧
    (physicalBandPunctures J movie sub.lower sub.width level len F ∪
      extrudedRegion movie sub.lower sub.width station) =
      reflectRegion movie center ((R.wrappedPhysical ∩ extrudedRegion movie sub.lower sub.width base) ∪
        extrudedRegion movie sub.lower sub.width (held.footprintSupport ∪ lanes)) := by
  classical
  intro J center oldLevel len level Fbox f anchor arena F carrier base lanes station parked
    hPer hCarrier hClipPair hHistoryDis hHistory
  have hNest : ∀ p ∈ I, (B p).IsNestedIn A := fun p hp => (hGeom p hp).nested
  have hJI (p : ι) (hp : p ∈ J) : p ∈ I := ((mem_regularPhysicalMovieBandInventory I B movie kind sub p).mp hp).1.1
  have hFoot (p : ι) (hp : p ∈ J) : F p = (Fbox p).finsetCells := by
    apply congrArg HalfOpenLatticeBox.finsetCells
    exact openCornerArenas_recovers_footprint _ _ _ _ (fun j =>
      (Int.toNat_of_nonneg (sub_nonneg.mpr ((hNest p (hJI p hp) (movie.succAbove j)).2.1))).symm)
  have hParts (p : ι) (hp : p ∈ J) : (arena p).Partitions :=
    openCornerArenas_partitions _ _ _ _ (fun j => (hPer p hp j).1)
  have ht : sub.lower + (sub.width : ℤ) = sub.upper := by rw [sub.width_cast]; ring
  have hCenter : center - (sub.lower + (sub.width : ℤ)) = sub.lower := by dsimp [center]; omega
  have hLen (p : ι) (hp : p ∈ J) : (len p : ℤ) = (B p).upper movie - (B p).lower movie :=
    Int.toNat_of_nonneg (sub_nonneg.mpr ((hNest p (hJI p hp) movie).2.1))
  have hMeet (p : ι) (hp : p ∈ J) : 0 < len p ∧ level p < sub.lower + (sub.width : ℤ) ∧
      sub.lower < level p + (len p : ℤ) := by
    obtain ⟨⟨_, z, hz, hB⟩, _⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind sub p).mp hp
    change (B p).lower movie ≤ z ∧ z < (B p).upper movie at hB
    change sub.lower ≤ z ∧ z < sub.upper at hz
    have h := hLen p hp
    dsimp only [level, oldLevel, center]
    omega
  have hmC : C ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hC
  obtain ⟨hBL, _, hBU, _⟩ := S.band_bounds C hmC
  have hBound : A.lower movie ≤ sub.lower ∧ sub.upper ≤ A.upper movie := by
    have hbot := Int.natCast_nonneg bottom
    have htop := Int.natCast_nonneg top
    exact ⟨by omega, by omega⟩
  have hClip : reflectRegion movie center R.wrappedPhysical ∩
      extrudedRegion movie sub.lower sub.width base =
      physicalBandPunctures J movie sub.lower sub.width level len F ∪
        extrudedRegion movie sub.lower sub.width (R.eventRunStationary C) := by
    have old := R.eventSubbandWrapped_readback C hC sub hSub hNest
    dsimp only at old
    have hPhysical :
        physicalBandPunctures J movie sub.lower sub.width oldLevel len (fun p => (Fbox p).finsetCells) =
        physicalBandPunctures J movie sub.lower sub.width oldLevel len F := by
      apply Finset.biUnion_congr rfl
      intro p hp
      rw [hFoot p hp]
    rw [hPhysical] at old
    have hInter (U V : Finset (Site 4)) :
        reflectRegion movie center (U ∩ V) = reflectRegion movie center U ∩ reflectRegion movie center V := by
      ext x
      simp only [mem_reflectRegion, Finset.mem_inter]
    have hEq := congrArg (reflectRegion movie center) old
    rw [hInter, reflectRegion_union, physicalBandPunctures_reflect, reflectRegion_movie_extruded,
      reflectRegion_movie_extruded, hCenter] at hEq
    exact hEq
  have hLast : finiteRegionCharge (deleteAxisPalette P movie)
      (base \ ((parkedBandPorts J sub.lower sub.width level len).biUnion F ∪ R.eventRunStationary C)) = 0 := by
    let z := sub.lower + (sub.width : ℤ) - 1
    have hPos : 0 < sub.width := by omega
    have hAmbient : (A.reflect movie center).lower movie ≤ z ∧ z < (A.reflect movie center).upper movie := by
      simp only [HalfOpenLatticeBox.reflect, Function.update_self, center, z]
      omega
    have hc : reflectRegion movie center R.wrappedPhysical ∩
        extrudedRegion movie sub.lower sub.width (projectedLatticeBox (A.reflect movie center) movie).finsetCells =
        physicalBandPunctures J movie sub.lower sub.width level len F ∪
          extrudedRegion movie sub.lower sub.width (R.eventRunStationary C) := by
      simpa only [projectedLatticeBox_reflect_movie] using hClip
    have hSlice := finalBandResidual_slice_eq movie (A.reflect movie center) (reflectRegion movie center R.wrappedPhysical)
      J sub.lower sub.width hPos level len F (R.eventRunStationary C) hAmbient hc
    rw [projectedLatticeBox_reflect_movie, ← reflectRegion_box, ← reflectRegion_sdiff,
      projectedRegionSlice_reflect_movie] at hSlice
    rw [← hSlice]
    exact R.projectedSlice_wrappedResidual_charge_zero hP hM hRaw hNest hZero _
  have hCharge : finiteRegionCharge (deleteAxisPalette P movie) (base \ parked) = 0 := by
    have q := eventAvailable_projectedCharge_zero_with_history hP hM held clipIndex clips base
      ((parkedBandPorts J sub.lower sub.width level len).biUnion F ∪ R.eventRunStationary C)
      hLast hClipPair hHistoryDis hHistory
    simpa only [parked, station, lanes, Finset.union_assoc] using q
  have hQM : ∀ T ∈ deleteAxisPalette P movie, ∀ j, (T j : ℕ) ∣ (M : ℕ) := by
    intro T hT j
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    exact hM U hU (movie.succAbove j)
  have hCCharge (p : ι) (hp : p ∈ J) :
      finiteRegionCharge (deleteAxisPalette P movie) (carrier p) = 0 :=
    openCornerCarrier_charge_zero_for_periodic_lengths (hP.deleteAxisPalette movie) M hQM
      (anchor p) (side p) (f p) (L p) (hPer p hp 1).2
  have hAt (z : ℤ) (hz : sub.lower ≤ z ∧ z < sub.lower + (sub.width : ℤ)) :
      finiteRegionCharge (deleteAxisPalette P movie) ((activeProjectedPorts J level len z).biUnion F) =
        finiteRegionCharge (deleteAxisPalette P movie) base := by
    let old := center - 1 - z
    have ho : sub.lower ≤ old ∧ old < sub.upper := by dsimp [old, center]; omega
    have hRawSlice := actualNativeSlice_charge_eq_ambient hP (M : ℕ) minimum maxWidth clearance hM
      A I B movie kind sub old ⟨hBound.1.trans ho.1, ho.2.trans_le hBound.2⟩ ho hGeom hRaw hZero
    dsimp only at hRawSlice
    rw [projectedRegionSlice_extrudedRegion_biUnion] at hRawSlice
    have hActive : activeProjectedPorts J level len z = activeProjectedPorts J oldLevel len old := by
      ext p
      simp only [activeProjectedPorts, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hl, hu⟩
        refine ⟨hp, ?_, ?_⟩ <;> dsimp only [level, old] at hl hu ⊢ <;> omega
      · rintro ⟨hp, hl, hu⟩
        refine ⟨hp, ?_, ?_⟩ <;> dsimp only [level, old] at hl hu ⊢ <;> omega
    have hActiveFoot : (activeProjectedPorts J oldLevel len old).biUnion F =
        (activeProjectedPorts J oldLevel len old).biUnion (fun p => (Fbox p).finsetCells) := by
      apply Finset.biUnion_congr rfl
      intro p hp
      exact hFoot p (Finset.mem_filter.mp hp).1
    rw [hActive, hActiveFoot]
    exact hRawSlice
  refine ⟨hFoot, hParts, hMeet, hCharge, ?_, ?_⟩
  · intro z
    have hz := cut_inside J level len sub.lower (sub.lower + (sub.width : ℤ)) z
    exact cohortPrefixBase_charge_zero_of_adjacentSlices J level len sub.lower (sub.lower + (sub.width : ℤ))
      F carrier z (fun p hp => (hParts p hp).footprint_inCarrier) hCCharge hCarrier
      ((hAt (z.val - 1) ⟨by omega, by omega⟩).trans ((hAt z.val ⟨by omega, hz.2⟩).symm))
  · have hInter (U V : Finset (Site 4)) :
        reflectRegion movie center (U ∩ V) = reflectRegion movie center U ∩ reflectRegion movie center V := by
      ext x
      simp only [mem_reflectRegion, Finset.mem_inter]
    have hEx : extrudedRegion movie sub.lower sub.width station =
        extrudedRegion movie sub.lower sub.width (R.eventRunStationary C) ∪
          extrudedRegion movie sub.lower sub.width (held.footprintSupport ∪ lanes) := by
      ext x
      simp only [station, mem_extrudedRegion, Finset.mem_union]
      tauto
    rw [reflectRegion_union, hInter, reflectRegion_movie_extruded, reflectRegion_movie_extruded, hCenter, hClip, hEx]
    ac_rfl

end ScheduledMovieRealization

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.uniformEventInputs_from_reflectedActualSubband_p2mProof_ff5e1492b574 := @ContinuousRectangleTilings.ScheduledMovieRealization.uniformEventInputs_from_reflectedActualSubband_p2mProof_ff5e1492b574
