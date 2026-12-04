-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.uniformEventInputs_from_actualSubband
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:12:30.266621+00:00
-- url     : https://prove2.me/submissions/711701e9-5992-4670-b449-fe8b5bb2f274

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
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
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_b1.hex_d4.Def_RectangleTilingsActualEventCountBudget
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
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

/-- Original global neutrality and the exact clipped wrapper geometry
give the available charge used by the actual event compiler. -/
theorem finalBandAvailable_projectedCharge_zero
    (R : ScheduledMovieRealization S) (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ R.rawPhysical) = 0)
    {κ : Type} (J : Finset κ) (start : ℤ) (height : ℕ) (hHeight : 0 < height)
    (level : κ → ℤ) (len : κ → ℕ) (F : κ → Finset (Site 3))
    (stationary : Finset (Site 3)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let z := start + (height : ℤ) - 1
    A.lower movie ≤ z ∧ z < A.upper movie →
    R.wrappedPhysical ∩ extrudedRegion movie start height base =
      physicalBandPunctures J movie start height level len F ∪ extrudedRegion movie start height stationary →
    finiteRegionCharge (deleteAxisPalette P movie)
      (base \ ((parkedBandPorts J start height level len).biUnion F ∪ stationary)) = 0 := by
  intro base z hz hc
  have hSlice := finalBandResidual_slice_eq movie A R.wrappedPhysical J start height hHeight level len F stationary
    hz hc
  rw [← hSlice]
  exact R.projectedSlice_wrappedResidual_charge_zero hP hM hRaw hNest hZero z

end ContinuousRectangleTilings.ScheduledMovieRealization

end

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





theorem eventSubbandAvailable_projectedCharge_zero (R : ScheduledMovieRealization S)
    (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ R.rawPhysical) = 0)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.ordered)
    (sub : EventInterval) (hSub : (S.band C).lower ≤ sub.lower ∧ sub.upper ≤ (S.band C).upper)
    (hSubPos : sub.lower < sub.upper) :
    let J := regularPhysicalMovieBandInventory I B movie kind sub
    let level (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let F (p : ι) := (projectedLatticeBox (B p) movie).finsetCells
    let base := (projectedLatticeBox A movie).finsetCells
    finiteRegionCharge (deleteAxisPalette P movie)
      (base \ ((parkedBandPorts J sub.lower sub.width level len).biUnion F ∪ R.eventRunStationary C)) = 0 := by
  intro J level len F base
  have hJ : C ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hC
  obtain ⟨hLow, _, hHigh, _⟩ := S.band_bounds C hJ
  have hWidth := sub.width_cast
  have hPos : 0 < sub.width := by omega
  exact R.finalBandAvailable_projectedCharge_zero hP hM hRaw hNest hZero J sub.lower sub.width hPos
    level len F (R.eventRunStationary C) ⟨by omega, by omega⟩ (R.eventSubbandWrapped_readback C hC sub hSub hNest)

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Charge of the actual cohort at each literal internal event cut. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open scoped BigOperators



/-- Every individual cohort of the actual scheduled band has zero
projected charge. Both adjacent slices are compared with the whole
original punctured domain, with its omitted long runs accounted for. -/
theorem actualCohortPrefixBase_charge_zero {P : Finset (Box 4)} {ι : Type}
    (hP : TwoAxisCondition P) (M g0 B0 G : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (band : EventInterval)
    (hBand : A.lower movie ≤ band.lower ∧ band.upper ≤ A.upper movie)
    (hGeom : ∀ i ∈ I, DirectionalHoleAdmissible A (B i) movie M g0 B0 G (kind i))
    (hPair : (I : Set ι).PairwiseDisjoint fun i => (B i).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun i => (B i).finsetCells)) = 0)
    (carrier : ι → Finset (Site 3)) :
    let S := regularPhysicalMovieBandInventory I B movie kind band
    let level (i : ι) := (B i).lower movie
    let len (i : ι) := ((B i).upper movie - (B i).lower movie).toNat
    let F (i : ι) := (projectedLatticeBox (B i) movie).finsetCells
    (∀ p ∈ S, F p ⊆ carrier p) →
    (∀ p ∈ S, finiteRegionCharge (deleteAxisPalette P movie) (carrier p) = 0) →
    (S : Set ι).PairwiseDisjoint carrier →
    ∀ z : Cut S level len band.lower band.upper,
      finiteRegionCharge (deleteAxisPalette P movie)
        (cohortPrefixBase S level len band.lower band.upper F carrier z) = 0 := by
  intro S level len F hF hC hApart z
  have hz := cut_inside S level len band.lower band.upper z
  have adjacent (t : ℤ) (ht : band.lower ≤ t ∧ t < band.upper) :
      finiteRegionCharge (deleteAxisPalette P movie) ((activeProjectedPorts S level len t).biUnion F) =
        finiteRegionCharge (deleteAxisPalette P movie) (projectedLatticeBox A movie).finsetCells := by
    have h := actualNativeSlice_charge_eq_ambient hP M g0 B0 G hM A I B movie kind band t
      ⟨hBand.1.trans ht.1, ht.2.trans_le hBand.2⟩ ht hGeom hPair hZero
    change finiteRegionCharge (deleteAxisPalette P movie)
      (projectedRegionSlice movie t (S.biUnion fun p => extrudedRegion movie (level p) (len p) (F p))) = _ at h
    rwa [projectedRegionSlice_extrudedRegion_biUnion] at h
  apply cohortPrefixBase_charge_zero_of_adjacentSlices S level len band.lower band.upper F carrier z hF hC hApart
  exact (adjacent (z.val - 1) ⟨by omega, by omega⟩).trans (adjacent z.val ⟨hz.1.le, hz.2⟩).symm

end ContinuousRectangleTilings.LiteralCohortTags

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

/-! Apply the uniform event charge inputs to the actual scheduled band and held state. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open LiteralCohortTags ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}

/-- The original scheduled subband supplies the exact charge of every
native slot group and the final available region. Already held arrays
and previously placed periodic lanes retain their literal footprints. -/
theorem uniformEventInputs_from_actualSubband_p2mProof_d76c6a062296 {scale : ℕ} {κ : Type}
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
    let level (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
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
      (R.wrappedPhysical ∩ extrudedRegion movie sub.lower sub.width base) ∪
        extrudedRegion movie sub.lower sub.width (held.footprintSupport ∪ lanes) := by
  classical
  intro J level len Fbox f anchor arena F carrier base lanes station parked hPer hCarrier hClipPair hHistoryDis hHistory
  have hNest : ∀ p ∈ I, (B p).IsNestedIn A := fun p hp => (hGeom p hp).nested
  have hJI (p : ι) (hp : p ∈ J) : p ∈ I := ((mem_regularPhysicalMovieBandInventory I B movie kind sub p).mp hp).1.1
  have hFoot (p : ι) (hp : p ∈ J) : F p = (Fbox p).finsetCells := by
    apply congrArg HalfOpenLatticeBox.finsetCells
    exact openCornerArenas_recovers_footprint _ _ _ _ (fun j =>
      (Int.toNat_of_nonneg (sub_nonneg.mpr ((hNest p (hJI p hp) (movie.succAbove j)).2.1))).symm)
  have hParts (p : ι) (hp : p ∈ J) : (arena p).Partitions :=
    openCornerArenas_partitions _ _ _ _ (fun j => (hPer p hp j).1)
  have ht : sub.lower + (sub.width : ℤ) = sub.upper := by rw [sub.width_cast]; ring
  have hMeet (p : ι) (hp : p ∈ J) : 0 < len p ∧ level p < sub.lower + (sub.width : ℤ) ∧
      sub.lower < level p + (len p : ℤ) := by
    obtain ⟨⟨_, z, hz, hB⟩, _⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind sub p).mp hp
    have hLen : (len p : ℤ) = (B p).upper movie - (B p).lower movie :=
      Int.toNat_of_nonneg (sub_nonneg.mpr ((hNest p (hJI p hp) movie).2.1))
    change (B p).lower movie ≤ z ∧ z < (B p).upper movie at hB
    change sub.lower ≤ z ∧ z < sub.upper at hz
    dsimp only [level]
    omega
  have hFinSet :
      (parkedBandPorts J sub.lower sub.width level len).biUnion F =
        (parkedBandPorts J sub.lower sub.width level len).biUnion (fun p => (Fbox p).finsetCells) :=
    Finset.biUnion_congr rfl (fun p hp => hFoot p (Finset.mem_filter.mp hp).1)
  have hZeroRaw := R.eventSubbandAvailable_projectedCharge_zero hP hM hRaw hNest hZero C hC sub hSub hSubPos
  have hCharge :
      finiteRegionCharge (deleteAxisPalette P movie) (base \ parked) = 0 := by
    have h : finiteRegionCharge (deleteAxisPalette P movie)
        (base \ ((parkedBandPorts J sub.lower sub.width level len).biUnion F ∪ R.eventRunStationary C)) = 0 := by
      rw [hFinSet]
      exact hZeroRaw
    have q := eventAvailable_projectedCharge_zero_with_history hP hM held clipIndex clips base
      ((parkedBandPorts J sub.lower sub.width level len).biUnion F ∪ R.eventRunStationary C)
      h hClipPair hHistoryDis hHistory
    simpa only [parked, station, lanes, Finset.union_assoc] using q
  have hQM : ∀ T ∈ deleteAxisPalette P movie, ∀ j, (T j : ℕ) ∣ (M : ℕ) := by
    intro T hT j
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    exact hM U hU (movie.succAbove j)
  have hCCharge (p : ι) (hp : p ∈ J) :
      finiteRegionCharge (deleteAxisPalette P movie) (carrier p) = 0 :=
    openCornerCarrier_charge_zero_for_periodic_lengths (hP.deleteAxisPalette movie) M hQM
      (anchor p) (side p) (f p) (L p) (hPer p hp 1).2
  have hmC : C ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hC
  obtain ⟨hBL, _, hBU, _⟩ := S.band_bounds C hmC
  have hBound : A.lower movie ≤ sub.lower ∧ sub.upper ≤ A.upper movie := by
    have hbot := Int.natCast_nonneg bottom
    have htop := Int.natCast_nonneg top
    exact ⟨by omega, by omega⟩
  have hGroup (z : Cut J level len sub.lower sub.upper) :
      finiteRegionCharge (deleteAxisPalette P movie)
        (cohortPrefixBase J level len sub.lower sub.upper F carrier z) = 0 := by
    have h := actualCohortPrefixBase_charge_zero hP (M : ℕ) minimum maxWidth clearance hM
      A I B movie kind sub hBound hGeom hRaw hZero carrier
      (fun p hp => by
        change (Fbox p).finsetCells ⊆ carrier p
        rw [← hFoot p hp]
        exact (hParts p hp).footprint_inCarrier) hCCharge hCarrier z
    have hEq :
        cohortPrefixBase J level len sub.lower sub.upper F carrier z =
        cohortPrefixBase J level len sub.lower sub.upper (fun p => (Fbox p).finsetCells) carrier z := by
      apply Finset.biUnion_congr rfl
      intro t _
      rw [hFoot _ (mem_tags.mp t.property).1]
    rw [hEq]
    exact h
  refine ⟨hFoot, hParts, hMeet, hCharge, ?_, ?_⟩
  · have hLift (u : ℤ) (he : u = sub.upper) (z : Cut J level len sub.lower u) :
        finiteRegionCharge (deleteAxisPalette P movie)
          (cohortPrefixBase J level len sub.lower u F carrier z) = 0 := by
      subst u
      exact hGroup z
    exact hLift _ ht
  · have hr := R.eventSubbandWrapped_readback C hC sub hSub hNest
    have he : physicalBandPunctures J movie sub.lower sub.width level len F =
        physicalBandPunctures J movie sub.lower sub.width level len (fun p => (Fbox p).finsetCells) := by
      apply Finset.biUnion_congr rfl
      intro p hp
      rw [hFoot p hp]
    have hEx : extrudedRegion movie sub.lower sub.width station =
        extrudedRegion movie sub.lower sub.width (R.eventRunStationary C) ∪
          extrudedRegion movie sub.lower sub.width (held.footprintSupport ∪ lanes) := by
      ext x
      simp only [station, mem_extrudedRegion, Finset.mem_union]
      tauto
    rw [he, hr, hEx]
    ac_rfl

end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.uniformEventInputs_from_actualSubband_p2mProof_d76c6a062296 := @ContinuousRectangleTilings.ScheduledMovieRealization.uniformEventInputs_from_actualSubband_p2mProof_d76c6a062296
