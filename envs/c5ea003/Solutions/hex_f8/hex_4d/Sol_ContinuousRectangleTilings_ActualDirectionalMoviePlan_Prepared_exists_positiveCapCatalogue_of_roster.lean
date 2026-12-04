-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveCapCatalogue_of_roster
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:29:40.054871+00:00
-- url     : https://prove2.me/submissions/0468e581-5e86-40c2-9494-935ed882aa77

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_78.hex_82.Def_RectangleTilingsSpacedCapCollarCatalogue
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_b7.hex_b1.Def_RectangleTilingsSpacedEnclosureCapCore
import Definitions.hex_0e.hex_28.Def_RectangleTilingsWideCapBudget
import Definitions.hex_39.hex_e2.Def_RectangleTilingsPreparedCapCatalogue
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_5b.hex_e5.Def_RectangleTilingsSpacedCapCatalogueAssembly
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_eb.hex_cc.Def_RectangleTilingsCapWideEarlyCutoff
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Theorems.hex_df.hex_da.Thm_ContinuousRectangleTilings_AuxiliaryBasePrimitiveCover_exists_wallSplit_with_indexed_minimum_splitMargins
import Theorems.hex_8e.hex_bd.Thm_ContinuousRectangleTilings_SpacedPeriodicEnclosureRoster_exists_positive_spacedCapCollarCatalogue_four
import Theorems.hex_54.hex_95.Thm_ContinuousRectangleTilings_SpacedPeriodicEnclosureRoster_exists_positiveCapCatalogue_four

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

/-! The actual spaced enclosure endpoints give an exact wide core cover
whose primitive count can be selected before transverse enlargement. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ProjectedRodExterior
open scoped Classical






theorem AuxiliaryBasePrimitiveCover.normalWallMargins_of_cut_gaps
    {M late limit : ℕ} {V : Finset (Site 3)}
    (H : AuxiliaryBasePrimitiveCover M late limit V)
    (B : HalfOpenLatticeBox 3) (levels : Fin 3 → Finset ℤ) (hLate : 0 < late) (hV : V ⊆ B.finsetCells)
    (hWidth : ∀ p j, (late : ℤ) ≤ (H.box p).upper j - (H.box p).lower j)
    (hFaces : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hCut : ∀ p j x, x ∈ levels j →
      ((H.box p).lower j = x ∨ (late : ℤ) ≤ |(H.box p).lower j - x|) ∧
      ((H.box p).upper j = x ∨ (late : ℤ) ≤ |(H.box p).upper j - x|)) :
    ∀ p j, (H.box p).NormalWallMargins B j late := by
  intro p j
  have hp : (H.box p).finsetCells ⊆ V := by
    have hp' := Finset.subset_biUnion_of_mem (fun q => (H.box q).finsetCells) (Finset.mem_univ p)
    exact hp'.trans (le_of_eq H.cover)
  have hn := HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
    (fun k => sub_pos.mp ((Int.ofNat_lt.mpr hLate).trans_le (hWidth p k))) (hp.trans hV)
  have hLo := (hCut p j _ (hFaces j).1).1
  have hHi := (hCut p j _ (hFaces j).2).2
  rw [abs_of_nonneg (sub_nonneg.mpr (hn j).1)] at hLo
  rw [abs_of_nonpos (sub_nonpos.mpr (hn j).2.2)] at hHi
  exact ⟨hLo, hHi.imp_right (fun h => by omega)⟩


/-- Keep the wide transverse dimensions while making every core source
strictly nonspanning in its normal direction. Each primitive contributes
at most two keys to the late roster. -/
theorem AuxiliaryBasePrimitiveCover.exists_wideCapNormalSplit
    {M late limit : ℕ} {V : Finset (Site 3)}
    (H : AuxiliaryBasePrimitiveCover M late limit V)
    (B : HalfOpenLatticeBox 3) (minimum wall far : ℕ)
    (hM : 0 < M) (hLate : 0 < late) (hMinimum : 0 < minimum) (hFar : 0 < far)
    (hWidth : ∀ p j, (late : ℤ) ≤ (H.box p).upper j - (H.box p).lower j)
    (hMinimumWide : minimum ≤ late) (hWallWide : wall ≤ late)
    (hWalls : ∀ p j, (H.box p).NormalWallMargins B j late) (hV : V ⊆ B.finsetCells)
    (hRoom : ∀ j, 2 * (far : ℤ) + 2 * ((max (max minimum wall) far : ℕ) : ℤ) +
      (M : ℤ) ≤ B.upper j - B.lower j) :
    ∃ H' : AuxiliaryBasePrimitiveCover M late (2 * limit) V,
      (∀ p j, j ≠ H'.normal p → (late : ℤ) ≤ (H'.box p).upper j - (H'.box p).lower j) ∧
      (∀ p, (H'.box p).NormalWallMargins B (H'.normal p) wall) ∧
      (∀ p, let j := H'.normal p
        (minimum : ℤ) ≤ (H'.box p).upper j - (H'.box p).lower j ∧
        ((far : ℤ) ≤ (H'.box p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (H'.box p).upper j)) := by
  have hWall (p : Fin H.count) : (H.box p).NormalWallMargins B (H.normal p) wall :=
    ⟨(hWalls p _).1.imp_right ((Int.ofNat_le.mpr hWallWide).trans ·),
     (hWalls p _).2.imp_right ((Int.ofNat_le.mpr hWallWide).trans ·)⟩
  obtain ⟨D, origin, _, hDWall, hDMinimum, hDFar⟩ :=
    H.exists_wallSplit_with_indexed_minimum_splitMargins (wall := wall) (far := far)
      B (fun _ => minimum) hM hLate (fun _ => hMinimum) hFar
      (fun p => (Int.ofNat_le.mpr hMinimumWide).trans (hWidth p (H.normal p))) hV
      (fun p => hRoom (H.normal p)) hWall
  exact ⟨D, (fun p j hj => (D.geometry p).transverseFat j hj), hDWall,
    fun p => ⟨hDMinimum p, hDFar p⟩⟩

end ContinuousRectangleTilings

end

/-! Capacities precede the ordinary mesh. The late spatial budget uses
only fixed counts and widths from the common outside plan. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray














theorem CapWideLayout.choose_core_bounds (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    let L := CapWideLayout.choose M cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor
    guard ≤ L.pairGap ∧ 1 + 8 * mesh ≤ L.pairGap ∧
      0 < L.coreWidth ∧ 1 ≤ L.stride ∧ L.coreWidth ≤ L.stride ∧
      (M : ℤ) ∣ (L.stride : ℤ) - 1 ∧
      L.stride * (capWideChartFat M capCount arrayCount + (M : ℕ)) = L.spacing ∧
      2 * L.reach + baseArrayGap ≤ L.arrayGap := by
  intro L
  let g := max (max guard (1 + 8 * mesh)) shoulderFloor
  let window := 2 * max cutoff g + 2 * cutoff + (M : ℕ) +
    endpointAvoidanceWidth portCount M (g + cutoff + (M : ℕ))
  let w := max far window
  have hw : w ≤ (M : ℕ) * w := Nat.le_mul_of_pos_left _ M.pos
  refine ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    ?_, ?_, ?_, ?_, rfl, ?_⟩
  · change 0 < w
    have hm := M.pos
    apply lt_of_lt_of_le _ (le_max_right far window)
    dsimp only [window]
    omega
  · exact Nat.le_add_right _ _
  · exact hw.trans (Nat.le_add_left _ _)
  · change (M : ℤ) ∣ ((1 + (M : ℕ) * w : ℕ) : ℤ) - 1
    push_cast
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  · exact Nat.add_le_add_left (le_max_left _ _) _

theorem CapWideLayout.choose_collar_bounds (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    let L := CapWideLayout.choose M cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor
    space ≤ L.collarMargin ∧ far ≤ L.collarMargin ∧
      3 * max L.pairGap cutoff + 4 * cutoff + 4 * (M : ℕ) ≤ L.collarMargin := by
  intro L
  let g := max (max guard (1 + 8 * mesh)) shoulderFloor
  let k := max (max (max g space) cutoff) far
  have hSpace : space ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hFar : far ≤ k := le_max_right _ _
  have hCutoff : cutoff ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hGap : g ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBound : 3 * k + 4 * cutoff + 4 * (M : ℕ) ≤ L.collarMargin := le_max_right _ _
  refine ⟨?_, ?_, ?_⟩
  · exact (show space ≤ 3 * k + 4 * cutoff + 4 * (M : ℕ) by omega).trans hBound
  · exact (show far ≤ 3 * k + 4 * cutoff + 4 * (M : ℕ) by omega).trans hBound
  · exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (max_le hGap hCutoff)) _) _).trans hBound







end ContinuousRectangleTilings

end

/-! The positive collar layer has a finite outlet catalogue indexed by
the actual emitting owners and their nonempty literal faces. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped Classical

variable {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
  {fixed : Fin 3 → Finset ℤ} {M : ℕ+} {margin spacing budget : ℕ}
  (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)





theorem SpacedPeriodicEnclosureRoster.collarKey_card_le (emitting : ι → Bool) :
    Fintype.card (R.CollarKey emitting) ≤ 6 * I.card := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _p : ↥(I.filter fun q => emitting q = true), 6 :=
      Finset.sum_le_sum (fun p _ => Fintype.card_coe _ ▸ availableFaces_card_le _ _)
    _ = 6 * (I.filter fun q => emitting q = true).card := by simp [Nat.mul_comm]
    _ ≤ 6 * I.card := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)



end ContinuousRectangleTilings

end

/-! The phase-preserving outer cut roster deletes only neutral projected
shells. Its core therefore has exactly the remaining period charge. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

namespace SpacedPeriodicEnclosureRoster

variable {ι : Type} {I : Finset ι} {M : ℕ+}
  {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
  {fixed : Fin 3 → Finset ℤ} {margin spacing budget : ℕ}
  (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)

theorem charge_eq_inner (p : ι) (hp : p ∈ I) :
    finiteRegionCharge (periodPalette M) (R.outer p).finsetCells =
      finiteRegionCharge (periodPalette M) (X p).finsetCells := by
  have hL (j : Fin 3) : (R.outer p).lower j ≡ (X p).lower j [ZMOD (M : ℤ)] := by
    rcases R.lower_pad p hp j with ⟨h, hh⟩ | ⟨_, hd⟩
    · rw [h, hh]
    · exact Int.modEq_iff_dvd.mpr hd
  have hU (j : Fin 3) : (R.outer p).upper j ≡ (X p).upper j [ZMOD (M : ℤ)] := by
    rcases R.upper_pad p hp j with ⟨h, hh⟩ | ⟨_, hd⟩
    · rw [h, hh]
    · exact (Int.modEq_iff_dvd.mpr hd).symm
  have hInner (j : Fin 3) : (X p).lower j ≤ (X p).upper j := ((R.enclosed p hp).1 j).2.1
  have hOuter (j : Fin 3) : (R.outer p).lower j ≤ (R.outer p).upper j := ((R.enclosed p hp).2 j).2.1
  have hWidths (j : Fin 3) :
      Nat.ModEq (M : ℕ) (latticeBoxSideLengths (R.outer p) j) (latticeBoxSideLengths (X p) j) := by
    apply Int.natCast_modEq_iff.mp
    change (((R.outer p).upper j - (R.outer p).lower j).toNat : ℤ) ≡
      (((X p).upper j - (X p).lower j).toNat : ℤ) [ZMOD (M : ℤ)]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hOuter j)), Int.toNat_of_nonneg (sub_nonneg.mpr (hInner j))]
    exact (hU j).sub (hL j)
  have hEq := (periodPalette_twoAxisCondition M).finiteRegionCharge_eq_of_box_modEq_three (M : ℕ)
    (periodPalette_side_dvd M) (R.outer p).lower (X p).lower
    (latticeBoxSideLengths (R.outer p)) (latticeBoxSideLengths (X p)) hL hWidths
  rwa [runGeometryBox_sideLengths_eq _ hOuter, runGeometryBox_sideLengths_eq _ hInner] at hEq

theorem neutral_shell (p : ι) (hp : p ∈ I) :
    finiteRegionCharge (periodPalette M) ((R.outer p).finsetCells \ (X p).finsetCells) = 0 := by
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ (R.enclosed p hp).1.finsetCells_subset, R.charge_eq_inner p hp, sub_self]

theorem core_period_zero
    (hApart : (I : Set ι).PairwiseDisjoint fun p => (R.outer p).finsetCells)
    (hZero : finiteRegionCharge (periodPalette M) (B.finsetCells \ I.biUnion (fun p => (X p).finsetCells)) = 0) :
    finiteRegionCharge (periodPalette M) (B.finsetCells \ I.biUnion (fun p => (R.outer p).finsetCells)) = 0 := by
  exact cap_core_projected_zero_of_neutral_collars (periodPalette_twoAxisCondition M) M (periodPalette_side_dvd M)
    I B.finsetCells (fun p => (R.outer p).finsetCells) (fun p => (X p).finsetCells)
    (fun p hp => (R.enclosed p hp).1.finsetCells_subset) (fun p hp => (R.enclosed p hp).2.finsetCells_subset)
    hApart R.neutral_shell hZero




end SpacedPeriodicEnclosureRoster
end ContinuousRectangleTilings

end

/-! Run the count-first literal cap compiler on the actual spaced roster.
This keeps the true neutral stock separate until the positive cap is read back. -/

set_option autoImplicit false
set_option maxHeartbeats 18500000
set_option maxRecDepth 15000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ProjectedRodExterior StationaryColumnCollar ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests}
  {K B0 : ℕ} {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)





include V in
theorem exists_positiveCapCatalogue_of_roster_p2mProof_04ae1bcbca79
    {owner : Type} (keys : Finset owner) (stock : owner → HalfOpenLatticeBox 3)
    (C : SpacedPeriodicEnclosureRoster keys (projectedLatticeBox A movie) stock
      (capFixedEnds (projectedLatticeBox A movie)) M L.wideCap.collarMargin L.wideCap.spacing
      (capWideLevelBound (capRosterCount (K := K) (M := M)) L.D.capArrays))
    (emitting : owner → Bool)
    (hCount : keys.card ≤ capRosterCount (K := K) (M := M) + L.D.capArrays)
    (hStock : ∀ p ∈ keys, ∀ j,
      ((max 1
        (capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet) : ℕ) : ℤ) ≤
        (stock p).upper j - (stock p).lower j)
    (hEmittingWall : ∀ p ∈ keys, emitting p = true → ∀ j,
      (U.cap.capPad : ℤ) ≤ (stock p).upper j - (stock p).lower j)
    (hThin : ∀ p ∈ keys, emitting p = true → ∀ j,
      (2 * max U.cap.capGuard U.cap.aperture : ℕ) + 2 * (U.cap.aperture : ℤ) + 2 * (M : ℤ) ≤
        (stock p).upper j - (stock p).lower j)
    (hFace : ∀ p ∈ keys, emitting p = true → ∀ j, ∃ b : Bool, (j, b) ∈ availableFaces (C.outer p) (stock p))
    (hNeutral : ∀ p ∈ keys, emitting p = false → ∃ i j : Fin 3, i ≠ j ∧
      (M : ℤ) ∣ (stock p).upper i - (stock p).lower i ∧
      (M : ℤ) ∣ (stock p).upper j - (stock p).lower j)
    (hSpan : ∀ p ∈ keys, NonspanningTwo (projectedLatticeBox A movie) (C.outer p))
    (hPair : (keys : Set owner).Pairwise fun p q => (C.outer p).SeparatedBy (C.outer q)
      ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ))
    (hCharge : finiteRegionCharge (periodPalette M) ((projectedLatticeBox A movie).finsetCells \
      keys.biUnion (fun p => (stock p).finsetCells)) = 0)
    (reserved : Finset (Site 3)) (hReserved : reserved ⊆ keys.biUnion fun p => (stock p).finsetCells)
    (hNeutralStock : FiniteRegionTiling P (extrudedRegion movie (A.upper movie - (top : ℤ)) top
      ((keys.biUnion fun p => (stock p).finsetCells) \ reserved))) :
    ∃ D : SpacedPeriodicEnclosureRoster.PositiveCapCatalogue (P := P) (M := M)
      (I := keys) (B := projectedLatticeBox A movie) (X := stock) movie (A.upper movie - (top : ℤ)) top
      U.cap.aperture U.cap.capPad L.far L.wideCap.pairGap U.cap.capGuard (max L.cap.space L.lookReach) L.D.capPorts reserved,
      ∀ p r, r ∈ keys → emitting r = false → (D.ports.footprint p).SeparatedBy (C.outer r) 0 := by
  let D := projectedLatticeBox A movie
  let capCount := capRosterCount (K := K) (M := M)
  let budget := capWideLevelBound capCount L.D.capArrays
  let stockCutoff := capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet
  let late := max L.wideCap.pairGap L.cap.space
  let space := max L.cap.space L.lookReach
  let start := A.upper movie - (top : ℤ)
  have hScalars := CapWideLayout.choose_core_bounds M U.cap.aperture U.cap.capGuard L.ordinary.mesh L.cap.space
    L.far capCount L.D.capArrays L.D.capPorts (max L.cap.arrayGap L.cap.space) (max stockCutoff L.lookReach)
  rw [← L.wideCap_eq] at hScalars
  obtain ⟨hGuard, hPairLo, hCorePos, hStride, hCoreStride, hStrideM, hStrideSpace, _⟩ := hScalars
  have hMarginScalars := CapWideLayout.choose_collar_bounds M U.cap.aperture U.cap.capGuard L.ordinary.mesh L.cap.space
    L.far capCount L.D.capArrays L.D.capPorts (max L.cap.arrayGap L.cap.space) (max stockCutoff L.lookReach)
  rw [← L.wideCap_eq] at hMarginScalars
  have hFarMargin : L.far ≤ L.wideCap.collarMargin := hMarginScalars.2.1
  have hSpaceMargin : space ≤ L.wideCap.collarMargin := max_le hMarginScalars.1
    ((le_max_right _ _).trans L.wide_cap_shoulder)
  have hSpaceLate : space ≤ late := max_le (le_max_right _ _)
    (L.wide_cap_pair_legacy.trans (le_max_left _ _))
  have hReachE : L.wideCap.collarMargin + endpointAvoidanceWidth budget M L.wideCap.spacing = L.wideCap.reach := by
    rw [L.wideCap_eq] <;> rfl
  have hFarLarge := L.wide_cap_far_reach
  have hDSize (j : Fin 3) : (L.wideCap.spacing : ℤ) + 2 * (L.wideCap.reach : ℤ) + 2 * (L.cap.space : ℤ) ≤
      D.upper j - D.lower j := by
    change _ ≤ A.upper (movie.succAbove j) - A.lower (movie.succAbove j)
    have h := (Int.ofNat_le.mpr
      (L.wide_cap_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))).trans (V.ambient (movie.succAbove j))
    exact_mod_cast h
  have hSpacingPos : 0 < L.wideCap.spacing := by
    rw [← hStrideSpace]
    exact Nat.mul_pos hStride (Nat.zero_lt_of_lt (Nat.lt_add_of_pos_right M.pos))
  have hSpanPos (j : Fin 3) : D.lower j < D.upper j := by
    have h := hDSize j
    have hPos := Int.ofNat_lt.mpr hSpacingPos
    have hR := Int.natCast_nonneg L.wideCap.reach
    have hC := Int.natCast_nonneg L.cap.space
    omega
  have hAllPos (p : owner) (hp : p ∈ keys) (j : Fin 3) : (stock p).lower j < (stock p).upper j := by
    exact sub_pos.mp ((Int.ofNat_lt.mpr (Nat.zero_lt_one.trans_le (le_max_left _ _))).trans_le (hStock p hp j))
  have hNames (j : Fin 3) : D.lower j ∈ capFixedEnds D j ∧ D.upper j ∈ capFixedEnds D j := by
    simp [capFixedEnds]
  have hPairPos : (keys : Set owner).Pairwise fun p q => (C.outer p).SeparatedBy (C.outer q) 1 :=
    fun _ hp _ hq hn => (hPair hp hq hn).lower_gap (by
      have hg : (1 : ℤ) + 8 * (L.ordinary.mesh : ℤ) ≤ late := by
        exact_mod_cast hPairLo.trans (le_max_left L.wideCap.pairGap L.cap.space)
      omega)
  have hOuterDisj : (keys : Set owner).PairwiseDisjoint fun p => (C.outer p).finsetCells :=
    fun _ hp _ hq hn => (hPairPos hp hq hn).disjoint_finsetCells (by norm_num)
  have hShort : U.cap.capPad ≤ L.wideCap.spacing := by
    have hMult : L.wideCap.stride ≤ L.wideCap.stride * (capWideChartFat M capCount L.D.capArrays + (M : ℕ)) :=
      Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (Nat.lt_add_of_pos_right M.pos))
    exact L.wide_cap_core_pad.trans (hCoreStride.trans (hMult.trans_eq hStrideSpace))
  have hCoreCharge := C.core_period_zero hOuterDisj hCharge
  have hSpace' : (L.wideCap.stride : ℤ) * ((capWideChartFat M capCount L.D.capArrays : ℕ) + (M : ℤ)) ≤ L.wideCap.spacing := by
    exact_mod_cast hStrideSpace.le
  let build := exists_uniform_wideCapCoreFromEnclosureRoster_with_cut_gaps M budget
  obtain ⟨H, hWide, hCut⟩ := build.choose_spec.choose_spec.2 C L.wideCap.coreWidth L.wideCap.stride
    (Int.ofNat_le.mpr hStride) (Int.ofNat_le.mpr hCoreStride) hStrideM hSpace' hNames hSpanPos hAllPos hSpan hPairPos hCoreCharge
  have hCoverSub : cohortCommonExterior D keys C.outer ⊆ D.finsetCells := Finset.sdiff_subset
  have hWalls := H.normalWallMargins_of_cut_gaps D C.levels hCorePos hCoverSub hWide
    (fun j => ⟨C.keep_fixed j (hNames j).1, C.keep_fixed j (hNames j).2⟩) hCut
  have hPadPos := U.cap_aperture_pos.trans_le ((le_max_left _ _).trans U.cap_recoding_pad)
  have hFarPos := hPadPos.trans_le L.farCap
  have hSplitRoom (j : Fin 3) : 2 * (L.far : ℤ) +
      2 * ((max (max U.cap.capPad U.cap.capPad) L.far : ℕ) : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j := by
    rw [max_self, max_eq_right L.farCap]
    have hr := hDSize j
    have hf : (3 : ℤ) * L.far + 4 * (M : ℤ) ≤ L.wideCap.reach := by exact_mod_cast hFarLarge
    have hs := Int.natCast_nonneg L.wideCap.spacing
    have hc := Int.natCast_nonneg L.cap.space
    have h0 := Int.natCast_nonneg L.far
    omega
  obtain ⟨H', hTrans, hWall, hNormal⟩ := H.exists_wideCapNormalSplit D U.cap.capPad U.cap.capPad L.far
    M.pos hCorePos hPadPos hFarPos hWide L.wide_cap_core_pad L.wide_cap_core_pad hWalls hCoverSub hSplitRoom
  have hCoreOut : 0 < H'.count := by
    obtain ⟨chart, _, _⟩ := C.exists_fatCoreChart hNames hSpanPos hAllPos hSpan hPairPos L.wideCap.spacing le_rfl
    let u := (chart.cell chart.root).lower
    have hCell : u ∈ (chart.cell chart.root).finsetCells := ((chart.cell chart.root).mem_finsetCells_iff u).mpr
      (fun j => ⟨le_rfl, sub_pos.mp ((Int.ofNat_lt.mpr hSpacingPos).trans_le (chart.width chart.root j))⟩)
    have hV := chart.cell_subset chart.root hCell
    have hUnion : u ∈ Finset.univ.biUnion (fun q => (H'.box q).finsetCells) := H'.cover.symm ▸ hV
    obtain ⟨p, _, _⟩ := Finset.mem_biUnion.mp hUnion
    exact Nat.zero_lt_of_lt p.isLt
  have hCutover : max stockCutoff (2 * U.cap.aperture + (M : ℕ)) ≤ top :=
    max_le (U.wide_cap_cutoff_top.trans V.top_le) (U.cap_outlet_time.trans V.top_le)
  have hCollarThickness :
      max (stockCutoff : ℤ)
        (3 * (max late (max U.cap.capGuard U.cap.aperture) : ℕ) + 4 * (U.cap.aperture : ℤ) + 4 * (M : ℤ)) ≤
        L.wideCap.collarMargin := by
    have hG : max late (max U.cap.capGuard U.cap.aperture) = max late U.cap.aperture := by
      rw [← max_assoc, max_eq_left (hGuard.trans (le_max_left _ _))]
    rw [hG]
    exact max_le (Int.ofNat_le.mpr ((le_max_left _ _).trans L.wide_cap_shoulder)) (by
      exact_mod_cast L.wide_cap_collar_stock)
  obtain ⟨F, hShape, hEarly, hHelp, hCollarNest, hClear, hCollarPair, hInside, hTile⟩ :=
    C.exists_positive_spacedCapCollarCatalogue_four U.palette_twoAxis U.palette_period U.cap_aperture_pos U.primitive_cap_outlet
      emitting movie start top U.cap.capGuard late hCutover
      (fun p hp j => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hStock p hp j))
      hThin hFace hNeutral hPair hCollarThickness
  have hCount' : Fintype.card (C.CollarKey emitting) + 2 * capWideCoreCount M capCount L.D.capArrays ≤ L.D.capPorts := by
    have hc := (C.collarKey_card_le emitting).trans (Nat.mul_le_mul_left 6 hCount)
    rw [Nat.add_comm]
    exact (Nat.add_le_add_left hc _).trans L.cap_port_budget
  refine C.exists_positiveCapCatalogue_four U.cap_aperture_pos U.primitive_cap_outlet movie start top
    U.cap.capPad L.far L.wideCap.pairGap U.cap.capGuard space L.D.capPorts L.wideCap.coreWidth
    (2 * capWideCoreCount M capCount L.D.capArrays) H' hCoreOut
    (fun p j hj => (Int.ofNat_le.mpr L.wide_cap_core_window).trans (hTrans p j hj))
    hCorePos hPadPos (fun p => ⟨hWall p, (hNormal p).1, (hNormal p).2⟩)
    (U.cap_outlet_time.trans V.top_le) hNames hShort (L.farCap.trans hFarMargin) hSpaceMargin hGuard ?_
    hOuterDisj emitting F hCount'
    hEmittingWall hAllPos hShape hEarly
    ?_ hCollarNest (fun f p hp => (hClear f p hp).lower_gap (Int.ofNat_le.mpr hSpaceLate))
    (fun _ _ h => (hCollarPair h).lower_gap (Int.ofNat_le.mpr (le_max_left _ _)))
    hInside hTile reserved hReserved hNeutralStock
  · intro j
    rw [hReachE]
    change _ ≤ D.upper j - D.lower j
    have hr := hDSize j
    have hf : (3 : ℤ) * L.far + 4 * (M : ℤ) ≤ L.wideCap.reach := by exact_mod_cast hFarLarge
    have hs := Int.natCast_nonneg L.wideCap.spacing
    have hc := Int.natCast_nonneg L.cap.space
    have h0 := Int.natCast_nonneg L.far
    omega
  · intro f
    have h := hHelp f
    have hL : (L.wideCap.pairGap : ℤ) ≤ late := Int.ofNat_le.mpr (le_max_left _ _)
    exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveCapCatalogue_of_roster_p2mProof_04ae1bcbca79 := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveCapCatalogue_of_roster_p2mProof_04ae1bcbca79
