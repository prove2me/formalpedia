-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_guardedChartCapOpenPorts_onFixedRoom_far_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:26:06.873849+00:00
-- url     : https://prove2.me/submissions/86dc36c3-b301-4b5a-b4a5-45def4a752ee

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_60.hex_07.Def_RectangleTilingsCohortHoldingRooms
import Definitions.hex_5c.hex_9a.Def_RectangleTilingsCountedCapRoom
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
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
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Theorems.hex_89.hex_7c.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_preparedCollaredCapPorts_far_four
import Theorems.hex_8e.hex_c6.Thm_ContinuousRectangleTilings_AuxiliaryBasePrimitiveCover_boundaryGaps_of_fatComplement
import Theorems.hex_df.hex_da.Thm_ContinuousRectangleTilings_AuxiliaryBasePrimitiveCover_exists_wallSplit_with_indexed_minimum_splitMargins
import Theorems.hex_78.hex_0a.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_countedCollaredCapCore_four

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

/-!
# Local upper cap patterns inside a periodic cohort core

Unchanged core boxes give upper primitives directly. A supplied
cap pattern need cover only the chosen core pieces together with the
physical terminals, with the selected array footprints removed.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace AuxiliaryBasePrimitiveCover

variable {M width : ℕ} {U : Finset (Site 3)} {B : ℕ}



theorem box_subset (C : AuxiliaryBasePrimitiveCover M width B U) (t : Fin C.count) :
    (C.box t).finsetCells ⊆ U := by
  intro u hu
  have hm : u ∈ Finset.univ.biUnion (fun t => (C.box t).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hu⟩
  exact C.cover ▸ hm









end AuxiliaryBasePrimitiveCover

namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)} (C : CohortCoreCover M width U)















end CohortCoreCover



end ContinuousRectangleTilings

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

/-! Transfer outer boundary padding through the partition by exclusions,
actual array footprints and auxiliary cap boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

noncomputable section

namespace ContinuousRectangleTilings

theorem AuxiliaryBasePrimitiveCover.boundaryGaps_of_inventoryComplement {ι κ : Type*}
    (B : HalfOpenLatticeBox 3) (I : Finset ι) (J : Finset κ) (E : ι → HalfOpenLatticeBox 3)
    (H : κ → HalfOpenLatticeBox 3) (M width bound : ℕ) (pad : ℤ) (hPad : 0 < pad)
    (hENest : ∀ p ∈ I, (E p).IsNestedIn B)
    (hHNest : ∀ p ∈ J, (H p).IsNestedIn B)
    (hEW : ∀ p ∈ I, ∀ j, pad ≤ (E p).upper j - (E p).lower j)
    (hHW : ∀ p ∈ J, ∀ j, pad ≤ (H p).upper j - (H p).lower j)
    (hESep : (I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells)
    (hHSep : (J : Set κ).PairwiseDisjoint fun p => (H p).finsetCells)
    (hApart : ∀ p ∈ I, ∀ q ∈ J, Disjoint (E p).finsetCells (H q).finsetCells)
    (C : AuxiliaryBasePrimitiveCover M width bound
      ((B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)) \ J.biUnion (fun p => (H p).finsetCells)))
    (hCW : ∀ p j, pad ≤ (C.box p).upper j - (C.box p).lower j)
    (p : Fin C.count) (j : Fin 3) :
    ((C.box p).lower j = B.lower j ∨ pad ≤ (C.box p).lower j - B.lower j) ∧
      ((C.box p).upper j = B.upper j ∨ pad ≤ B.upper j - (C.box p).upper j) := by
  classical
  let K := I.disjSum J
  let F := Sum.elim E H
  have hNest (q : ι ⊕ κ) (hq : q ∈ K) : (F q).IsNestedIn B := by
    cases q with
    | inl q => exact hENest q (Finset.inl_mem_disjSum.mp hq)
    | inr q => exact hHNest q (Finset.inr_mem_disjSum.mp hq)
  have hWidth (q : ι ⊕ κ) (hq : q ∈ K) (j : Fin 3) : pad ≤ (F q).upper j - (F q).lower j := by
    cases q with
    | inl q => exact hEW q (Finset.inl_mem_disjSum.mp hq) j
    | inr q => exact hHW q (Finset.inr_mem_disjSum.mp hq) j
  have hPair : (K : Set (ι ⊕ κ)).PairwiseDisjoint fun p => (F p).finsetCells := by
    intro x hx y hy hne
    cases x with
    | inl x =>
      cases y with
      | inl y =>
          exact hESep (Finset.inl_mem_disjSum.mp hx) (Finset.inl_mem_disjSum.mp hy)
            (fun he => hne (congrArg Sum.inl he))
      | inr y => exact hApart x (Finset.inl_mem_disjSum.mp hx) y (Finset.inr_mem_disjSum.mp hy)
    | inr x =>
      cases y with
      | inl y => exact (hApart y (Finset.inl_mem_disjSum.mp hy) x (Finset.inr_mem_disjSum.mp hx)).symm
      | inr y =>
          exact hHSep (Finset.inr_mem_disjSum.mp hx) (Finset.inr_mem_disjSum.mp hy)
            (fun he => hne (congrArg Sum.inr he))
  have hUnion : K.biUnion (fun p => (F p).finsetCells) =
      I.biUnion (fun p => (E p).finsetCells) ∪ J.biUnion (fun p => (H p).finsetCells) := by
    ext u
    simp only [K, Finset.mem_biUnion, Finset.mem_disjSum, Finset.mem_union]
    constructor
    · rintro ⟨q, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩), hu⟩
      · exact Or.inl ⟨a, ha, hu⟩
      · exact Or.inr ⟨a, ha, hu⟩
    · rintro (⟨a, ha, hu⟩ | ⟨a, ha, hu⟩)
      · exact ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, hu⟩
      · exact ⟨Sum.inr a, Or.inr ⟨a, ha, rfl⟩, hu⟩
  have hRead : (B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)) \ J.biUnion (fun p => (H p).finsetCells) =
      B.finsetCells \ K.biUnion (fun p => (F p).finsetCells) := by
    rw [hUnion]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  exact (C.castRegion hRead).boundaryGaps_of_fatComplement B K F M width bound pad hPad
    hNest hWidth hPair hCW p j

end ContinuousRectangleTilings

end

/-! Select and protect the physical array in the same cap that emits the literal ports. -/

set_option autoImplicit false
set_option maxHeartbeats 22000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped Classical

private theorem cap_biUnion_disjSum {ι κ α : Type*} [DecidableEq α] (I : Finset ι) (J : Finset κ)
    (f : ι → Finset α) (g : κ → Finset α) :
    (I.disjSum J).biUnion (Sum.elim f g) = I.biUnion f ∪ J.biUnion g := by
  classical
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_disjSum, Finset.mem_union]
  constructor
  · rintro ⟨q, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩), hu⟩
    · exact Or.inl ⟨a, ha, hu⟩
    · exact Or.inr ⟨a, ha, hu⟩
  · rintro (⟨a, ha, hu⟩ | ⟨a, ha, hu⟩)
    · exact ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, hu⟩
    · exact ⟨Sum.inr a, Or.inr ⟨a, ha, rfl⟩, hu⟩

/-- The actual selected array fits in the prescribed room and every literal
cap outlet clears its individual carriers, including at a normal endpoint. -/
theorem TwoAxisCondition.exists_guardedChartCapOpenPorts_onFixedRoom_far_four_p2mProof_0f4425c4b1cf {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) :
    ∃ aperture : ℕ, 0 < aperture ∧ floor ≤ aperture ∧
    ∀ pad : ℕ, 0 < pad →
    ∀ guard : ℤ, 0 ≤ guard →
    ∃ minScale capHeight : ℕ, ∃ radius : ℤ, 0 < minScale ∧ 0 < radius ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ capCount chartCount : ℕ, ∃ fat arrayBound portBound : ℕ, 0 < fat ∧
    ∀ arrayGap : ℕ, ∀ space : ℤ, 0 ≤ space → ∀ far : ℕ, pad ≤ far → ∃ roomFloor : ℕ,
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3),
    let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
    let physical := I.biUnion fun p => (F p).finsetCells
    I.card ≤ capCount → (∀ p ∈ I, (F p).IsNestedIn (E p)) → (∀ p ∈ I, (E p).IsNestedIn B) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    (∀ p ∈ I, ∀ j, (pad : ℤ) ≤ (E p).upper j - (E p).lower j) →
    (∀ j, 2 * (far : ℤ) + 2 * ((max pad far : ℕ) : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
    ∀ (chart : ExteriorFatChart fat core) (mark : Fin chart.count) (room : HalfOpenLatticeBox 3),
    chart.count ≤ chartCount → room.IsNestedIn (chart.cell mark) →
    (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) →
    (far ≤ pad ∨ ∀ j, (far : ℤ) ≤ room.lower j - B.lower j) →
    ∀ (start : ℤ) (height : ℕ), capHeight ≤ height →
    ∀ (S : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)),
    (∀ (q : ↥I) (p : Fin (S q).count), let j := (S q).normal p
      (pad : ℤ) ≤ ((S q).box p).upper j - ((S q).box p).lower j ∧
      B.lower j + (pad : ℤ) ≤ ((S q).box p).lower j ∧ ((S q).box p).upper j + (pad : ℤ) ≤ B.upper j ∧
      ((far : ℤ) ≤ ((S q).box p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - ((S q).box p).upper j)) →
    (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
    ∃ U : ArrayBoundary P movie scale, ∃ channels : Finset (Site 4),
    ∃ T : LiteralMoviePorts M movie (start + (height : ℤ)) (aperture + (M : ℕ)) portBound true channels,
    let box (p : ArrayCarrier P) := arrayFootprint movie (U.atom p) scale
    let body := extrudedRegion movie start height (B.finsetCells \ (physical ∪ U.footprintSupport))
    0 < T.count ∧
    U.carriers.card ≤ arrayBound ∧
    (∀ p ∈ U.carriers, U.height p = height) ∧
    (∀ p ∈ U.carriers, (box p).IsNestedIn room) ∧
    (∀ p ∈ U.carriers, ∀ j, room.lower j + (arrayGap : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + (arrayGap : ℤ) ≤ room.upper j) ∧
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (arrayGap : ℤ)) ∧
    (∀ p j, j ≠ T.normal p → (aperture : ℤ) ≤ (T.box p).upper j - (T.box p).lower j) ∧
    Pairwise (fun p q => (T.footprint p).SeparatedBy (T.footprint q) guard) ∧
    (∀ p q, q ∈ I → (T.footprint p).SeparatedBy (F q) space) ∧
    (∀ p q, q ∈ U.carriers → (T.footprint p).SeparatedBy (box q) space) ∧
    (∀ p (q : ↥I), (S q).count = 0 → (T.footprint p).SeparatedBy (E q.val) 0) ∧
    (∀ p j, movie.succAbove j ≠ T.normal p →
      B.lower j + guard ≤ (T.footprint p).lower j ∧ (T.footprint p).upper j + guard ≤ B.upper j) ∧
    (∀ p j, movie.succAbove j = T.normal p →
      (pad : ℤ) ≤ (T.footprint p).upper j - (T.footprint p).lower j ∧
      ((T.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (T.footprint p).lower j - B.lower j) ∧
      ((T.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (T.footprint p).upper j) ∧
      ((far : ℤ) ≤ (T.footprint p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (T.footprint p).upper j)) ∧
    U.footprintSupport ⊆ B.finsetCells ∧ Disjoint U.footprintSupport physical ∧
    channels ⊆ body ∧ FiniteRegionTiling P (body \ channels) := by
  classical
  obtain ⟨aperture, hAperture, hFloor, prepare⟩ := hP.exists_preparedCollaredCapPorts_far_four M hM floor
  refine ⟨aperture, hAperture, hFloor, ?_⟩
  intro pad hPad guard hGuard
  obtain ⟨portHeight, radius, hRadius, prepare⟩ := prepare guard hGuard
  let w := (2 * radius + (M : ℤ)).toNat + 1
  let width := max w pad
  have hWide : 2 * radius + (M : ℤ) < (width : ℤ) := by
    have hn : 0 ≤ 2 * radius + (M : ℤ) := by positivity
    have h := Int.ofNat_le.mpr (le_max_left w pad)
    dsimp [w] at h
    rw [Int.toNat_of_nonneg hn] at h
    omega
  have hPadWidth : (pad : ℤ) ≤ width := Int.ofNat_le.mpr (le_max_right _ _)
  obtain ⟨minimum, hMinimum, select⟩ :=
    hP.exists_countedCollaredCapCore_four M hM movie radius hRadius.le pad width
      (hPad.trans_le (le_max_right _ _))
  refine ⟨minimum, max minimum portHeight, radius, hMinimum, hRadius, ?_⟩
  intro scale hScale hPhase capCount chartCount
  obtain ⟨bound, fat, limit, hFat, select⟩ := select scale hScale hPhase capCount chartCount
  let portBound := 2 * limit + 6 * (capCount + bound)
  refine ⟨fat, bound, portBound, hFat, ?_⟩
  intro arrayGap space hSpace far hPadFar
  let demand := (space + 2 * radius + (M : ℤ)).toNat
  let shoulder := (demand + minimum + pad + 1) * (M : ℕ)
  have hDemand : (demand : ℤ) = space + 2 * radius + (M : ℤ) :=
    Int.toNat_of_nonneg (by positivity)
  have hShoulder : demand + minimum + pad + 1 ≤ shoulder := Nat.le_mul_of_pos_right _ M.pos
  have hReach : space + 2 * radius + (M : ℤ) < (shoulder : ℤ) := by
    rw [← hDemand]
    exact Int.ofNat_lt.mpr (by omega)
  obtain ⟨roomFloor, select⟩ := select arrayGap shoulder
    (by omega) (by omega) (dvd_mul_left _ _) space hSpace hReach
  refine ⟨roomFloor, ?_⟩
  intro ι I B E F core physical hCount hF hE hSep hEW hSpan hZero chart mark room hChart hRoom hRoomW hRoomFar
    start height hHeight S hSMargin hOutside
  have hFSub (p : ι) (hp : p ∈ I) := (hF p hp).finsetCells_subset
  have hESub (p : ι) (hp : p ∈ I) := (hE p hp).finsetCells_subset
  have hDiv (R : Box 3) (hR : R ∈ ContinuousRectangleTilings.deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have hCore : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) core = 0 :=
    cap_core_projected_zero_of_neutral_collars (hP.deleteAxisPalette movie) M hDiv I B.finsetCells
      (fun p => (E p).finsetCells) (fun p => (F p).finsetCells) hFSub hESub hSep
      (fun p hp => (S ⟨p, hp⟩).charge) hZero
  obtain ⟨U, hUCount, hUHeight, hUNest, hUGap, hUPair, hUSep, hUW, hUOutside,
    ⟨R, hRMargin⟩, H, hHPos, hHWidth⟩ :=
    select B I E hCount hE hSep hCore chart mark room start height hChart hRoom hRoomW
      ((le_max_left _ _).trans hHeight)
  let box (p : ArrayCarrier P) := arrayFootprint movie (U.atom p) scale
  let outer (p : ArrayCarrier P) := ambientColumnCollar room (box p) shoulder
  let K := I.disjSum U.carriers
  let big : ι ⊕ ArrayCarrier P → HalfOpenLatticeBox 3 := Sum.elim E outer
  let small : ι ⊕ ArrayCarrier P → HalfOpenLatticeBox 3 := Sum.elim F box
  have hRoomCore : room.finsetCells ⊆ core := hRoom.finsetCells_subset.trans (chart.cell_subset mark)
  have hRoomB (p : ArrayCarrier P) (hp : p ∈ U.carriers) : room.IsNestedIn B := by
    have hRoomPos (j : Fin 3) : room.lower j < room.upper j := by
      have h := hUW p hp j
      have hl := (hUNest p hp).2 j
      have hp := Int.ofNat_lt.mpr hPad
      omega
    exact HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset hRoomPos (hRoomCore.trans Finset.sdiff_subset)
  have hOuterNest (p : ArrayCarrier P) (hp : p ∈ U.carriers) : (outer p).IsNestedIn B := fun j =>
    ⟨(hRoomB p hp j).1.trans ((hUNest p hp).2 j).1, ((hUNest p hp).2 j).2.1,
      ((hUNest p hp).2 j).2.2.trans (hRoomB p hp j).2.2⟩
  have hHeldNest (p : ArrayCarrier P) (hp : p ∈ U.carriers) : (box p).IsNestedIn room := fun j =>
    ⟨((hUNest p hp).2 j).1.trans ((hUNest p hp).1 j).1, ((hUNest p hp).1 j).2.1,
      ((hUNest p hp).1 j).2.2.trans ((hUNest p hp).2 j).2.2⟩
  have hCross (p : ι) (hp : p ∈ I) (q : ArrayCarrier P) (hq : q ∈ U.carriers) :
      Disjoint (E p).finsetCells (outer q).finsetCells := by
    have hd : Disjoint core (I.biUnion (fun p => (E p).finsetCells)) := Finset.sdiff_disjoint
    exact (hd.mono ((hUNest q hq).2.finsetCells_subset.trans hRoomCore)
      (Finset.subset_biUnion_of_mem (fun p => (E p).finsetCells) hp)).symm
  have hKNest (p : ι ⊕ ArrayCarrier P) (hp : p ∈ K) :
      (small p).IsNestedIn (big p) ∧ (big p).IsNestedIn B ∧ ∀ j, (big p).lower j < (big p).upper j := by
    cases p with
    | inl p =>
      have hp := Finset.inl_mem_disjSum.mp hp
      exact ⟨hF p hp, hE p hp, fun j => lt_of_sub_pos ((Int.ofNat_lt.mpr hPad).trans_le (hEW p hp j))⟩
    | inr p =>
      have hp := Finset.inr_mem_disjSum.mp hp
      exact ⟨(hUNest p hp).1, hOuterNest p hp, fun j => lt_of_sub_pos ((Int.ofNat_lt.mpr hPad).trans_le (hUW p hp j))⟩
  have hKDis : (K : Set (ι ⊕ ArrayCarrier P)).PairwiseDisjoint fun p => (big p).finsetCells := by
    intro p hp q hq hn
    rcases p with p | p <;> rcases q with q | q
    · exact hSep (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq)
        (fun h => hn (congrArg Sum.inl h))
    · exact hCross p (Finset.inl_mem_disjSum.mp hp) q (Finset.inr_mem_disjSum.mp hq)
    · exact (hCross q (Finset.inl_mem_disjSum.mp hq) p (Finset.inr_mem_disjSum.mp hp)).symm
    · exact hUSep (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq)
        (fun h => hn (congrArg Sum.inr h))
  have hBigRead : K.biUnion (fun p => (big p).finsetCells) =
      I.biUnion (fun p => (E p).finsetCells) ∪ U.carriers.biUnion (fun p => (outer p).finsetCells) := by
    rw [show (fun p => (big p).finsetCells) =
      Sum.elim (fun p => (E p).finsetCells) (fun p => (outer p).finsetCells) from
        funext (fun p => by cases p <;> rfl)]
    exact cap_biUnion_disjSum I U.carriers (fun p => (E p).finsetCells) (fun p => (outer p).finsetCells)
  have hSmallRead : K.biUnion (fun p => (small p).finsetCells) = physical ∪ U.footprintSupport := by
    rw [show (fun p => (small p).finsetCells) =
      Sum.elim (fun p => (F p).finsetCells) (fun p => (box p).finsetCells) from
        funext (fun p => by cases p <;> rfl)]
    exact cap_biUnion_disjSum I U.carriers (fun p => (F p).finsetCells) (fun p => (box p).finsetCells)
  have hCoreRead : core \ U.carriers.biUnion (fun p => (outer p).finsetCells) =
      B.finsetCells \ K.biUnion (fun p => (big p).finsetCells) := by
    rw [hBigRead]
    ext u
    simp only [core, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hHMargin (p : Fin H.count) (j : Fin 3) :=
    H.boundaryGaps_of_inventoryComplement B I U.carriers E outer M width limit pad
      (Int.ofNat_lt.mpr hPad) hE hOuterNest hEW hUW hSep hUSep hCross
      (fun p j => hPadWidth.trans (hHWidth p j)) p j
  obtain ⟨cover, _, _, hWall, hWidth, hFar⟩ :=
    H.exists_wallSplit_with_indexed_minimum_splitMargins B (fun _ => pad) M.pos
      (hPad.trans_le (le_max_right _ _)) (fun _ => hPad) (hPad.trans_le hPadFar)
      (fun p => hPadWidth.trans (hHWidth p (H.normal p)))
      (Finset.sdiff_subset.trans Finset.sdiff_subset)
      (fun p => by simpa only [max_self] using hSpan (H.normal p))
      (fun p => hHMargin p (H.normal p))
  let C := cover.castRegion hCoreRead
  have hCPos : 0 < C.count := by
    let p : Fin H.count := ⟨0, hHPos⟩
    let u := (H.box p).lower
    have hu : u ∈ (H.box p).finsetCells := ((H.box p).mem_finsetCells_iff u).mpr fun j =>
      ⟨le_rfl, lt_of_sub_pos (lt_of_lt_of_le (Int.ofNat_lt.mpr (hPad.trans_le (le_max_right _ _))) (hHWidth p j))⟩
    have hu' := hCoreRead ▸ H.box_subset p hu
    rw [← C.cover] at hu'
    obtain ⟨i, _, _⟩ := Finset.mem_biUnion.mp hu'
    exact Nat.zero_lt_of_lt i.isLt
  let offset := roundUpMultiple (M : ℕ) radius
  obtain ⟨hd, hl, hu⟩ := roundUpMultiple_spec M.pos radius
  let baseline (p : Fin C.count) (j : Fin 3) := (C.box p).lower j + offset
  have hBaseline (p : Fin C.count) (j : Fin 3) (hj : j ≠ C.normal p) :
      (C.box p).lower j + radius ≤ baseline p j ∧ baseline p j + radius < (C.box p).upper j ∧
      (M : ℤ) ∣ baseline p j - (C.box p).lower j := by
    have hp := (C.geometry p).transverseFat j hj
    change radius ≤ offset at hl
    change offset < radius + (M : ℤ) at hu
    dsimp only [baseline]
    rw [add_sub_cancel_left]
    exact ⟨by omega, by omega, hd⟩
  let collars (p : ↥K) : CapCollarPrimitives P M movie start height radius space (big p.val) (small p.val) :=
    match p with
    | ⟨.inl q, hq⟩ => S ⟨q, Finset.inl_mem_disjSum.mp hq⟩
    | ⟨.inr q, hq⟩ => R ⟨q, Finset.inr_mem_disjSum.mp hq⟩
  have hKOut (p : ι ⊕ ArrayCarrier P) (hp : p ∈ K) (Q : HalfOpenLatticeBox 3) :
      Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (big p) 0 → Q.SeparatedBy (small p) space := by
    rcases p with p | p
    · exact hOutside p (Finset.inl_mem_disjSum.mp hp) Q
    · intro _ _
      exact hUOutside p (Finset.inr_mem_disjSum.mp hp) Q
  let slots := Σ p : ↥K, Fin (collars p).count
  have hPrimitive (p : Fin C.count ⊕ slots) :
      let j := Sum.elim C.normal (fun q => (collars q.1).normal q.2) p
      let Q := Sum.elim C.box (fun q => (collars q.1).box q.2) p
      (pad : ℤ) ≤ Q.upper j - Q.lower j ∧
      (Q.lower j = B.lower j ∨ (pad : ℤ) ≤ Q.lower j - B.lower j) ∧
      (Q.upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - Q.upper j) ∧
      ((far : ℤ) ≤ Q.lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - Q.upper j) := by
    rcases p with p | ⟨⟨p, hp⟩, q⟩
    · exact ⟨hWidth p, (hWall p).1, (hWall p).2, hFar p⟩
    · rcases p with p | p
      · dsimp only [Sum.elim_inr, collars]
        obtain ⟨hw, hl, hu, hf⟩ := hSMargin ⟨p, Finset.inl_mem_disjSum.mp hp⟩ q
        exact ⟨hw, Or.inr (by omega), Or.inr (by omega), hf⟩
      · dsimp only [Sum.elim_inr, collars]
        let p' : ↥U.carriers := ⟨p, Finset.inr_mem_disjSum.mp hp⟩
        obtain ⟨hw, hl, hu⟩ := hRMargin p' q
        have hB := hRoomB p p'.property ((R p').normal q)
        dsimp only [p'] at hw hl hu hB
        refine ⟨hw, Or.inr (by omega), Or.inr (by omega), Or.inl ?_⟩
        rcases hRoomFar with hf | hf
        · have h := Int.ofNat_le.mpr hf
          omega
        · have h := hf ((R p').normal q)
          dsimp only [p'] at h
          omega
  have hKCount : K.card ≤ capCount + bound := by
    rw [Finset.card_disjSum]
    exact Nat.add_le_add hCount hUCount
  obtain ⟨channels, ports, hPortsPos, hWidths, hPair, hSafe, hAvoid, hTransverse, hNormal, hSub, hTile⟩ :=
    prepare K B big small movie start height width (2 * limit) (capCount + bound) pad space far
      C baseline collars hKCount ((le_max_right _ _).trans hHeight) hKNest hKDis hBaseline hKOut hPrimitive
  rw [hSmallRead] at hSub hTile
  refine ⟨U, channels, ports, hPortsPos hCPos, hUCount, hUHeight, hHeldNest,
    hUGap, hUPair, hWidths, hPair, ?_, ?_, ?_, hTransverse, hNormal, ?_, ?_, hSub, hTile⟩
  · intro p q hq
    exact hSafe p (.inl q) (Finset.inl_mem_disjSum.mpr hq)
  · intro p q hq
    exact hSafe p (.inr q) (Finset.inr_mem_disjSum.mpr hq)
  · intro p q hq
    exact hAvoid p ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩ hq
  · exact Finset.biUnion_subset.mpr (fun p hp =>
      (hUNest p hp).1.finsetCells_subset.trans ((hOuterNest p hp).finsetCells_subset))
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hCross p hp q hq)
      ((hF p hp).finsetCells_subset hv) ((hUNest q hq).1.finsetCells_subset hu)



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_guardedChartCapOpenPorts_onFixedRoom_far_four_p2mProof_0f4425c4b1cf := @ContinuousRectangleTilings.TwoAxisCondition.exists_guardedChartCapOpenPorts_onFixedRoom_far_four_p2mProof_0f4425c4b1cf
