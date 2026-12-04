-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_guardedArrayGridStrips_countFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:12:26.141371+00:00
-- url     : https://prove2.me/submissions/e73407d9-2b44-41ea-8ce5-90c605c0e376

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_76.hex_0d.Def_RectangleTilingsThreeStageArrayMovie
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_26.hex_0b.Def_RectangleTilingsGuardedArrayStripCore
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_ea.hex_51.Def_RectangleTilingsProtectedFinalArrayCapStage
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_2d.hex_49.Def_RectangleTilingsCapLookaheadExtent
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_50.hex_d0.Def_RectangleTilingsFlexibleCapCollarPrimitives
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_87.hex_01.Def_RectangleTilingsCountedTrackShoulders
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_de.hex_42.Def_RectangleTilingsArrayInventory
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Theorems.hex_9a.hex_d3.Thm_ContinuousRectangleTilings_ProjectedArray_exists_indexedProtectedArrayGridJoin
import Theorems.hex_5b.hex_a2.Thm_ContinuousRectangleTilings_ProjectedArray_exists_positiveParallelArrayStrip_four
import Theorems.hex_2a.hex_4c.Thm_ContinuousRectangleTilings_ProjectedArray_exists_guardedPrescribedBirthRow_countFirst_four
import Theorems.hex_66.hex_70.Thm_ContinuousRectangleTilings_ProjectedArray_guardedArrayStripCore_positive_rims

/-! Place a neutral birth or death between the literal array boundaries. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem neutral_row_of_footprintCharge_zero {n k : ℕ} (M : ℕ+) (a : Fin n → Atom P)
    (hHeight : ∀ j, (a j).height = k)
    (hZero : ∑ j, footprintCharge M movie (a j) = 0) :
    inventoryCharge M movie (indexedArrayInventory a) = 0 := by
  change (((Finset.univ : Finset (Fin n)).val.map a).map (atomCharge M movie)).sum = 0
  rw [Multiset.map_map]
  change ∑ j, atomCharge M movie (a j) = 0
  simp only [atomCharge, hHeight, ← Finset.sum_mul, ← map_sum, hZero, map_zero, zero_mul]



end ContinuousRectangleTilings.ProjectedArray

end

/-! Simultaneous movie stages in disjoint projected rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

namespace ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
variable {base₁ base₂ : Finset (Site 3)} {height : ℕ}

private theorem positiveFootprint (p : ArrayCarrier P) (hScale : 0 < scale) :
    p.2 ∈ (arrayFootprint movie (⟨p.1, p.2, 0⟩ : Atom P) scale).finsetCells := by
  apply ((arrayFootprint movie (⟨p.1, p.2, 0⟩ : Atom P) scale).mem_finsetCells_iff _).mpr
  intro j
  change p.2 j ≤ p.2 j ∧ p.2 j < p.2 j + ((scale * (deleteAxisBox movie p.1.val j : ℕ) : ℕ) : ℤ)
  exact ⟨le_rfl, lt_add_of_pos_right _ (by exact_mod_cast Nat.mul_pos hScale (deleteAxisBox movie p.1.val j).pos)⟩

theorem disjointCarriers {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height)
    (hApart : Disjoint base₁ base₂) (hScale : 0 < scale) : Disjoint A.carriers B.carriers := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hm := positiveFootprint (movie := movie) p hScale
  exact Finset.disjoint_left.mp hApart ((hA p hp).2 hm) ((hB p hq).2 hm)



private theorem spatialUnion_atom_left {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    {p : ArrayCarrier P} (hp : p ∈ A.carriers) : (A.spatialUnion B hA hB hApart).atom p = A.atom p := by
  simp only [atom, spatialUnion, if_pos hp]

private theorem spatialUnion_atom_right {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) {p : ArrayCarrier P} (hp : p ∈ B.carriers) :
    (A.spatialUnion B hA hB hApart).atom p = B.atom p := by
  have hn : p ∉ A.carriers := fun ha => Finset.disjoint_left.mp (disjointCarriers hA hB hApart hScale) ha hp
  simp only [atom, spatialUnion, if_neg hn]

theorem spatialUnion_fits {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) : (A.spatialUnion B hA hB hApart).Fits (base₁ ∪ base₂) height := by
  intro p hp
  change p ∈ A.carriers ∪ B.carriers at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · have h := hA p hp
    change ((A.spatialUnion B hA hB hApart).atom p).height ≤ height ∧ _
    rw [spatialUnion_atom_left hA hB hApart hp]
    exact ⟨h.1, h.2.trans Finset.subset_union_left⟩
  · have h := hB p hp
    change ((A.spatialUnion B hA hB hApart).atom p).height ≤ height ∧ _
    rw [spatialUnion_atom_right hA hB hApart hScale hp]
    exact ⟨h.1, h.2.trans Finset.subset_union_right⟩

private theorem spatialUnion_regions {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) (F : Atom P → Finset (Site 4)) :
    (A.spatialUnion B hA hB hApart).carriers.biUnion (fun p => F ((A.spatialUnion B hA hB hApart).atom p)) =
      A.carriers.biUnion (fun p => F (A.atom p)) ∪ B.carriers.biUnion (fun p => F (B.atom p)) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p, hp, hu⟩
    change p ∈ A.carriers ∪ B.carriers at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Or.inl ⟨p, hp, (spatialUnion_atom_left hA hB hApart hp) ▸ hu⟩
    · exact Or.inr ⟨p, hp, (spatialUnion_atom_right hA hB hApart hScale hp) ▸ hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨p, Finset.mem_union_left _ hp, (spatialUnion_atom_left hA hB hApart hp).symm ▸ hu⟩
    · exact ⟨p, Finset.mem_union_right _ hp, (spatialUnion_atom_right hA hB hApart hScale hp).symm ▸ hu⟩

theorem spatialUnion_below {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) (start : ℤ) :
    (A.spatialUnion B hA hB hApart).below start = A.below start ∪ B.below start :=
  spatialUnion_regions hA hB hApart hScale (fun a =>
    extrudedRegion movie start a.height (arrayFootprint movie a scale).finsetCells)

theorem spatialUnion_above {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) (start : ℤ) :
    (A.spatialUnion B hA hB hApart).above start height = A.above start height ∪ B.above start height :=
  spatialUnion_regions hA hB hApart hScale (fun a =>
    extrudedRegion movie (start + (a.height : ℤ)) (height - a.height) (arrayFootprint movie a scale).finsetCells)

end ArrayBoundary

namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
variable {base₁ base₂ : Finset (Site 3)} {start : ℤ} {height : ℕ}
variable {a b c d : ArrayBoundary P movie scale} {R S : Finset (Site 4)}

/-- An active array room may run at the same time as unrelated waiting
arrays. Each side of the projected partition retains its own outlets. -/
theorem spatialUnion (L : PositiveArrayStage base₁ a b R start height)
    (U : PositiveArrayStage base₂ c d S start height)
    (hApart : Disjoint base₁ base₂) (hScale : 0 < scale) :
    PositiveArrayStage (base₁ ∪ base₂)
      (a.spatialUnion c L.inputFits U.inputFits hApart)
      (b.spatialUnion d L.outputFits U.outputFits hApart) (R ∪ S) start height := by
  let X := extrudedRegion movie start height base₁
  let Y := extrudedRegion movie start height base₂
  have hBase : extrudedRegion movie start height (base₁ ∪ base₂) = X ∪ Y := by
    ext u
    simp only [X, Y, mem_extrudedRegion, Finset.mem_union]
    tauto
  have hXY : Disjoint X Y := extrudedRegion_disjoint movie start height hApart
  have hA := ArrayBoundary.below_subset L.inputFits start
  have hB := ArrayBoundary.above_subset L.outputFits start
  have hC := ArrayBoundary.below_subset U.inputFits start
  have hD := ArrayBoundary.above_subset U.outputFits start
  have hLeft : R ∪ (a.below start ∪ b.above start height) ⊆ X :=
    Finset.union_subset L.reserveSubset (Finset.union_subset hA hB)
  have hRight : S ∪ (c.below start ∪ d.above start height) ⊆ Y :=
    Finset.union_subset U.reserveSubset (Finset.union_subset hC hD)
  refine ⟨ArrayBoundary.spatialUnion_fits L.inputFits U.inputFits hApart hScale,
    ArrayBoundary.spatialUnion_fits L.outputFits U.outputFits hApart hScale, ?_, ?_, ?_, ?_⟩
  · rw [hBase]
    exact Finset.union_subset (L.reserveSubset.trans Finset.subset_union_left)
      (U.reserveSubset.trans Finset.subset_union_right)
  · rw [ArrayBoundary.spatialUnion_below _ _ _ hScale, ArrayBoundary.spatialUnion_above _ _ _ hScale]
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨L.boundaryDisjoint, hXY.mono hA hD⟩,
      Finset.disjoint_union_right.mpr ⟨hXY.symm.mono hC hB, U.boundaryDisjoint⟩⟩
  · rw [ArrayBoundary.spatialUnion_below _ _ _ hScale, ArrayBoundary.spatialUnion_above _ _ _ hScale]
    rw [show (a.below start ∪ c.below start) ∪ (b.above start height ∪ d.above start height) =
      (a.below start ∪ b.above start height) ∪ (c.below start ∪ d.above start height) by ac_rfl]
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨L.reserveDisjoint,
      hXY.mono L.reserveSubset (Finset.union_subset hC hD)⟩, Finset.disjoint_union_right.mpr
      ⟨hXY.symm.mono U.reserveSubset (Finset.union_subset hA hB), U.reserveDisjoint⟩⟩
  · rw [hBase, ArrayBoundary.spatialUnion_below _ _ _ hScale, ArrayBoundary.spatialUnion_above _ _ _ hScale]
    let XL := R ∪ (a.below start ∪ b.above start height)
    let YR := S ∪ (c.below start ∪ d.above start height)
    have hPart : (X ∪ Y) \ (XL ∪ YR) = (X \ XL) ∪ (Y \ YR) := by
      ext u
      have hX : u ∈ XL → u ∈ X := fun h => hLeft h
      have hY : u ∈ YR → u ∈ Y := fun h => hRight h
      have hDis : u ∈ X → u ∉ Y := fun h => Finset.disjoint_left.mp hXY h
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hR : (R ∪ S) ∪ ((a.below start ∪ c.below start) ∪ (b.above start height ∪ d.above start height)) =
        XL ∪ YR := by
      dsimp only [XL, YR]
      ac_rfl
    rw [hR, hPart]
    exact L.positive.union U.positive (hXY.mono Finset.sdiff_subset Finset.sdiff_subset)

end PositiveArrayStage

end ContinuousRectangleTilings.ProjectedArray

end

/-! Periodic array strips exactly cover a rectangular machine room. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem arrayGridStrip_lower (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) :
    (arrayGridStrip B axis width s).lower axis = B.lower axis + (s : ℤ) * (width : ℤ) := by
  simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab]

theorem arrayGridStrip_upper (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) :
    (arrayGridStrip B axis width s).upper axis = B.lower axis + ((s : ℤ) + 1) * (width : ℤ) := by
  simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab]

theorem arrayGridStrip_width (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) (j : Fin 3) :
    (arrayGridStrip B axis width s).upper j - (arrayGridStrip B axis width s).lower j =
      if j = axis then (width : ℤ) else B.upper j - B.lower j := by
  by_cases h : j = axis
  · subst j
    simp [arrayGridStrip_lower, arrayGridStrip_upper, add_mul]
  · simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne h, h]

theorem arrayGridStrip_periodic (B : HalfOpenLatticeBox 3) (axis : Fin 3) (M width s : ℕ)
    (hPeriod : (M : ℤ) ∣ (width : ℤ)) (hB : ∀ j, (M : ℤ) ∣ B.upper j - B.lower j) :
    ∀ j, (M : ℤ) ∣ (arrayGridStrip B axis width s).upper j -
      (arrayGridStrip B axis width s).lower j := by
  intro j
  rw [arrayGridStrip_width]
  split
  · exact hPeriod
  · exact hB j

theorem arrayGridStrips_pairwiseDisjoint (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width count : ℕ) :
    Pairwise (fun s t : Fin count =>
      Disjoint (arrayGridStrip B axis width s.val).finsetCells
        (arrayGridStrip B axis width t.val).finsetCells) := by
  have order (s t : Fin count) (h : s.val < t.val) :
      (arrayGridStrip B axis width s.val).upper axis ≤ (arrayGridStrip B axis width t.val).lower axis := by
    rw [arrayGridStrip_upper, arrayGridStrip_lower]
    have hStep : (s.val : ℤ) + 1 ≤ (t.val : ℤ) := by omega
    have hMul := mul_le_mul_of_nonneg_right hStep (Int.natCast_nonneg width)
    omega
  intro s t hn
  have hne : s.val ≠ t.val := fun h => hn (Fin.ext h)
  apply Finset.disjoint_left.mpr
  intro u hs ht
  have hS := ((arrayGridStrip B axis width s.val).mem_finsetCells_iff _).mp hs axis
  have hT := ((arrayGridStrip B axis width t.val).mem_finsetCells_iff _).mp ht axis
  rcases lt_or_gt_of_ne hne with h | h
  · exact hS.2.not_ge ((order s t h).trans hT.1)
  · exact hT.2.not_ge ((order t s h).trans hS.1)



end ContinuousRectangleTilings.ProjectedArray

end

/-! Phase compatibility of the literal array keys at a movie cut. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem carriers_eq_image_of_indexed {ι : Type*} (A : ArrayBoundary P movie scale)
    (I : Finset ι) (a : ι → ArrayCarrier P)
    (hCard : A.carriers.card = I.card)
    (hInjective : Set.InjOn a (I : Set ι))
    (hRead : ∀ j ∈ I, a j ∈ A.carriers) :
    A.carriers = I.image a := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact hRead j hj
  · exact le_of_eq (hCard.trans (Finset.card_image_of_injOn hInjective).symm)



end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

end

/-! Insert a literal array stage into its actual positive exterior. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
variable {base exterior : Finset (Site 3)} {A B : ArrayBoundary P movie scale}
variable {localPorts physical : Finset (Site 4)} {start : ℤ} {height : ℕ}

/-- Add a disjoint projected exterior with its own literal reserve.
The input and output arrays keep their exact carrier keys and heights. -/
theorem extendBase (S : PositiveArrayStage base A B localPorts start height)
    (hScale : 0 < scale) (hDis : Disjoint base exterior)
    (hPhysical : physical ⊆ extrudedRegion movie start height exterior)
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height exterior \ physical)) :
    PositiveArrayStage (base ∪ exterior) A B (localPorts ∪ physical) start height := by
  let E := ArrayBoundary.empty P movie scale
  have hIn : E.below start = ∅ := by simp [E, ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  have hOut : E.above start height = ∅ := by simp [E, ArrayBoundary.empty, ArrayBoundary.above, arrayOutputTail]
  have hEmpty : E.Fits exterior height := by simp [E, ArrayBoundary.Fits, ArrayBoundary.empty]
  have back : PositiveArrayStage exterior E E physical start height :=
    ⟨hEmpty, hEmpty, hPhysical, by simp [hIn, hOut], by simp [hIn, hOut],
      by simpa only [hIn, hOut, Finset.union_empty] using hFill⟩
  have all := S.spatialUnion back hDis hScale
  apply all.changeBoundaries
  · intro p hp
    exact ⟨(S.inputFits p hp).1, (S.inputFits p hp).2.trans Finset.subset_union_left⟩
  · intro p hp
    exact ⟨(S.outputFits p hp).1, (S.outputFits p hp).2.trans Finset.subset_union_left⟩
  · rw [ArrayBoundary.spatialUnion_below _ _ _ hScale, hIn, Finset.union_empty]
  · rw [ArrayBoundary.spatialUnion_above _ _ _ hScale, hOut, Finset.union_empty]

/-- Restore the whole ambient base after filling the stationary part
outside the machine room. -/
theorem inWholeBase {whole : Finset (Site 3)}
    (S : PositiveArrayStage base A B localPorts start height) (hScale : 0 < scale)
    (hSub : base ⊆ whole)
    (hPhysical : physical ⊆ extrudedRegion movie start height (whole \ base))
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height (whole \ base) \ physical)) :
    PositiveArrayStage whole A B (localPorts ∪ physical) start height := by
  have hWhole : base ∪ (whole \ base) = whole := by rw [Finset.union_comm, Finset.sdiff_union_of_subset hSub]
  have h := S.extendBase hScale Finset.sdiff_disjoint.symm hPhysical hFill
  rwa [hWhole] at h

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

end

/-! Cut periodic guard bands out of an array row and positively restore them
after the interior has emitted its literal ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open HalfOpenLatticeBox



theorem guardedArrayStripCore_width (B : HalfOpenLatticeBox 3) (axis j : Fin 3) (rim : ℕ) :
    (guardedArrayStripCore B axis rim).upper j - (guardedArrayStripCore B axis rim).lower j =
      B.upper j - B.lower j - if j = axis then 2 * (rim : ℤ) else 0 := by
  by_cases h : j = axis
  · subst j
    simp only [guardedArrayStripCore, axisSlab, Function.update_self, if_true]
    omega
  · simp only [guardedArrayStripCore, axisSlab, Function.update_of_ne h, if_neg h, sub_zero]

theorem guardedArrayStripCore_nested (B : HalfOpenLatticeBox 3) (axis : Fin 3) (rim : ℕ)
    (hB : ∀ j, B.lower j ≤ B.upper j) (hWidth : 2 * (rim : ℤ) ≤ B.upper axis - B.lower axis) :
    (guardedArrayStripCore B axis rim).IsNestedIn B := by
  intro j
  by_cases h : j = axis
  · subst j
    have hr : (0 : ℤ) ≤ (rim : ℤ) := Int.natCast_nonneg _
    simp only [guardedArrayStripCore, axisSlab, Function.update_self]
    exact ⟨by omega, by omega, by omega⟩
  · simp only [guardedArrayStripCore, axisSlab, Function.update_of_ne h, le_refl, true_and, and_true]
    exact hB j

theorem guardedArrayStripCore_periodic (M : ℕ+) (B : HalfOpenLatticeBox 3) (axis : Fin 3) (rim : ℕ)
    (hRim : (M : ℤ) ∣ (rim : ℤ)) (hB : ∀ j, (M : ℤ) ∣ B.upper j - B.lower j) (j : Fin 3) :
    (M : ℤ) ∣ (guardedArrayStripCore B axis rim).upper j - (guardedArrayStripCore B axis rim).lower j := by
  rw [guardedArrayStripCore_width]
  split
  · exact dvd_sub (hB j) (dvd_mul_of_dvd_right hRim _)
  · simpa only [sub_zero] using hB j

theorem guardedArrayStripCore_margin (B : HalfOpenLatticeBox 3) (axis : Fin 3) (rim : ℕ)
    (F : HalfOpenLatticeBox 3) (gap : ℕ)
    (h : ∀ j, B.lower j + ((rim + gap : ℕ) : ℤ) ≤ F.lower j ∧
      F.upper j + ((rim + gap : ℕ) : ℤ) ≤ B.upper j) (j : Fin 3) :
    (guardedArrayStripCore B axis rim).lower j + (gap : ℤ) ≤ F.lower j ∧
      F.upper j + (gap : ℤ) ≤ (guardedArrayStripCore B axis rim).upper j := by
  have hj := h j
  push_cast at hj
  by_cases ht : j = axis
  · subst j
    simp only [guardedArrayStripCore, axisSlab, Function.update_self]
    exact ⟨by omega, by omega⟩
  · have hr : (0 : ℤ) ≤ (rim : ℤ) := Int.natCast_nonneg _
    simp only [guardedArrayStripCore, axisSlab, Function.update_of_ne ht]
    exact ⟨by omega, by omega⟩

theorem guardedArrayStripCore_opposite_margin (B : HalfOpenLatticeBox 3) (axis : Fin 3)
    (rim : ℕ) (F G : HalfOpenLatticeBox 3) (hF : F.IsNestedIn (guardedArrayStripCore B axis rim))
    (hG : G.IsNestedIn (guardedArrayStripCore B axis rim)) :
    B.lower axis + (rim : ℤ) ≤ F.lower axis ∧ G.upper axis + (rim : ℤ) ≤ B.upper axis := by
  have hf := (hF axis).1
  have hg := (hG axis).2.2
  simp only [guardedArrayStripCore, axisSlab, Function.update_self] at hf hg
  exact ⟨hf, by omega⟩

theorem guardedArrayStrips_separated (B : HalfOpenLatticeBox 3) (axis : Fin 3)
    (rim width : ℕ) (s t : ℕ) (hst : s ≠ t) (G : ℤ) (hG : G ≤ (rim : ℤ))
    (F C : HalfOpenLatticeBox 3) (hF : F.IsNestedIn (guardedArrayStripCore (arrayGridStrip B axis width s) axis rim))
    (hC : C.IsNestedIn (arrayGridStrip B axis width t)) :
    F.SeparatedBy C G := by
  refine ⟨axis, ?_⟩
  have hr1 := (guardedArrayStripCore_opposite_margin _ _ _ F F hF hF).1
  have hr2 := (guardedArrayStripCore_opposite_margin _ _ _ F F hF hF).2
  have hs1 := (hC axis).1
  have hs2 := (hC axis).2.2
  rw [arrayGridStrip_lower] at hr1 hs1
  rw [arrayGridStrip_upper] at hr2 hs2
  have hw : (0 : ℤ) ≤ (width : ℤ) := Int.natCast_nonneg _
  rcases lt_or_gt_of_ne hst with ht | ht
  · left
    have hCast : (s : ℤ) + 1 ≤ (t : ℤ) := by omega
    have h := mul_le_mul_of_nonneg_right hCast hw
    omega
  · right
    have hCast : (t : ℤ) + 1 ≤ (s : ℤ) := by omega
    have h := mul_le_mul_of_nonneg_right hCast hw
    omega



end ContinuousRectangleTilings.ProjectedArray

end

/-! A cap's actual ports clear both kinds of native event workspace. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {face : ℤ}
  {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}

theorem footprint_positive (S : LiteralMoviePorts M movie face upper bound forward U)
    (p : Fin S.count) (j : Fin 3) : (S.footprint p).lower j < (S.footprint p).upper j := by
  change (S.box p).lower (movie.succAbove j) < (S.box p).upper (movie.succAbove j)
  by_cases he : movie.succAbove j = S.normal p
  · rw [he]
    exact S.normal_pos p
  · exact sub_pos.mp (S.transverse p (movie.succAbove j) he).1







end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

/-! Compile the true outward array ports with a late guard around every
live track, and restore the original full machine room. -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem exists_guardedArrayGridStrips_countFirst_four_p2mProof_b44f42381c42 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ pad minScale : ℕ, 0 < pad ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ countBound : ℕ, ∃ bound : ℕ, ∀ space : ℕ, ∃ gap room : ℕ,
    ∀ {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (axis : Fin 3)
      (width rows : ℕ) (label : ι → Fin rows) (mode : Fin rows → Option ℕ) (start : ℤ) (H : ℕ),
    let Q (q : Fin rows) := arrayGridStrip B axis width q.val
    let row (q : Fin rows) := I.filter (fun p => label p = q)
    let key := fun p => (a p).carrier
    I.card ≤ countBound → 0 < width → (M : ℤ) ∣ (width : ℤ) →
    B.upper axis = B.lower axis + (rows : ℤ) * (width : ℤ) →
    (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
    (∀ q j, (room : ℤ) ≤ (Q q).upper j - (Q q).lower j) →
    (M : ℕ) ∣ H →
    (∀ p ∈ I, (mode (label p)).getD (a p).height ≤ H) →
    (∀ p ∈ I, ∀ j, (Q (label p)).lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ (Q (label p)).upper j) →
    ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
      (arrayFootprint movie (a q) scale) (gap : ℤ)) →
    (∀ q k, mode q = some k → 0 < k → pad ≤ k ∧ k + pad ≤ H ∧
      (∑ p ∈ row q, footprintCharge M movie (a p)) = 0) →
    Set.InjOn key (I : Set ι) →
    ∃ A Z : ArrayBoundary P movie scale, ∃ U : Finset (Site 4),
      A.carriers = (I.filter fun p => mode (label p) = none).image key ∧
      Z.carriers = I.image key ∧
      (∀ p ∈ I, mode (label p) = none → A.height (key p) = (a p).height) ∧
      (∀ p ∈ I, Z.height (key p) = (mode (label p)).getD (a p).height) ∧
      PositiveArrayStage B.finsetCells A Z U start H ∧
      ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) (rows * bound) true U,
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, q ∈ I → (S.footprint p).SeparatedBy (arrayFootprint movie (a q) scale) (space : ℤ)) := by
  obtain ⟨D, hD, old⟩ := exists_positiveParallelArrayStrip_four hP movie
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨oldPad, oldUpper, oldMin, hOldPad, _, hOldMin, old⟩ := old M hM hDM
  obtain ⟨C, hC, hFloor, birth⟩ := exists_guardedPrescribedBirthRow_countFirst_four hP M hM movie floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨newPad, newMin, _, _, birth⟩ := birth guard hGuard
  let pad := max oldPad newPad
  let minimum := max oldMin newMin
  refine ⟨pad, minimum, hOldPad.trans_le (le_max_left _ _),
    hOldMin.trans_le (le_max_left _ _), ?_⟩
  intro scale hs hMod maxCount
  obtain ⟨oldGap, oldRoom, _, old⟩ := old scale ((le_max_left _ _).trans hs) hMod maxCount
  obtain ⟨bound, birth⟩ := birth scale ((le_max_right _ _).trans hs) hMod maxCount
  refine ⟨bound, ?_⟩
  intro space
  obtain ⟨newGap, newRoom, birth⟩ := birth space
  let rim := max guard.toNat space * (M : ℕ)
  have hRimG : guard ≤ (rim : ℤ) := by
    rw [← Int.toNat_of_nonneg hGuard]
    exact Int.ofNat_le.mpr ((le_max_left _ _).trans (Nat.le_mul_of_pos_right _ M.pos))
  have hRimS : (space : ℤ) ≤ (rim : ℤ) :=
    Int.ofNat_le.mpr ((le_max_right _ _).trans (Nat.le_mul_of_pos_right _ M.pos))
  have hRim : (M : ℤ) ∣ (rim : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)
  let gap := max oldGap (rim + newGap)
  let room := max oldRoom (2 * rim + newRoom)
  refine ⟨gap, room, ?_⟩
  intro ι I a B axis width rows label mode start H Q row key hCount hw hWM hOuter hBP hRoom hH hFit
    hMargin hApart hNeutral hInj
  have hScale : 0 < scale := (hOldMin.trans_le (le_max_left _ _)).trans_le hs
  have margin (g : ℕ) (hg : g ≤ gap) (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (Q (label p)).lower j + (g : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (g : ℤ) ≤ (Q (label p)).upper j := by
    have hh := hMargin p hp j
    have hg' : (g : ℤ) ≤ gap := Int.ofNat_le.mpr hg
    omega
  have apart (g : ℕ) (hg : g ≤ gap) :
      ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (g : ℤ)) :=
    fun _ hp _ hq hne => (hApart hp hq hne).lower_gap (Int.ofNat_le.mpr hg)
  let E (q : Fin rows) := guardedArrayStripCore (Q q) axis rim
  let F (p : ι) := arrayFootprint movie (a p) scale
  have hPeriodic (q : Fin rows) := arrayGridStrip_periodic B axis M width q.val hWM hBP
  have hRimRoom (q : Fin rows) (j : Fin 3) :
      (2 * (rim : ℤ) + (newRoom : ℤ)) ≤ (Q q).upper j - (Q q).lower j := by
    have hh := (Int.ofNat_le.mpr (le_max_right oldRoom (2 * rim + newRoom))).trans (hRoom q j)
    push_cast at hh
    exact hh
  have hQOrdered (q : Fin rows) (j : Fin 3) : (Q q).lower j ≤ (Q q).upper j := by
    have h := hRimRoom q j
    have h₁ : (0 : ℤ) ≤ rim := Int.natCast_nonneg _
    have h₂ : (0 : ℤ) ≤ newRoom := Int.natCast_nonneg _
    omega
  have hRimFits (q : Fin rows) : 2 * (rim : ℤ) ≤ (Q q).upper axis - (Q q).lower axis := by
    have hh := hRimRoom q axis
    have hd : (0 : ℤ) ≤ newRoom := Int.natCast_nonneg _
    omega
  have hNested (p : ι) (hp : p ∈ I) : (F p).IsNestedIn (Q (label p)) := by
    intro j
    have hm := margin 0 (Nat.zero_le _) p hp j
    have hF : (F p).lower j ≤ (F p).upper j := by
      have h := arrayFootprint_width movie (a p) scale j
      change (F p).upper j - (F p).lower j = _ at h
      rw [← sub_nonneg]
      rw [h]
      positivity
    simpa only [F, Nat.cast_zero, add_zero] using And.intro hm.1 (And.intro hF hm.2)
  let Outlet (U : Finset (Site 4)) := LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) bound true U
  have localRow (q : Fin rows) :
      ∃ A Z : ArrayBoundary P movie scale, ∃ U : Finset (Site 4), ∃ S : Outlet U,
        A.carriers = (if (mode q).isSome then ∅ else (row q).image key) ∧
        Z.carriers = (row q).image key ∧
        (∀ p ∈ row q, mode q = none → A.height (key p) = (a p).height) ∧
        (∀ p ∈ row q, Z.height (key p) = (mode q).getD (a p).height) ∧
        PositiveArrayStage (Q q).finsetCells A Z U start H ∧
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p t => (S.footprint p).SeparatedBy (S.footprint t) guard) ∧
        (∀ p, (S.footprint p).IsNestedIn (E q)) ∧
        (∀ p t, t ∈ row q → (S.footprint p).SeparatedBy (F t) (space : ℤ)) := by
    by_cases ha : ∃ k, mode q = some k ∧ 0 < k
    · obtain ⟨k, hMode, hk⟩ := ha
      obtain ⟨hPad, hHpad, hCharge⟩ := hNeutral q k hMode hk
      let n := (row q).card
      let e : Fin n ≃ ↥(row q) := (row q).equivFin.symm
      let b (j : Fin n) : Atom P := {a (e j).val with height := k}
      have hCharge' : (∑ j, footprintCharge M movie (b j)) = 0 := by
        change (∑ j, footprintCharge M movie (a (e j).val)) = 0
        rw [e.sum_comp (fun p : ↥(row q) => footprintCharge M movie (a p.val))]
        exact (Finset.sum_attach _ _).trans hCharge
      have hB (j : Fin 3) : (newRoom : ℤ) ≤ (E q).upper j - (E q).lower j := by
        rw [guardedArrayStripCore_width]
        have hh := hRimRoom q j
        have hp : (0 : ℤ) ≤ rim := Int.natCast_nonneg _
        split <;> omega
      have hr (t : ↥(row q)) := Finset.mem_filter.mp t.property
      obtain ⟨Z, U, S, hCard, hAtoms, hHeight, hStage, hWidths, hSep, hClear, hFoot⟩ :=
        birth b (E q) start k H ((Finset.card_filter_le _ _).trans hCount) (fun _ => rfl)
          (neutral_row_of_footprintCharge_zero M b (fun _ => rfl) hCharge')
          ((le_max_right _ _).trans hPad)
          ((Nat.add_le_add_left (le_max_right oldPad newPad) k).trans hHpad)
          hB (guardedArrayStripCore_periodic M (Q q) axis rim hRim (hPeriodic q))
          (fun p j => guardedArrayStripCore_margin (Q q) axis rim (F (e p).val) newGap
            (by simpa only [(hr (e p)).2] using margin (rim + newGap) (le_max_right _ _) _ (hr (e p)).1) j)
          (fun p t hpt => apart newGap ((Nat.le_add_left _ _).trans (le_max_right _ _))
            (hr (e p)).1 (hr (e t)).1 (fun h => hpt (e.injective (Subtype.ext h))))
      have hZ : Z.carriers = (row q).image key := by
        apply Z.carriers_eq_image_of_indexed (row q) key hCard (hInj.mono (Finset.filter_subset _ _))
        intro p hp
        have hh := (hAtoms (e.symm ⟨p, hp⟩)).1
        simpa only [b, Equiv.apply_symm_apply] using hh
      have hStage' := hStage.inWholeBase hScale
        (guardedArrayStripCore_nested (Q q) axis rim (hQOrdered q) (hRimFits q)).finsetCells_subset
        (physical := ∅) (Finset.empty_subset _)
        (by simpa only [Finset.sdiff_empty] using (guardedArrayStripCore_positive_rims hP M hM movie start H hH (Q q) axis rim hRim
            (hQOrdered q) (hRimFits q) (hPeriodic q)))
      rw [Finset.union_empty] at hStage'
      refine ⟨ArrayBoundary.empty P movie scale, Z, U, S, by simp [hMode, ArrayBoundary.empty], hZ,
        ?_, ?_, hStage', hWidths, hSep, ?_, ?_⟩
      · intro _ _ h
        rw [hMode] at h
        cases h
      · intro p hp
        rw [hMode, Option.getD_some]
        exact hHeight _ (hZ.symm ▸ Finset.mem_image_of_mem _ hp)
      · intro p
        exact HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (S.footprint_positive p) (hFoot p)
      · intro p t ht
        have hh := hClear p (e.symm ⟨t, ht⟩)
        simpa only [b, F, Equiv.apply_symm_apply] using hh
    · obtain ⟨A, Z, U, hA, hZ, hRA, hRZ, hStage, hPort⟩ := old (row q) a (Q q) (mode q) start H
        ((Finset.card_filter_le _ _).trans hCount)
        (fun j => (Int.ofNat_le.mpr (le_max_left oldRoom _)).trans (hRoom q j))
        (hPeriodic q) hH
        (fun p hp => by have hh := Finset.mem_filter.mp hp; simpa only [hh.2] using hFit p hh.1)
        (fun p hp j => by
          have hh := Finset.mem_filter.mp hp
          simpa only [hh.2] using margin oldGap (le_max_left _ _) p hh.1 j)
        ((apart oldGap (le_max_left _ _)).mono (Finset.filter_subset _ _))
        (fun k hmode hk => (ha ⟨k, hmode, hk⟩).elim)
        (hInj.mono (Finset.filter_subset _ _))
      obtain rfl | ⟨k, hk, hp, _⟩ := hPort
      · exact ⟨A, Z, ∅, LiteralMoviePorts.empty M movie _ _ _ true, hA, hZ, hRA, hRZ, hStage,
          fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
      · exact (ha ⟨k, hk, hp⟩).elim
  choose A Z ports S hA hZ hRA hRZ hStage hWidth hSep hInside hClear using localRow
  obtain ⟨Aall, Zall, hAall, hZall, hRAall, hRZall, hAll⟩ :=
    exists_indexedProtectedArrayGridJoin I a B axis width rows label mode start H A Z ports
      hScale hw hOuter hA hZ hRA hRZ hStage
  have hDis : Pairwise fun q r => Disjoint (ports q) (ports r) := by
    intro q r hne
    exact (extrudedRegion_disjoint movie start H (arrayGridStrips_pairwiseDisjoint B axis width rows hne)).mono
      (hStage q).reserveSubset (hStage r).reserveSubset
  let R := LiteralMoviePorts.biUnion ports S hDis
  let e : Fin R.count ≃ (Σ q : Fin rows, Fin (S q).count) := (Fintype.equivFin _).symm
  have hRead (p : Fin R.count) : R.footprint p = (S (e p).1).footprint (e p).2 := rfl
  have hBox (p : Fin R.count) : R.box p = (S (e p).1).box (e p).2 := rfl
  have hNormal (p : Fin R.count) : R.normal p = (S (e p).1).normal (e p).2 := rfl
  have hBound : Fintype.card (Fin rows) * bound = rows * bound := by rw [Fintype.card_fin]
  have hPacks : ∃ T : LiteralMoviePorts M movie (start + (H : ℤ))
      (C + (M : ℕ)) (Fintype.card (Fin rows) * bound) true (Finset.univ.biUnion ports),
      (∀ p j, j ≠ T.normal p → (C : ℤ) ≤ (T.box p).upper j - (T.box p).lower j ∧
        (T.box p).upper j - (T.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
      Pairwise (fun p q => (T.footprint p).SeparatedBy (T.footprint q) guard) ∧
      (∀ p q, q ∈ I → (T.footprint p).SeparatedBy (F q) (space : ℤ)) := by
    refine ⟨R, ?_, ?_, ?_⟩
    · intro p j hj
      rw [hNormal] at hj
      rw [hBox]
      exact hWidth (e p).1 (e p).2 j hj
    · intro p q hpq
      rw [hRead, hRead]
      generalize h1 : e p = u
      generalize h2 : e q = v
      have hv : u ≠ v := fun he => hpq (e.injective (h1.trans (he.trans h2.symm)))
      rcases u with ⟨i, p⟩
      rcases v with ⟨j, q⟩
      by_cases hij : i = j
      · subst j
        exact hSep i (fun he => hv (by cases he; rfl))
      · exact guardedArrayStrips_separated B axis rim width i.val j.val
          (fun h => hij (Fin.ext h)) guard hRimG _ _ (hInside i p)
          (fun t => let a := hInside j q t; let b := guardedArrayStripCore_nested (Q j) axis rim (hQOrdered j) (hRimFits j) t; ⟨b.1.trans a.1, a.2.1, a.2.2.trans b.2.2⟩)
    · intro p t ht
      rw [hRead]
      by_cases he : label t = (e p).1
      · exact hClear _ _ _ (Finset.mem_filter.mpr ⟨ht, he⟩)
      · exact guardedArrayStrips_separated B axis rim width (e p).1.val (label t).val
          (fun h => he (Fin.ext h).symm) _ hRimS _ _ (hInside _ _) (hNested t ht)
  rw [hBound] at hPacks
  exact ⟨Aall, Zall, _, hAall, hZall, hRAall, hRZall, hAll, hPacks⟩





end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_guardedArrayGridStrips_countFirst_four_p2mProof_b44f42381c42 := @ContinuousRectangleTilings.ProjectedArray.exists_guardedArrayGridStrips_countFirst_four_p2mProof_b44f42381c42
