-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_shoulderedCompileWallGuardedActualEvent_withHeldRooms_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:44:09.936493+00:00
-- url     : https://prove2.me/submissions/33782fc8-7ad0-4f01-98a4-6cbcd8f747f3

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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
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
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_63.hex_c7.Def_RectangleTilingsTrimmedCohortArrays
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_f8.hex_59.Def_RectangleTilingsWallStartingStage
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_a4.hex_6e.Def_RectangleTilingsLiteralStageLimits
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_30.hex_27.Def_RectangleTilingsShoulderedUpperPrimitives
import Definitions.hex_e8.hex_b6.Def_RectangleTilingsOrdinarySourceFarMargin
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_b7.hex_a2.Def_RectangleTilingsAtlasEndpointGaps
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
import Definitions.hex_2f.hex_62.Def_RectangleTilingsRegularLeadCohortCore
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_ff.hex_51.Def_RectangleTilingsProjectedCornerTubeClearance
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_a3.hex_d6.Def_RectangleTilingsStartingStreamEnclosure
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_39.hex_e9.Def_RectangleTilingsStartingColumnCollarCore
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Theorems.hex_8b.hex_e6.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_shoulderedWallRefinedEventCompiler_four
import Theorems.hex_4f.hex_a1.Thm_ContinuousRectangleTilings_LiteralCohortTags_refinedNativeExterior_eq_compilerExterior
import Theorems.hex_37.hex_0b.Thm_ContinuousRectangleTilings_FiniteRegionTiling_fillAroundStoredArrayRooms
import Theorems.hex_2b.hex_b1.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveGuardedProjectedEventExterior_with_stationaryAtlas_three
import Theorems.hex_7d.hex_cd.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_primitiveExportAtWindow_four_allWidths

/-!
# A finite protected network of rooms and straight links

The disjoint primitive boxes have a literal inner network and a
protective shell. Matching profiles provide the face contacts, and
a finite connected room graph assembles those contacts globally.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators



namespace ProtectedNetworkLayout

variable {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g)































theorem shellPiece_subset_outer (hg : 0 < g) (p : V ⊕ E) :
    L.shellPiece p ⊆ (L.outerBox p).finsetCells :=
  (L.piece_partition hg p).2 ▸ Finset.subset_union_left































































section Finite

variable [Fintype V] [Fintype E]









theorem outerShell_eq_biUnion : L.outerShell = Finset.univ.biUnion L.shellPiece :=
  biUnion_univ_sigma _



/-- All local exclusions glue exactly. In particular the shell is the
literal finite exterior of the inner network within this arena. -/
theorem partition (hg : 0 < g) :
    Disjoint L.outerShell L.innerNetwork ∧ L.outerShell ∪ L.innerNetwork = L.arena := by
  rw [L.outerShell_eq_biUnion]
  constructor
  · apply Finset.disjoint_left.mpr
    intro u ha hb
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hb
    by_cases he : a = b
    · subst b
      exact Finset.disjoint_left.mp (L.piece_partition hg a).1 ha hb
    · exact Finset.disjoint_left.mp (L.outer_disjoint he)
        (L.shellPiece_subset_outer hg a ha) (L.innerPiece_subset_outer hg b hb)
  · ext u
    simp only [arena, innerNetwork, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · exact ⟨a, L.shellPiece_subset_outer hg a ha⟩
      · exact ⟨a, L.innerPiece_subset_outer hg a ha⟩
    · rintro ⟨a, ha⟩
      rw [← (L.piece_partition hg a).2, Finset.mem_union] at ha
      exact ha.imp (fun h => ⟨a, h⟩) (fun h => ⟨a, h⟩)







end Finite



end ProtectedNetworkLayout



end ContinuousRectangleTilings

end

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





end ContinuousRectangleTilings.ProjectedArray

end

/-! Physical input events, actual output arrays, and the literal converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray



namespace PhysicalCohortArrayPattern

variable {P : Finset (Box 4)} {M : ℕ+} {i : Fin 4}
  {input : Finset (Site 3)} {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}



theorem region_subset_room (A : PhysicalCohortArrayPattern P M i input O scale gap front bound) :
    A.region ⊆ O.finsetCells := by
  intro u hu
  obtain ⟨j, _, hJ⟩ := Finset.mem_biUnion.mp hu
  have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
  apply (O.mem_finsetCells_iff u).mpr
  intro t
  have h := ((arrayFootprint i (A.array j) scale).mem_finsetCells_iff u).mp hJ t
  have h' := A.clearance j t
  omega





end PhysicalCohortArrayPattern







end ContinuousRectangleTilings.ProjectedArray

end

/-! Protected literal ports above a prescribed transverse width. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings







theorem TwoAxisCondition.exists_primitiveExportAtWindow_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (B : HalfOpenLatticeBox 3) (normal : Fin 3) (movie : Fin 4)
      (start : ℤ) (height : ℕ) (gap : Fin 3 → ℤ),
      B.lower normal ≤ B.upper normal → ((M : ℕ) : ℤ) ∣ B.upper normal - B.lower normal →
      2 * C + (M : ℕ) ≤ height →
      (∀ j ≠ normal, (C : ℤ) ≤ gap j ∧ ((M : ℕ) : ℤ) ∣ gap j ∧
        gap j + 2 * (C : ℤ) + ((M : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
      ∃ Q : HalfOpenLatticeBox 4,
        let support := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        Q.lower support = B.lower normal ∧ Q.upper support = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ normal, Q.lower (movie.succAbove j) - B.lower j = gap j) ∧
        (∀ j ≠ support, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by
  obtain ⟨cutoff, hCutoff, emit⟩ := hP.exists_primitiveExportAtWindow_four_allWidths M hM
  exact ⟨max cutoff floor, hCutoff.trans_le (le_max_left _ _), le_max_right _ _, emit _ (le_max_left _ _)⟩

theorem TwoAxisCondition.exists_primitiveExport_insideChosenWindow_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (B W : HalfOpenLatticeBox 3) (normal : Fin 3) (movie : Fin 4)
      (start : ℤ) (height : ℕ),
      B.lower normal < B.upper normal → (M : ℤ) ∣ B.upper normal - B.lower normal →
      2 * C + (M : ℕ) ≤ height →
      W.lower normal = B.lower normal → W.upper normal = B.upper normal →
      (∀ j ≠ normal,
        (C : ℤ) ≤ W.lower j - B.lower j ∧ (M : ℤ) ∣ W.lower j - B.lower j ∧
        W.lower j - B.lower j + 2 * (C : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j ∧
        (C : ℤ) + (M : ℤ) ≤ W.upper j - W.lower j) →
      ∃ Q : HalfOpenLatticeBox 4,
        let axis := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        (projectedLatticeBox Q movie).IsNestedIn W ∧
        Q.lower axis = B.lower normal ∧ Q.upper axis = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ axis, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by
  obtain ⟨C, hC, hFloor, build⟩ := hP.exists_primitiveExportAtWindow_four_withFloor M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro B W normal movie start height hN hPeriod hHeight hLo hHi hW
  obtain ⟨Q, hQlo, hQhi, hTop, hOffset, hSize, hSub, hTile, hCharge⟩ :=
    build B normal movie start height (fun j => W.lower j - B.lower j) hN.le hPeriod hHeight
      (fun j hj => ⟨(hW j hj).1, (hW j hj).2.1, (hW j hj).2.2.1⟩)
  refine ⟨Q, ?_, hQlo, hQhi, hTop, hSize, hSub, hTile, hCharge⟩
  intro j
  change W.lower j ≤ Q.lower (movie.succAbove j) ∧
    Q.lower (movie.succAbove j) ≤ Q.upper (movie.succAbove j) ∧ Q.upper (movie.succAbove j) ≤ W.upper j
  by_cases h : j = normal
  · subst j
    rw [hQlo, hQhi, hLo, hHi]
    exact ⟨le_rfl, hN.le, le_rfl⟩
  · have hj : movie.succAbove j ≠ movie.succAbove normal := fun he => h (Fin.succAbove_right_injective he)
    obtain ⟨hS₁, hS₂⟩ := hSize (movie.succAbove j) hj
    have hw := (hW j h).2.2.2
    have he := hOffset j h
    have hc : (0 : ℤ) ≤ C := Int.natCast_nonneg _
    exact ⟨by omega, by omega, by omega⟩



end ContinuousRectangleTilings

end

/-! Trimming any collection of starting G inputs keeps the actual cohort charge. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators
open ProjectedArray



theorem finiteRegionCharge_eq_of_ideal_le {d : ℕ} {P Q : Finset (Box d)}
    (hPQ : rectangleChargeIdeal P ≤ rectangleChargeIdeal Q)
    {U V : Finset (Site d)} (hUV : finiteRegionCharge P U = finiteRegionCharge P V) :
    finiteRegionCharge Q U = finiteRegionCharge Q V := by
  have read (S : Finset (Site d)) :
      Ideal.Quotient.factor hPQ (finiteRegionCharge P S) = finiteRegionCharge Q S := by
    simp only [finiteRegionCharge, map_sum, Ideal.Quotient.factor_mk]
  rw [← read U, ← read V, hUV]



/-- The projected original charge is preserved by the same exact cut
refinement, through the quotient map from the auxiliary period bars. -/
theorem StartingColumnCollar.family_trimmed_projectedCharge_eq {κ : Type*}
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ+)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset κ) (U V : κ → Finset (Site 3))
    (hU : (I : Set κ).PairwiseDisjoint U) (hV : (I : Set κ).PairwiseDisjoint V)
    (hRead : ∀ t ∈ I, U t = V t ∨ ∃ C : StartingColumnCollar,
      U t = C.original.gTerminal ∧ V t = C.remainingG ∧
      (∀ k, (M : ℕ) ∣ C.collarWidth k) ∧
      C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1 ∧
      C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    finiteRegionCharge Q (I.biUnion V) = finiteRegionCharge Q (I.biUnion U) :=
  finiteRegionCharge_eq_of_ideal_le (periodChargeIdeal_le_three hQ M hM)
    (family_trimmed_periodCharge_eq M I U V hU hV hRead)

end ContinuousRectangleTilings

end

/-! Exact projected charge of the literal event exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags

/-- Every actual disjoint periodic piece of a cohort lower core has
zero charge in the original projected palette. -/
theorem CohortCoreCover.projected_charge_zero {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    {M width : ℕ} (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    {U : Finset (Site 3)} (C : CohortCoreCover M width U) : finiteRegionCharge Q U = 0 := by
  rw [← C.cover]
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion (fun _ _ _ _ h => C.disjoint h)]
  apply Finset.sum_eq_zero
  intro t _
  obtain ⟨free, hSide⟩ := C.periodic t
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ free := by
    by_cases h : free = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, Ne.symm h⟩
  exact hQ.latticeBoxCharge_zero_of_one_multiple_side_three M hM (C.box t)
    (fun j => sub_nonneg.mp ((Int.natCast_nonneg width).trans (C.fat t j))) j (hSide j hj)



end ContinuousRectangleTilings

end

/-! Choose the actual arrays in the assigned room and retain them across the literal starting trim. -/
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 16500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

/-- A positive-length physical hole cannot both start and end at
one cut. Its actual carrier key appears at most once in that cohort. -/
theorem group_slot_owner_injective {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (z : Cut S level len start top) :
    Function.Injective fun t : ↥(groups S level len start top z) => t.val.val.1 := by
  rintro ⟨⟨⟨p, b⟩, hp⟩, hz⟩ ⟨⟨⟨q, c⟩, hq⟩, hz'⟩ he
  change p = q at he
  subst q
  have hl := (mem_tags.mp hp).2.1
  change 0 < len p at hl
  have hL := (mem_groups S level len start top).mp hz
  have hR := (mem_groups S level len start top).mp hz'
  cases b <;> cases c <;> simp only [height, Bool.false_eq_true, if_true, if_false] at hL hR
  · rfl
  · omega
  · omega
  · rfl

theorem group_slot_raw_trimmed_pairwise {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (z : Cut S level len start top) (F carrier : ι → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (hF : ∀ p ∈ S, F p ⊆ carrier p) (hApart : (S : Set ι).PairwiseDisjoint carrier)
    (hRead : ∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val)
    (hY : ∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1)
    (hZ : ∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) :
    let group := groups S level len start top z
    let raw := slotRawInput S level len start top F carrier
    let trimmed := slotTrimmedInput S level len start top F carrier C
    (group : Set _).PairwiseDisjoint raw ∧ (group : Set _).PairwiseDisjoint trimmed := by
  classical
  intro group raw trimmed
  have hRaw (t : Slot S level len start top) : raw t ⊆ carrier t.val.1 := by
    unfold raw slotRawInput
    split
    · exact hF _ (mem_tags.mp t.property).1
    · exact Finset.sdiff_subset
  have hTrim (t : Slot S level len start top) : trimmed t ⊆ raw t := by
    by_cases hh : t ∈ startingCollarSlots S level len start top
    · let i : ↥(startingCollarSlots S level len start top) := ⟨t, hh⟩
      change (if _h : t ∈ startingCollarSlots S level len start top then (C ⟨t, _h⟩).remainingG else raw t) ⊆ raw t
      rw [dif_pos hh]
      change (C i).remainingG ⊆ slotRawInput S level len start top F carrier i.val
      rw [← hRead i, ← (C i).directInput_union_remainingG (hY i) (hZ i)]
      exact Finset.subset_union_right
    · simp [trimmed, slotTrimmedInput, raw, hh]
  have hr : (group : Set _).PairwiseDisjoint raw := by
    intro t ht u hu hne
    apply (hApart (mem_tags.mp t.property).1 (mem_tags.mp u.property).1 ?_).mono (hRaw t) (hRaw u)
    intro he
    exact hne (congrArg Subtype.val (group_slot_owner_injective S level len start top z
      (show (⟨t, ht⟩ : ↥group).val.val.1 = (⟨u, hu⟩ : ↥group).val.val.1 from he)))
  exact ⟨hr, fun _ ht _ hu hne => (hr ht hu hne).mono (hTrim _) (hTrim _)⟩



end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Read back the complete core union of the physical two-sided event. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}







/-- The same paths grouped by the literal physical owner cover their
entire support. This is the form used by the projected omission ledger. -/
theorem actualOwnerNativePath_cover [DecidableEq ι]
    (path : Slot S level len start top → Finset (Site 3)) :
    S.biUnion (fun p => (Finset.univ.filter fun t : Slot S level len start top => port S level len start top t = p).biUnion path)
      = Finset.univ.biUnion path := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩
  · intro hx
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨port S level len start top t, (mem_tags.mp t.property).1, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ht⟩

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Zero charge of the refined projected exterior from the literal final slice. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- The complete direct starting collar has zero charge in the actual
projected palette, by its period-bar cover and the quotient map. -/
theorem StartingColumnCollar.directBase_projectedCharge_zero
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ+)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (C : StartingColumnCollar) (hCollar : ∀ k, (M : ℕ) ∣ C.collarWidth k) :
    finiteRegionCharge Q C.directBase = 0 := by
  have hFace (k : Fin 2) (j : Fin 3) : (C.face k).lower j ≤ (C.face k).upper j := by
    apply sub_nonneg.mp
    fin_cases k <;> fin_cases j <;>
      simp [StartingColumnCollar.face, openCornerRect_width, Nat.cast_add] <;> positivity
  obtain ⟨_, hCorner, _⟩ := C.positivePiece_widths 0
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
  have hz : finiteRegionCharge (periodPalette M) C.directBase =
      finiteRegionCharge (periodPalette M) ∅ := by
    rw [(FiniteRegionTiling.empty (periodPalette M)).charge_eq_zero]
    exact C.collar_charge_zero M hCollar hFace (fun j => sub_nonneg.mp (hCorner j))
  exact (finiteRegionCharge_eq_of_ideal_le (periodChargeIdeal_le_three hQ M hM) hz).trans
    (FiniteRegionTiling.empty Q).charge_eq_zero

namespace LiteralCohortTags

/-- Consecutive physical slice balance gives the raw cut charges.
Trimming protected starting collars leaves those charges unchanged.
The literal final slice then gives zero charge after deleting every
ordinary and direct arena, even when no stationary tiling was used. -/
theorem refinedCompilerExterior_charge_zero_of_finalSlice
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ+)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (F carrier : ι → Finset (Site 3)) (available : Finset (Site 3)) (width : ℕ)
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (core : Cut S level len start top → Finset (Site 3))
    (cover : ∀ z, CohortCoreCover M width (core z))
    (hFinal : finiteRegionCharge Q available = 0)
    (hRaw : ∀ z, finiteRegionCharge Q (cohortPrefixBase S level len start top F carrier z) = 0)
    (hRead : ∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val)
    (hPeriod : ∀ t k, (M : ℕ) ∣ (C t).collarWidth k)
    (hY : ∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1)
    (hZ : ∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) :
    let T := Cut S level len start top
    let D := ↥(startingCollarSlots S level len start top)
    let U := slotRawInput S level len start top F carrier
    let V := slotTrimmedInput S level len start top F carrier C
    let input (z : T) := (groups S level len start top z).biUnion V
    let arena (z : T) := input z ∪ core z
    let direct (t : D) := (C t).directBase
    let pieces : T ⊕ D → Finset (Site 3) := Sum.elim arena direct
    (∀ z : T, ((groups S level len start top z : Finset _) : Set _).PairwiseDisjoint U) →
    (∀ z : T, ((groups S level len start top z : Finset _) : Set _).PairwiseDisjoint V) →
    (∀ z, Disjoint (input z) (core z)) →
    (∀ x, pieces x ⊆ available) → Pairwise (fun x y => Disjoint (pieces x) (pieces y)) →
    finiteRegionCharge Q (available \ Finset.univ.biUnion pieces) = 0 := by
  classical
  intro T D U V input arena direct pieces hU hV hCore hInside hPair
  have hInput (z : T) : finiteRegionCharge Q (input z) = 0 := by
    rw [StartingColumnCollar.family_trimmed_projectedCharge_eq hQ M hM
      (groups S level len start top z) U V (hU z) (hV z) ?_]
    · exact hRaw z
    · intro t _
      by_cases ht : t ∈ startingCollarSlots S level len start top
      · let i : D := ⟨t, ht⟩
        exact Or.inr ⟨C i, (hRead i).symm, by simp [V, slotTrimmedInput, ht, i],
          hPeriod i, hY i, hZ i⟩
      · exact Or.inl (by simp [V, U, slotTrimmedInput, ht])
  have hz (p : T ⊕ D) : finiteRegionCharge Q (pieces p) = 0 := by
    cases p with
    | inl z =>
      change finiteRegionCharge Q (input z ∪ core z) = 0
      rw [finiteRegionCharge_union _ _ _ (hCore z), hInput z, (cover z).projected_charge_zero hQ hM, add_zero]
    | inr t =>
      exact (C t).directBase_projectedCharge_zero hQ M hM (hPeriod t)
  have hSub : Finset.univ.biUnion pieces ⊆ available :=
    Finset.biUnion_subset.mpr fun p _ => hInside p
  have hZero : finiteRegionCharge Q (Finset.univ.biUnion pieces) = 0 := by
    rw [finiteRegionCharge_biUnion_disjoint _ _ _ (fun _ ha _ hb hn => hPair hn)]
    exact Finset.sum_eq_zero (fun p _ => hz p)
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, hFinal, hZero, sub_zero]

end LiteralCohortTags
end ContinuousRectangleTilings

end

/-! The positive projected solution applies to the exact original event residual. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

theorem actualEventResidual_eq_compilerResidual {ι : Type}
    (S : Finset ι) (start : ℤ) (H : ℕ) (level : ι → ℤ) (len : ι → ℕ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (base stationary late : Finset (Site 3))
    (hMeet : ∀ p ∈ S, 0 < len p ∧ level p < start + (H : ℤ) ∧ start < level p + (len p : ℤ))
    (hSize : ∀ p ∈ S, ∀ j, f p j ≤ L p j) :
    let top := start + (H : ℤ)
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let terminal (p : ι) := (eventMode S level len start top p).nativeTerminals (anchor p) (side p) (f p) (L p)
    let T := Cut S level len start top
    let D := ↥(startingCollarSlots S level len start top)
    let parked := (parkedBandPorts S start H level len).biUnion F ∪ stationary
    ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3))
      (path : Slot S level len start top → Finset (Site 3)) (omitted : ↥S → Finset (Site 3)),
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      let directCore := Finset.univ.biUnion fun t => (C t).directCore
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
      (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
      Finset.univ.biUnion core = (Finset.univ.biUnion path) ∪ late →
      Finset.univ.biUnion omitted = ((S.biUnion terminal) ∪ Finset.univ.biUnion path) ∪ directCore →
      base \ ((stationary ∪ late) ∪ Finset.univ.biUnion omitted) =
        (base \ parked) \ Finset.univ.biUnion (Sum.elim arena direct) := by
  classical
  intro top A F carrier terminal T D parked C core path omitted input arena direct directCore hC hY hZ hCore hOmit
  let pathAt (p : ι) := (Finset.univ.filter fun t : Slot S level len start top => port S level len start top t = p).biUnion path
  have hByOwner : S.biUnion pathAt = Finset.univ.biUnion path := actualOwnerNativePath_cover path
  have hCore' : Finset.univ.biUnion core = (S.biUnion pathAt) ∪ late := hCore.trans (congrArg (· ∪ late) hByOwner.symm)
  have h := refinedNativeExterior_eq_compilerExterior S start H level len anchor side f L base stationary late
    pathAt hMeet hSize C core hC hY hZ hCore'
  have hReassociate :
      (S.biUnion fun p => terminal p ∪ pathAt p) = (S.biUnion terminal) ∪ S.biUnion pathAt := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p, hp, ht | ht⟩
      · exact Or.inl ⟨p, hp, ht⟩
      · exact Or.inr ⟨p, hp, ht⟩
    · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
      · exact ⟨p, hp, Or.inl hx⟩
      · exact ⟨p, hp, Or.inr hx⟩
  change base \ (((stationary ∪ late) ∪ (S.biUnion fun p => terminal p ∪ pathAt p)) ∪ directCore) =
    (base \ parked) \ Finset.univ.biUnion (Sum.elim arena direct) at h
  rw [hReassociate, hByOwner] at h
  rw [hOmit]
  simpa only [Finset.union_assoc] using h

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Choose one narrow primitive retiler before imposing any spatial guard. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings



theorem TwoAxisCondition.exists_primitiveWindowRetiler_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C, 0 < C ∧ floor ≤ C ∧ PrimitiveWindowRetiler P M C :=
  hP.exists_primitiveExport_insideChosenWindow_four_withFloor M hM floor







end ContinuousRectangleTilings

end

/-! Compile one positive literal periodic event from the exact guarded projected solver and per-cut payloads. -/
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

/-- The projected solver receives the charge of its exact guarded
complement, derived here from the original final slice and cut charges.
All upper arrays are the chosen physical arrays in their literal rooms. -/
theorem exists_shoulderedCompileWallActualEventPayload_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (width : ℕ) (hWidth : 0 < width)
    (retile : PrimitiveWindowRetiler P M width) (guard : ℤ) (hg : 0 ≤ guard) :
    ∃ minimum lower upper ordinaryTime ordinaryTransverse aperture : ℕ, ∃ (radius : ℤ) (need : ℕ → Fin 3 → ℕ),
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryTime ∧ 0 < ordinaryTransverse ∧ 0 < aperture ∧
      0 < radius ∧ 2 * radius + (M : ℤ) + 1 ≤ (ordinaryTransverse : ℤ) ∧
      (∀ clear j, aperture ≤ need clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → need clear j = aperture) ∧
      ∀ {ι : Type} (S : Finset ι) (B : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
        (level : ι → ℤ) (len : ι → ℕ) (anchor : ι → Site 3) (side : ι → Fin 3 → Bool)
        (f L : ι → Fin 3 → ℕ) (stationary late : Finset (Site 3))
        (scale bound clear collarMargin buffer arrayBound arrayGap arraySpace : ℕ),
      let top := start + (height : ℤ)
      let T := Cut S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let physical := physicalBandPunctures S movie start height level len F ∪
        extrudedRegion movie start height stationary
      (∀ p ∈ S, 0 < len p ∧ level p < top ∧ start < level p + (len p : ℤ)) →
      (∀ p ∈ S, (A p).Partitions) →
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ B.finsetCells) → stationary ⊆ B.finsetCells →
      (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top →
        minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      0 < scale → (M : ℕ) ∣ height → (guard : ℤ) ≤ clear →
      ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3))
        (path : Slot S level len start top → Finset (Site 3)) (omitted : ↥S → Finset (Site 3))
        (room : T → HalfOpenLatticeBox 3),
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      ∀ (X : ∀ z : T, PhysicalCohortArrayPattern P M movie (input z) (room z) scale arrayGap
        (z.val - start).toNat arrayBound),
      let arrays (z : T) := (X z).region
      let Q := deleteAxisPalette P movie
      let rawResidual := B.finsetCells \ ((stationary ∪ late) ∪ Finset.univ.biUnion omitted)
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).original.carrier.IsNestedIn B ∧ (C t).extensionWidth 0 = (C t).extensionWidth 1) →
      (∀ t j, max aperture collarMargin ≤ (C t).footprintWidth j) →
      (∀ t j, let w := (![ (C t).extensionWidth 0, (C t).collarWidth 0, (C t).collarWidth 1] : Fin 3 → ℕ) j
        need clear j ≤ w ∧ (M : ℕ) ∣ w ∧ (C t).footprintWidth j + w + collarMargin ≤ (C t).carrierWidth j) →
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      (∀ z : T, Disjoint (input z) (core z)) →
      (∀ z : T, (room z).finsetCells ⊆ core z) →
      (∀ z, CohortCoreCover M minimum (core z)) →
      ∀ (H : ∀ z, ShoulderedUpperPrimitives P M movie B z.val (top - z.val).toNat buffer
        (2 * bound) radius arraySpace (arena z) (fun p => arrayFootprint movie ((X z).array p) scale)),
      (∀ z p, let j := (H z).normal p
        ((max buffer arraySpace : ℕ) : ℤ) ≤ ((H z).box p).lower j - B.lower j ∨
        ((max buffer arraySpace : ℕ) : ℤ) ≤ B.upper j - ((H z).box p).upper j) →
      (∀ d k, ((C d).collarWidth k : ℤ) + 2 * ((max buffer arraySpace : ℕ) : ℤ) ≤
        B.upper (StartingColumnCollar.normal k) - B.lower (StartingColumnCollar.normal k)) →
      buffer ≤ collarMargin →
      (∀ x : T ⊕ D, (Sum.elim arena direct x) ⊆ B.finsetCells \ parked) →
      Pairwise (fun x y : T ⊕ D => Disjoint (Sum.elim arena direct x) (Sum.elim arena direct y)) →
      Finset.univ.biUnion core = (Finset.univ.biUnion path) ∪ late →
      Finset.univ.biUnion omitted =
        ((S.biUnion fun p => (eventMode S level len start top p).nativeTerminals (anchor p) (side p) (f p) (L p)) ∪
          Finset.univ.biUnion path) ∪ Finset.univ.biUnion (fun t => (C t).directCore) →
      finiteRegionCharge Q (B.finsetCells \ parked) = 0 →
      (∀ z, finiteRegionCharge Q (cohortPrefixBase S level len start top F carrier z) = 0) →
      (finiteRegionCharge Q rawResidual = 0 → FiniteRegionTiling Q rawResidual) →
      (∀ t (Q : HalfOpenLatticeBox 3), Q.finsetCells ⊆ direct t →
        (∀ j, Q.lower j < Q.upper j) →
        (if (C t).reflected 0 then Q.upper 0 + (clear : ℤ) ≤ (C t).original.footprint.lower 0
         else (C t).original.footprint.upper 0 + (clear : ℤ) ≤ Q.lower 0) →
        (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ d ≠ t, Disjoint (direct d) (Q.guardNeighborhood guard).finsetCells)) →
      ∃ ports : Finset (Site 4), ∃ inventory : ArrayBoundary P movie scale,
        ∃ streams : LiteralMoviePorts M movie top (width + M) (Fintype.card (T ⊕ D) * max (2 * bound) 2) true ports,
        (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ z j, (((X z).array j).tile, ((X z).array j).anchor) ∈ inventory.carriers ∧
          inventory.atom (((X z).array j).tile, ((X z).array j).anchor) = (X z).array j) ∧
        (∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = (X z).array j) ∧
        (∀ t, ∃! c : T ⊕ D,
          (Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) c) ≤ (streams.box t).lower movie ∧
          (streams.footprint t).finsetCells ⊆ Sum.elim (fun z => arena z \ arrays z) direct c) ∧
        (∀ t, EventStreamProtectionWithFar B movie (streams.box t) (streams.normal t) buffer arraySpace guard) ∧
        (∀ t,
          (∃ z p, let j := (H z).normal p
            streams.normal t = movie.succAbove j ∧
            ((H z).box p).lower j ≤ (streams.box t).lower (movie.succAbove j) ∧
            (streams.box t).upper (movie.succAbove j) ≤ ((H z).box p).upper j ∧
            (streams.box t).lower (movie.succAbove j) ≡ ((H z).box p).lower j [ZMOD (M : ℤ)] ∧
            (streams.footprint t).finsetCells ⊆ arena z \ arrays z ∧
            (∀ q, (streams.footprint t).SeparatedBy (arrayFootprint movie ((X z).array q) scale) (arraySpace : ℤ))) ∨
          (∃ (d : D) (k : Fin 2), let j := StartingColumnCollar.normal k
            streams.normal t = movie.succAbove j ∧
            (streams.box t).lower (movie.succAbove j) = ((C d).face k).lower j ∧
            (streams.box t).upper (movie.succAbove j) = ((C d).face k).upper j ∧
            (streams.footprint t).finsetCells ⊆ (C d).directBase ∧
            (streams.footprint t).SeparatedBy (C d).original.footprint (clear : ℤ))) ∧
        Disjoint ports physical ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  classical
  obtain ⟨minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, need, hMin, hLo, hUp, hOrd, hTransverse,
    hAper, hRadius, hTransWidth, hNeed, hNeedEq, build⟩ := exists_shoulderedWallRefinedEventCompiler_four hP M movie hM width hWidth retile guard hg
  refine ⟨minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, need, hMin, hLo, hUp, hOrd, hTransverse,
    hAper, hRadius, hTransWidth, hNeed, hNeedEq, ?_⟩
  intro ι S B start height level len anchor side f L stationary late scale bound clear collarMargin buffer arrayBound arrayGap arraySpace
    top T D A F carrier parked physical hMeet hParts hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClear
    C core path omitted room input arena direct X arrays Q rawResidual hRead hDirectFit hFoot hSizes hCut hApart
    hRoom hCore H hPrimFar hDirectFar hBuM hInside hPair hCoreUnion hOmit hFinal hRaw hProjected hGuardGeom
  have hQ : ContinuousRectangleTilings.TwoAxisCondition Q := hP.deleteAxisPalette movie
  have hQM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ) := by
    intro R hR j
    obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp hR
    exact hM U hu (movie.succAbove j)
  have hCY (t : D) : (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1 :=
    ((hSizes t 1).2.2).trans' (Nat.le_add_right _ _)
  have hCZ (t : D) : (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2 :=
    ((hSizes t 2).2.2).trans' (Nat.le_add_right _ _)
  have hPeriods (t : D) (k : Fin 2) : (M : ℕ) ∣ (C t).collarWidth k := by
    fin_cases k
    · exact (hSizes t 1).2.1
    · exact (hSizes t 2).2.1
  have hF (p : ι) (hp : p ∈ S) : F p ⊆ carrier p := (hParts p hp).footprint_inCarrier
  have hSlots (z : T) := group_slot_raw_trimmed_pairwise S level len start top z F carrier C hF hCarrier hRead hCY hCZ
  have hCompiledZero : finiteRegionCharge Q ((B.finsetCells \ parked) \ Finset.univ.biUnion (Sum.elim arena direct)) = 0 :=
    refinedCompilerExterior_charge_zero_of_finalSlice hQ M hQM S level len start top F carrier
      (B.finsetCells \ parked) minimum C core hCore hFinal hRaw hRead hPeriods hCY hCZ
      (fun z => (hSlots z).1) (fun z => (hSlots z).2) hApart hInside hPair
  have hExteriorEq : rawResidual = (B.finsetCells \ parked) \ Finset.univ.biUnion (Sum.elim arena direct) :=
    actualEventResidual_eq_compilerResidual S start height level len anchor side f L B.finsetCells stationary late
      hMeet (fun p hp j => (hPer p hp j).1) C core path omitted hRead hCY hCZ hCoreUnion hOmit
  have hQTile := hProjected (hExteriorEq.symm ▸ hCompiledZero)
  have hTile : FiniteRegionTiling Q ((B.finsetCells \ parked) \ Finset.univ.biUnion (Sum.elim arena direct)) :=
    hExteriorEq ▸ hQTile
  exact build S B start height level len anchor side f L stationary scale bound clear collarMargin buffer arraySpace
    hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClear C core (fun z => (X z).count)
    (fun z => (X z).array) hRead hDirectFit hFoot hSizes hCut hApart
    (fun z => (X z).region_subset_room.trans ((hRoom z).trans Finset.subset_union_right))
    (fun z => (X z).height)
    (fun z _ _ h => ((X z).separated _ _ h).disjoint_finsetCells (Int.natCast_nonneg arrayGap))
    hCore H hPrimFar hDirectFar hBuM hInside hPair hTile hGuardGeom

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Compile the positive event while preserving the literal old atoms of whole protected rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton

/-- Compile the actual four-dimensional positive event. The projected
tiling is constructed from the shared coarse atlas and local positive
native receiver sites, after deriving its exact physical slice charge. -/
theorem exists_shoulderedCompileWallGuardedActualEvent_withHeldRooms_four_p2mProof_4d8f4d6c0f58 {P : Finset (Box 4)} (hP : ContinuousRectangleTilings.TwoAxisCondition P)
    (movie : Fin 4) :
    ∃ Dq : ℕ, 0 < Dq ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    Dq ≤ (M : ℕ) → ∀ floor : ℕ, ∃ width : ℕ, 0 < width ∧ floor ≤ width ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ qMinimum : ℕ, 0 < qMinimum ∧
    ∃ minimum lower upper ordinaryTime ordinaryTransverse aperture : ℕ, ∃ (radius : ℤ) (need : ℕ → Fin 3 → ℕ),
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryTime ∧ 0 < ordinaryTransverse ∧ 0 < aperture ∧
      0 < radius ∧ 2 * radius + (M : ℤ) + 1 ≤ (ordinaryTransverse : ℤ) ∧
      (∀ clear j, aperture ≤ need clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → need clear j = aperture) ∧
      ∀ (scale K N nativeBound : ℕ), qMinimum ≤ scale →
      ∃ qFat qClear : ℕ, 0 < qFat ∧ 0 < qClear ∧
      ∀ packetGap receiverDepth chartFat : ℕ, qClear ≤ packetGap → qFat ≤ chartFat →
      ∀ {ι σ V E : Type} [Fintype σ] [Fintype V] [Fintype E] (S : Finset ι) (B : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
        (level : ι → ℤ) (len : ι → ℕ) (anchor : ι → Site 3) (side : ι → Fin 3 → Bool)
        (f L : ι → Fin 3 → ℕ) (stationaryBoxes : σ → HalfOpenLatticeBox 3)
        (stationaryActual : σ → Finset (Site 3))
        (bound clear collarMargin buffer arrayBound arrayGap arraySpace : ℕ),
      let top := start + (height : ℤ)
      let stationary := Finset.univ.biUnion stationaryActual
      let T := Cut S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let physical := physicalBandPunctures S movie start height level len F ∪
        extrudedRegion movie start height stationary
      (∀ p ∈ S, 0 < len p ∧ level p < top ∧ start < level p + (len p : ℤ)) →
      (∀ p ∈ S, (A p).Partitions) →
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ B.finsetCells) → stationary ⊆ B.finsetCells →
      (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top →
        minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      0 < scale → (M : ℕ) ∣ height → (guard : ℤ) ≤ clear →
      ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3))
        (path : Slot S level len start top → Finset (Site 3)) (omitted : ↥S → Finset (Site 3))
        (room : T → HalfOpenLatticeBox 3)
        (R guardBoxes : ↥S → HalfOpenLatticeBox 3)
        (mesh : ℕ) (_hMesh : 0 < mesh) (layout : ProtectedNetworkLayout V E (mesh : ℤ))
        (q : Slot S level len start top → Site 3) (arrivalSide : Slot S level len start top → Bool)
        (remote : Slot S level len start top → V)
        (receive : ∀ p, ProjectedReceiverSite (deleteAxisPalette P movie) M scale K packetGap receiverDepth
          (R p) (omitted p)),
      let own := eventOwner S level len start top
      let tube (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (arrivalSide t) false
      let lead (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (arrivalSide t) true
      let late := layout.innerNetwork ∪ Finset.univ.biUnion (fun t => (lead t).finsetCells)
      let n := 2 * (Fintype.card ↥S + Fintype.card σ + Fintype.card V +
        (Fintype.card E + Fintype.card (Slot S level len start top)) + Fintype.card V) + 2
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      ∀ (X : ∀ z : T, PhysicalCohortArrayPattern P M movie (input z) (room z) scale arrayGap
        (z.val - start).toNat arrayBound),
      let arrays (z : T) := (X z).region
      let Q := deleteAxisPalette P movie
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).original.carrier.IsNestedIn B ∧ (C t).extensionWidth 0 = (C t).extensionWidth 1) →
      (∀ t j, max aperture collarMargin ≤ (C t).footprintWidth j) →
      (∀ t j, let w := (![ (C t).extensionWidth 0, (C t).collarWidth 0, (C t).collarWidth 1] : Fin 3 → ℕ) j
        need clear j ≤ w ∧ (M : ℕ) ∣ w ∧ (C t).footprintWidth j + w + collarMargin ≤ (C t).carrierWidth j) →
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      (∀ z : T, Disjoint (input z) (core z)) →
      (∀ z : T, (room z).finsetCells ⊆ core z) →
      (∀ z, CohortCoreCover M minimum (core z)) →
      ∀ (H : ∀ z, ShoulderedUpperPrimitives P M movie B z.val (top - z.val).toNat buffer
        (2 * bound) radius arraySpace (arena z) (fun p => arrayFootprint movie ((X z).array p) scale)),
      (∀ z p, let j := (H z).normal p
        ((max buffer arraySpace : ℕ) : ℤ) ≤ ((H z).box p).lower j - B.lower j ∨
        ((max buffer arraySpace : ℕ) : ℤ) ≤ B.upper j - ((H z).box p).upper j) →
      (∀ d k, ((C d).collarWidth k : ℤ) + 2 * ((max buffer arraySpace : ℕ) : ℤ) ≤
        B.upper (StartingColumnCollar.normal k) - B.lower (StartingColumnCollar.normal k)) →
      buffer ≤ collarMargin →
      (∀ x : T ⊕ D, (Sum.elim arena direct x) ⊆ B.finsetCells \ parked) →
      Pairwise (fun x y : T ⊕ D => Disjoint (Sum.elim arena direct x) (Sum.elim arena direct y)) →
      Finset.univ.biUnion core = (Finset.univ.biUnion path) ∪ late →
      Finset.univ.biUnion omitted =
        ((S.biUnion fun p => (eventMode S level len start top p).nativeTerminals (anchor p) (side p) (f p) (L p)) ∪
          Finset.univ.biUnion path) ∪ Finset.univ.biUnion (fun t => (C t).directCore) →
      finiteRegionCharge Q (B.finsetCells \ parked) = 0 →
      (∀ z, finiteRegionCharge Q (cohortPrefixBase S level len start top F carrier z) = 0) →
      chartFat ≤ mesh → (∀ j, (chartFat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p j, IsCoarseAtlasCut B 0 mesh chartFat j ((R p).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((R p).upper j)) →
      StationaryAtlasCuts B 0 mesh chartFat stationaryBoxes →
      (∀ p, (R p).IsNestedIn (guardBoxes p)) → (∀ p, (guardBoxes p).IsNestedIn B) →
      (∀ p, (stationaryBoxes p).IsNestedIn B) →
      (∀ p j, (R p).lower j < (R p).upper j) →
      (∀ p j, (stationaryBoxes p).lower j < (stationaryBoxes p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (R p)) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationaryBoxes p)) →
      (Pairwise fun p r => (guardBoxes p).SeparatedBy (guardBoxes r) 1) →
      (Pairwise fun p r => (stationaryBoxes p).SeparatedBy (stationaryBoxes r) 1) →
      (∀ p r, (R p).SeparatedBy (stationaryBoxes r) 1) →
      (layout.arena ⊆ (⟨fun j => B.lower j + (chartFat : ℤ), fun j => B.upper j - (chartFat : ℤ)⟩ :
          HalfOpenLatticeBox 3).finsetCells) →
      (∀ v j, ((mesh : ℤ) ∣ (layout.room v).lower j) ∧ ((mesh : ℤ) ∣ (layout.room v).upper j) ∧
        ((mesh : ℤ) ∣ (layout.roomCore v).lower j) ∧ ((mesh : ℤ) ∣ (layout.roomCore v).upper j)) →
      (∀ e j, ((mesh : ℤ) ∣ (layout.corridorCore e).lower j) ∧ ((mesh : ℤ) ∣ (layout.corridorCore e).upper j)) →
      (∀ p, Disjoint layout.arena (paletteHalo (R p) 1).finsetCells) →
      (∀ p, Disjoint layout.arena (paletteHalo (stationaryBoxes p) 1).finsetCells) →
      (Pairwise fun v u => (layout.room v).SeparatedBy (layout.room u) (mesh : ℤ)) →
      (∀ t, (receive (own t)).axis = 2 ∧ (receive (own t)).side = arrivalSide t) →
      (∀ t, layout.room (remote t) = placedGridRoom mesh (q t) ∧ layout.roomCore (remote t) = placedGridCore mesh (q t)) →
      (∀ t j, j ≠ (2 : Fin 3) → (R (own t)).lower j ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j ≤ (R (own t)).upper j) →
      (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).2 -
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).1) →
      (∀ t, (tube t).IsNestedIn (guardBoxes (own t))) →
      (∀ t, Disjoint layout.arena (tube t).finsetCells) →
      (∀ t p, Disjoint (tube t).cells (stationaryBoxes p).cells) →
      (Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells) →
      (n * n) ^ 3 + 26 * Fintype.card V ≤ N → Fintype.card ↥S ≤ nativeBound →
      (∀ p, omitted p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((scale * M + packetGap : ℕ) : ℤ))) →
      (receiverDepth : ℤ) ≤ chartFat → (∀ p, (receive p).required < chartFat) →
      (∀ p, if (receive p).side then B.lower (receive p).axis < (R p).lower (receive p).axis
        else (R p).upper (receive p).axis < B.upper (receive p).axis) →
      (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
      (∀ p, FiniteRegionTiling Q ((stationaryBoxes p).finsetCells \ stationaryActual p)) →
      (∀ t (Q : HalfOpenLatticeBox 3), Q.finsetCells ⊆ direct t →
        (∀ j, Q.lower j < Q.upper j) →
        (if (C t).reflected 0 then Q.upper 0 + (clear : ℤ) ≤ (C t).original.footprint.lower 0
         else (C t).original.footprint.upper 0 + (clear : ℤ) ≤ Q.lower 0) →
        (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ d ≠ t, Disjoint (direct d) (Q.guardNeighborhood guard).finsetCells)) →
      ∃ ports : Finset (Site 4), ∃ inventory : ArrayBoundary P movie scale,
        ∃ streams : LiteralMoviePorts M movie top (width + M) (Fintype.card (T ⊕ D) * max (2 * bound) 2) true ports,
        (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ z j, (((X z).array j).tile, ((X z).array j).anchor) ∈ inventory.carriers ∧
          inventory.atom (((X z).array j).tile, ((X z).array j).anchor) = (X z).array j) ∧
        (∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = (X z).array j) ∧
        (∀ t, ∃! c : T ⊕ D,
          (Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) c) ≤ (streams.box t).lower movie ∧
          (streams.footprint t).finsetCells ⊆ Sum.elim (fun z => arena z \ arrays z) direct c) ∧
        (∀ t, EventStreamProtectionWithFar B movie (streams.box t) (streams.normal t) buffer arraySpace guard) ∧
        (∀ t,
          (∃ z p, let j := (H z).normal p
            streams.normal t = movie.succAbove j ∧
            ((H z).box p).lower j ≤ (streams.box t).lower (movie.succAbove j) ∧
            (streams.box t).upper (movie.succAbove j) ≤ ((H z).box p).upper j ∧
            (streams.box t).lower (movie.succAbove j) ≡ ((H z).box p).lower j [ZMOD (M : ℤ)] ∧
            (streams.footprint t).finsetCells ⊆ arena z \ arrays z ∧
            (∀ q, (streams.footprint t).SeparatedBy (arrayFootprint movie ((X z).array q) scale) (arraySpace : ℤ))) ∨
          (∃ (d : D) (k : Fin 2), let j := StartingColumnCollar.normal k
            streams.normal t = movie.succAbove j ∧
            (streams.box t).lower (movie.succAbove j) = ((C d).face k).lower j ∧
            (streams.box t).upper (movie.succAbove j) = ((C d).face k).upper j ∧
            (streams.footprint t).finsetCells ⊆ (C d).directBase ∧
            (streams.footprint t).SeparatedBy (C d).original.footprint (clear : ℤ))) ∧
        Disjoint ports physical ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  classical
  obtain ⟨Dq, hDq, exterior⟩ :=
    (hP.deleteAxisPalette movie).exists_positiveGuardedProjectedEventExterior_with_stationaryAtlas_three
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, retile⟩ := hP.exists_primitiveWindowRetiler_four M hM floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  have hQM : ∀ R ∈ deleteAxisPalette P movie, ∀ j, (R j : ℕ) ∣ (M : ℕ) := by
    intro R hR j
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hR
    exact hM A hA (movie.succAbove j)
  obtain ⟨qMinimum, hQMin, exterior⟩ := exterior M hQM hDM
  obtain ⟨minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, need, hMin, hLo, hUp, hOrd, hTransverse,
    hAper, hRadius, hTransWidth, hNeed, hNeedEq, compiler⟩ := exists_shoulderedCompileWallActualEventPayload_four hP M movie hM width hWide retile guard hg
  refine ⟨qMinimum, hQMin, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, need, hMin, hLo, hUp, hOrd, hTransverse,
    hAper, hRadius, hTransWidth, hNeed, hNeedEq, fun scale K N nativeBound ha => ?_⟩
  obtain ⟨qFat, qClear, hFat, hClear, exterior⟩ := exterior scale K N nativeBound ha
  refine ⟨qFat, qClear, hFat, hClear, ?_⟩
  intro packetGap receiverDepth chartFat hG hF ι σ V E _ _ _ S B start height level len anchor side f L stationaryBoxes stationaryActual
    bound clear collarMargin buffer arrayBound arrayGap arraySpace top stationary T D A F carrier parked physical
    hMeet hParts hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClr
    C core path omitted room R guardBoxes mesh hMesh layout q arrivalSide remote receive
    own tube lead late n input arena direct X arrays Q hRead hDirectFit hFoot hSizes hCut hApart hRoom hCore H hPrimFar hDirectFar hBuM hInside hPair
    hCoreUnion hOmit hFinal hRaw hMeshFat _hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan
    hGuard hSS hRS hArena hRoomDiv hLinkDiv hRHalo hSHalo hRooms hOwn hRemote hFit hLength hTubeIn hLeadApart
    hLeadStat hLeadPair hCount hNat hOmitFit hSep hDepth hRequired hFar hActual hInterior hGuardGeom
  have hStrictRoom (j : Fin 3) : B.lower j < B.upper j := by
    have h := (Int.ofNat_lt.mpr (hFat.trans_le hF)).trans_le (_hAmbient j)
    omega
  have hQ := exterior packetGap receiverDepth chartFat hG hF B R guardBoxes stationaryBoxes mesh hMesh layout
    own q arrivalSide remote omitted receive hMeshFat hRCut hSCut hRG hGB hStatIn hRP hSP
    hRNonspan hSNonspan hGuard hSS hRS hArena hRoomDiv hLinkDiv hRHalo hSHalo hRooms hOwn hRemote hFit
    hLength hTubeIn hLeadApart hLeadStat hLeadPair (Or.inr hStrictRoom) hCount hNat hOmitFit hSep hDepth hRequired hFar
  let Vroom (p : σ) := (stationaryBoxes p).finsetCells
  let excluded := late ∪ Finset.univ.biUnion omitted
  have hStatPair : ((Finset.univ : Finset σ) : Set σ).PairwiseDisjoint Vroom := by
    intro p _ r _ hn
    exact (hSS hn).disjoint_finsetCells (by norm_num)
  have hVroom (p : σ) : Vroom p ⊆ B.finsetCells \ excluded := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(hStatIn p).finsetCells_subset hx, ?_⟩
    intro hd
    rcases Finset.mem_union.mp hd with hL | hO
    · rcases Finset.mem_union.mp hL with hA | hLead
      · have hSub : layout.innerNetwork ⊆ layout.arena := by
          rw [← (layout.partition (Int.natCast_pos.mpr hMesh)).2]
          exact Finset.subset_union_right
        have hHalo : x ∈ (paletteHalo (stationaryBoxes p) 1).finsetCells := by
          have hp := ((stationaryBoxes p).mem_finsetCells_iff x).mp hx
          apply ((paletteHalo (stationaryBoxes p) 1).mem_finsetCells_iff x).mpr
          intro j
          have h := hp j
          change (stationaryBoxes p).lower j - 1 ≤ x j ∧ x j < (stationaryBoxes p).upper j + 1
          omega
        exact Finset.disjoint_left.mp (hSHalo p) (hSub hA) hHalo
      · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hLead
        have h := (nativeWideLead_shell (R (own t)) mesh (q t) (arrivalSide t) (hLength t)).nested
          (Int.natCast_nonneg mesh)
        exact Set.disjoint_left.mp (hLeadStat t p) (((tube t).mem_finsetCells_iff x).mp (h.finsetCells_subset ht))
          (((stationaryBoxes p).mem_finsetCells_iff x).mp hx)
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hO
      exact Finset.disjoint_left.mp ((hRS t p).disjoint_finsetCells (by norm_num)) (hOmitFit t ht) hx
  have hCoarse :
      finiteRegionCharge Q (B.finsetCells \ (excluded ∪ Finset.univ.biUnion Vroom)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (excluded ∪ Finset.univ.biUnion Vroom)) := by
    simpa only [excluded, Vroom, late, lead, Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hQ
  have hProjected :
      finiteRegionCharge Q (B.finsetCells \ ((stationary ∪ late) ∪ Finset.univ.biUnion omitted)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ ((stationary ∪ late) ∪ Finset.univ.biUnion omitted)) := by
    have h := FiniteRegionTiling.fillAroundStoredArrayRooms Finset.univ Vroom stationaryActual B.finsetCells excluded
      hStatPair (fun p _ => hVroom p) (fun p _ => hActual p) (fun p _ => hInterior p) hCoarse
    simpa only [stationary, excluded, Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using h
  exact compiler S B start height level len anchor side f L stationary late scale bound clear collarMargin buffer arrayBound arrayGap arraySpace
    hMeet hParts hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClr C core path omitted room
    X hRead hDirectFit hFoot hSizes hCut hApart hRoom hCore H hPrimFar hDirectFar hBuM hInside hPair hCoreUnion hOmit hFinal hRaw
    hProjected hGuardGeom

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_shoulderedCompileWallGuardedActualEvent_withHeldRooms_four_p2mProof_4d8f4d6c0f58 := @ContinuousRectangleTilings.LiteralCohortTags.exists_shoulderedCompileWallGuardedActualEvent_withHeldRooms_four_p2mProof_4d8f4d6c0f58
