-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_shoulderedActualTwoSidedCohortPayload_uniformScale_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:44:04.014932+00:00
-- url     : https://prove2.me/submissions/751e292c-e691-4e4d-9372-b791d6a131f3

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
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
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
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
import Definitions.hex_63.hex_c7.Def_RectangleTilingsTrimmedCohortArrays
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_06.hex_0d.Def_RectangleTilingsTwoSidedPhysicalTransverse
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_d5.hex_5e.Def_RectangleTilingsAuxiliaryCutAtlasCover
import Definitions.hex_17.hex_5d.Def_RectangleTilingsCompressedCutFamilies
import Definitions.hex_e1.hex_62.Def_RectangleTilingsCompressedNativeInput
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_b2.hex_ea.Def_RectangleTilingsWallReserveCharts
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b6.hex_b1.Def_RectangleTilingsCohortTerminalMatching
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_e8.hex_c0.Def_RectangleTilingsProjectedFootprintRepresentatives
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_52.hex_f7.Def_RectangleTilingsNetworkPeriodNeutral
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Theorems.hex_ab.hex_5f.Thm_ContinuousRectangleTilings_exists_shoulderedPlacedLeadUpperCohort_four
import Theorems.hex_d2.hex_b6.Thm_ContinuousRectangleTilings_openCornerEndpointTags_exact

/-!
# Uniform positive outputs for projected-neutral prefix cohorts

The bound on the number of output arrays is fixed by the original palette,
the period and the count of terminal pieces, before choosing clearances or
the output room. Each footprint is individually projected-original tileable.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- A bounded family of literal terminal boxes controls the charge of the
network region. Added neutral cells need no bound on their volume or side
lengths. The outputs have a common prescribed literal type. -/
theorem exists_uniform_networkOutput_arrays (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ K : ℕ, ∀ (n : ℕ), n ≤ N → ∀ (boxes : Fin n → HalfOpenLatticeBox 3),
      (Set.univ : Set (Fin n)).PairwiseDisjoint (fun j => (boxes j).finsetCells) →
      ∀ Z : Finset (Site 3),
      finiteRegionCharge (periodPalette M) Z =
          finiteRegionCharge (periodPalette M) (Finset.univ.biUnion fun j => (boxes j).finsetCells) →
      finiteRegionCharge (deleteAxisPalette P i) Z = 0 →
      ∀ (scale g h : ℕ) (O : HalfOpenLatticeBox 3), Nat.ModEq (M : ℕ) scale 1 →
      (∀ j, (footprintPackingWidth (M : ℕ) scale g K : ℤ) ≤ O.upper j - O.lower j) →
      ∃ k ≤ K, ∃ output : Fin k → Atom P,
        (∀ j, (output j).height = h) ∧
        (∀ j t, O.lower t + (g : ℤ) ≤ (arrayFootprint i (output j) scale).lower t ∧
          (arrayFootprint i (output j) scale).upper t + (g : ℤ) ≤ O.upper t) ∧
        (∀ j t, j ≠ t → (arrayFootprint i (output j) scale).SeparatedBy
          (arrayFootprint i (output t) scale) (g : ℤ)) ∧
        FiniteRegionTiling (deleteAxisPalette P i)
          (Finset.univ.biUnion fun j => (arrayFootprint i (output j) scale).finsetCells) ∧
        finiteRegionCharge (periodPalette M)
          (Finset.univ.biUnion fun j => (arrayFootprint i (output j) scale).finsetCells) =
          finiteRegionCharge (periodPalette M) Z := by
  let W := boundedChargeSumCatalogue (boxChargeCatalogueThree (periodPalette M) M) N
  obtain ⟨K, hK⟩ := exists_uniform_footprintCatalogue_placement M i hM W
  refine ⟨K, fun n hn boxes hdis Z hz hzero => ?_⟩
  have hq : finiteRegionCharge (periodPalette M) Z ∈ W := by
    rw [hz]
    exact (periodPalette_twoAxisCondition M).boxUnion_charge_mem_boundedCatalogue_three M M.pos
      (periodPalette_side_dvd M) hn boxes hdis
  exact hK _ hq (periodCharge_mem_footprintIdeal_of_projected_zero M i Z hzero)



end ContinuousRectangleTilings.ProjectedArray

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











































theorem openCornerEndpointTags_card {ι : Type*} (ports : Finset ι)
    (level : ι → ℤ) (len : ι → ℕ) (z : ℤ) :
    (openCornerEndpointTags ports level len z).card ≤ ports.card * 3 := by
  unfold openCornerEndpointTags
  exact (Finset.card_filter_le _ _).trans (by simp)





/-- The endpoint terminal family in the exact `Fin n` input format
used by the bounded output-array catalogue. -/
theorem openCornerEndpointTags_finiteCatalogue {ι : Type*} (ports : Finset ι)
    (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ) (z : ℤ)
    (hPart : ∀ p ∈ ports, (A p).Partitions)
    (hDisj : (ports : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells)) :
    ∃ n ≤ ports.card * 3, ∃ B : Fin n → HalfOpenLatticeBox 3,
      (Set.univ : Set (Fin n)).PairwiseDisjoint (fun k => (B k).finsetCells) ∧
      (Finset.univ : Finset (Fin n)).biUnion (fun k => (B k).finsetCells) =
        (openCornerEndpointTags ports level len z).biUnion (fun t => ((A t.1).terminalBoxes t.2).finsetCells) := by
  classical
  let tags := openCornerEndpointTags ports level len z
  let e : Fin tags.card ≃ ↥tags := (Fintype.equivFinOfCardEq (Fintype.card_coe tags)).symm
  let B (k : Fin tags.card) := (A (e k).val.1).terminalBoxes (e k).val.2
  obtain ⟨hPair, _, _⟩ := openCornerEndpointTags_exact ports A level len z hPart hDisj
  refine ⟨tags.card, openCornerEndpointTags_card ports level len z, B, ?_, ?_⟩
  · intro k _ j _ hne
    exact hPair (e k).property (e j).property (fun h => hne (e.injective (Subtype.ext h)))
  · ext u
    constructor
    · intro hu
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨(e k).val, (e k).property, hk⟩
    · intro hu
      obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨j, hj⟩ := e.surjective ⟨k, hk⟩
      have he : B j = (A k.1).terminalBoxes k.2 := by simp [B, hj]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, he.symm ▸ hu⟩





end ContinuousRectangleTilings

end

/-! Periodic base pieces of the actual lower part of a cohort converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedArray



namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)}









theorem periodTiling (M : ℕ+) (C : CohortCoreCover M width U) : FiniteRegionTiling (periodPalette M) U := by
  rw [← C.cover]
  apply FiniteRegionTiling.biUnion
  · exact fun _ _ _ _ he => C.disjoint he
  · intro t _
    obtain ⟨i, hi⟩ := C.periodic t
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := by
      by_cases h : i = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0, Ne.symm h⟩
    exact (C.box t).exists_periodBarTiling M j
      (fun k => sub_nonneg.mp ((Int.natCast_nonneg width).trans (C.fat t k))) (hi j hj)



end CohortCoreCover











end ContinuousRectangleTilings

end

/-! Finite supports and actual separation for the two-sided cohort combs. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.TwoSidedCohortComb

open PrivateCohortComb RectilinearNetworkSkeleton

variable {n : ℕ} (W : TwoSidedCohortComb n)























theorem physical_connected (T : ℕ) (hT : 0 < T) (v : Room n) :
    Relation.ReflTransGen (W.physical T hT).roomAdjacent (spine 0) v := by
  let L := W.physical T hT
  have hSpine (j : Fin (n + 1)) : Relation.ReflTransGen L.roomAdjacent (spine 0) (spine j) := by
    induction j using Fin.induction with
    | zero => exact .refl
    | succ k ih => exact ih.tail ⟨Sum.inr (Sum.inr k), Or.inl ⟨rfl, rfl⟩⟩
  have hElbow (j : Fin (n + 1)) : Relation.ReflTransGen L.roomAdjacent (spine 0) (elbow j) := by
    apply (hSpine j).tail
    refine ⟨.inr (.inl j), ?_⟩
    change (W.linkLow (.inr (.inl j)) = spine j ∧ W.linkHigh (.inr (.inl j)) = elbow j) ∨
      (W.linkLow (.inr (.inl j)) = elbow j ∧ W.linkHigh (.inr (.inl j)) = spine j)
    by_cases h : W.lane j < W.spineY <;> simp [linkLow, linkHigh, h]
  rcases v with j | j | j
  · apply (hElbow j).tail
    refine ⟨.inl j, ?_⟩
    change (W.linkLow (.inl j) = elbow j ∧ W.linkHigh (.inl j) = .inl j) ∨
      (W.linkLow (.inl j) = .inl j ∧ W.linkHigh (.inl j) = elbow j)
    by_cases h : W.height j < W.level <;> simp [linkLow, linkHigh, terminal, h]
  · exact hElbow j
  · exact hSpine j

end ContinuousRectangleTilings.TwoSidedCohortComb

end

/-! Put a regular transverse comb and its literal leads back in physical axes. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings





namespace ProtectedNetworkLayout

variable {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g) (e : Fin 3 ≃ Fin 3)







theorem reindex_arm {v : V} {i : Fin 3} {side : Bool}
    (h : annularArmIndex i side ∈ L.arms v) :
    annularArmIndex (e.symm i) side ∈ (L.reindex e).arms v :=
  Finset.mem_image.mpr ⟨_, h, reindex_annularArmIndex _ _ _⟩



end ProtectedNetworkLayout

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

/-! Literal physical terminal arms of the two-sided comb. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.TwoSidedCohortComb

open RectilinearNetworkSkeleton PrivateCohortComb

variable {n : ℕ} (W : TwoSidedCohortComb n)





theorem physicalWithEntrances_has_arm (T : ℕ) (hT : 0 < T) (axis : Fin (n + 1) → Fin 3)
    (side : Fin (n + 1) → Bool) (j : Fin (n + 1)) :
    annularArmIndex (axis j) (side j) ∈ (W.physicalWithEntrances T hT axis side).arms (terminal j) :=
  Finset.mem_union_right _ (Finset.mem_singleton_self _)





theorem physicalTransverse_connected (T : ℕ) (hT : 0 < T) (e : Fin 3 ≃ Fin 3)
    (side : Fin (n + 1) → Bool) :
    ∀ v, Relation.ReflTransGen (W.physicalTransverse T hT e side).roomAdjacent (spine 0) v :=
  W.physical_connected T hT


end ContinuousRectangleTilings.TwoSidedCohortComb

end

/-! The actual native and array rooms are preserved in the common cohort layout. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open PrivateCohortComb RectilinearNetworkSkeleton

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)








variable (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)













theorem twoSidedCohortLayout_connected (T : ℕ) (hT : 0 < T) (z : Cut S level len start top)
    (v : Room (CohortSize S level len start top z)) :
    Relation.ReflTransGen (twoSidedCohortLayout S level len start top W order side T hT z).roomAdjacent
        (spine 0) v :=
  (W z).physicalTransverse_connected T hT cohortRoutingAxes _ v





variable {S level len start top W order side}
  {q : Slot S level len start top → Site 3} {array : Cut S level len start top → Site 3}
  (hRead : ∀ z j, (W z).roomSite (terminal j) =
    reindexSite cohortRoutingAxes ((order z j).val.elim q array))

include hRead







end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Place actual output arrays at the chosen room for a literal event cut. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags ProjectedArray

/-- The finite rectangular input catalogue sees the exact tagged cut
inventory, including the two literal parts of a G complement. -/
theorem LiteralCohortTags.cohortPrefixBase_eq_rectangularTerminals {ι : Type}
    (S : Finset ι) (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (z : Cut S level len start top)
    (hPart : ∀ p ∈ S, (A p).Partitions)
    (hApart : (S : Set ι).PairwiseDisjoint fun p => (A p).carrier.finsetCells) :
    cohortPrefixBase S level len start top (fun p => (A p).footprint.finsetCells)
      (fun p => (A p).carrier.finsetCells) z = (openCornerEndpointTags S level len z.val).biUnion
        (fun t => ((A t.1).terminalBoxes t.2).finsetCells) := by
  classical
  obtain ⟨_, hCover, _⟩ := openCornerEndpointTags_exact S A level len z.val hPart hApart
  rw [hCover]
  have hz := cut_inside S level len start top z
  ext x
  simp only [cohortPrefixBase, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨p, b⟩, hp⟩, hg, hx⟩
    obtain ⟨hs, hP, _, _⟩ := mem_tags.mp hp
    have hTag := (mem_groups S level len start top).mp hg
    cases b
    · have hE : level p = z.val := hTag
      exact Or.inr ⟨p, ⟨hs, hE, hP⟩, (hPart p hs).gTerminal_eq.symm ▸ hx⟩
    · exact Or.inl ⟨p, ⟨hs, hTag, hP⟩, hx⟩
  · rintro (⟨p, ⟨hp, he, hl⟩, hx⟩ | ⟨p, ⟨hp, he, hl⟩, hx⟩)
    · have ht : (p, true) ∈ tags S level len start top :=
        mem_tags.mpr ⟨hp, hl, by simpa [height, he] using hz.1, by simpa [height, he] using hz.2⟩
      exact ⟨⟨(p, true), ht⟩, (mem_groups S level len start top).mpr he, hx⟩
    · have ht : (p, false) ∈ tags S level len start top :=
        mem_tags.mpr ⟨hp, hl, by simpa [height, he] using hz.1, by simpa [height, he] using hz.2⟩
      exact ⟨⟨(p, false), ht⟩, (mem_groups S level len start top).mpr he, (hPart p hp).gTerminal_eq ▸ hx⟩

/-- Choose the bounded physical array pattern in the actual regular
room for each literal event height. The geometric charge depends on
the original cohort and the independently proved lower periodic core. -/
theorem TwoAxisCondition.exists_uniform_actualCohortOutputPattern_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (maxPorts : ℕ) :
    ∃ K : ℕ, ∀ {ι : Type} (S : Finset ι), S.card ≤ maxPorts →
      ∀ (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (z : Cut S level len start top),
      (∀ p ∈ S, (A p).Partitions) → (S : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells) →
      let input := cohortPrefixBase S level len start top (fun p => (A p).footprint.finsetCells)
        (fun p => (A p).carrier.finsetCells) z
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) input = 0 →
      ∀ (N : Finset (Site 3)) (width scale gap : ℕ) (O : HalfOpenLatticeBox 3),
      CohortCoreCover M width N → Disjoint input N → O.finsetCells ⊆ N →
      Nat.ModEq (M : ℕ) scale 1 →
      (∀ j, (footprintPackingWidth (M : ℕ) scale gap K : ℤ) ≤ O.upper j - O.lower j) →
      Nonempty (PhysicalCohortArrayPattern P M movie input O scale gap (z.val - start).toNat K) := by
  obtain ⟨K, solve⟩ := exists_uniform_networkOutput_arrays M movie hM (maxPorts * 3)
  refine ⟨K, ?_⟩
  intro ι S hCount A level len start top z hPart hApart input hZero
    N width scale gap O C hCore hRoom hPhase hFit
  have hEq := cohortPrefixBase_eq_rectangularTerminals S A level len start top z hPart hApart
  obtain ⟨n, hn, box, hPair, hCover⟩ := openCornerEndpointTags_finiteCatalogue S A level len z.val hPart hApart
  have hInput : Finset.univ.biUnion (fun t => (box t).finsetCells) = input := hCover.trans hEq.symm
  have hMP : ∀ R ∈ ContinuousRectangleTilings.deleteAxisPalette P movie, ∀ j, (R j : ℕ) ∣ (M : ℕ) := by
    intro R hR j
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hR
    exact hM r hr (movie.succAbove j)
  have hQ := hP.deleteAxisPalette movie
  have hPeriod : finiteRegionCharge (periodPalette M) (input ∪ N) = finiteRegionCharge (periodPalette M) input := by
    rw [finiteRegionCharge_union _ _ _ hCore, C.periodTiling M |>.charge_eq_zero, add_zero]
  have hCharge : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (input ∪ N) = 0 := by
    rw [finiteRegionCharge_union _ _ _ hCore, C.projected_charge_zero hQ hMP, hZero, add_zero]
  obtain ⟨k, hk, atoms, hh, hClear, hSep, hPositive, hOutput⟩ := solve n
    (hn.trans (Nat.mul_le_mul_right 3 hCount)) box hPair (input ∪ N) (hPeriod.trans (by rw [hInput])) hCharge
    scale gap (z.val - start).toNat O hPhase hFit
  exact ⟨⟨k, hk, atoms, hh, hClear, hSep, hPositive, hOutput.trans hPeriod⟩⟩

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

/-- Select the physical output arrays inside the fixed actual cap room
from the raw input's charge. The upper auxiliary solver receives the
trimmed pattern with every chosen array unchanged. -/
theorem TwoAxisCondition.exists_uniform_refinedCohortArrayPattern_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (maxPorts : ℕ) :
    ∃ K : ℕ, ∀ {ι : Type} (S : Finset ι), S.card ≤ maxPorts →
      ∀ (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (z : Cut S level len start top),
      (∀ p ∈ S, (A p).Partitions) → (S : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells) →
      ∀ (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
        (core : Finset (Site 3)) (width scale gap : ℕ) (O : HalfOpenLatticeBox 3),
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let group := groups S level len start top z
      let raw := slotRawInput S level len start top F carrier
      let trim := slotTrimmedInput S level len start top F carrier C
      (∀ t, (C t).original.gTerminal = raw t.val) →
      (∀ t k, (M : ℕ) ∣ (C t).collarWidth k) →
      (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
      (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
      finiteRegionCharge (deleteAxisPalette P movie) (group.biUnion raw) = 0 →
      CohortCoreCover M width core → Disjoint (group.biUnion raw) core → O.finsetCells ⊆ core →
      Nat.ModEq (M : ℕ) scale 1 →
      (∀ j, (footprintPackingWidth (M : ℕ) scale gap K : ℤ) ≤ O.upper j - O.lower j) →
      Nonempty (PhysicalCohortArrayPattern P M movie (group.biUnion trim) O scale gap (z.val - start).toNat K) := by
  classical
  obtain ⟨K, build⟩ := hP.exists_uniform_actualCohortOutputPattern_four M movie hM maxPorts
  refine ⟨K, ?_⟩
  intro ι S hCount A level len start top z hPart hApart C core width scale gap O
    F carrier group raw trim hRead hP hY hZ hRaw hCover hCore hRoom hPhase hSize
  obtain ⟨R⟩ := build S hCount A level len start top z hPart hApart hRaw
    core width scale gap O hCover hCore hRoom hPhase hSize
  have hF (p : ι) (hp : p ∈ S) : F p ⊆ carrier p := (hPart p hp).footprint_inCarrier
  obtain ⟨hR, hT⟩ := group_slot_raw_trimmed_pairwise S level len start top z F carrier C hF hApart hRead hY hZ
  refine ⟨R.trimStartingCollars group raw trim hR hT ?_⟩
  intro t _
  by_cases ht : t ∈ startingCollarSlots S level len start top
  · let i : ↥(startingCollarSlots S level len start top) := ⟨t, ht⟩
    exact Or.inr ⟨C i, (hRead i).symm, by simp [trim, slotTrimmedInput, ht, i],
      hP i, hY i, hZ i⟩
  · exact Or.inl (by simp [trim, slotTrimmedInput, ht, raw])

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Literal cap and lead attachments inside each actual placed cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open PrivateCohortComb RectilinearNetworkSkeleton

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
  (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)







theorem twoSidedCohortLayout_nativeRoom
    (q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
    (hRead : ∀ z j, (W z).roomSite (terminal j) =
      reindexSite cohortRoutingAxes ((order z j).val.elim q array))
    (T : ℕ) (hT : 0 < T) (z : Cut S level len start top) (t : CohortNative z) :
    let L := twoSidedCohortLayout S level len start top W order side T hT z
    let into := localCohortNativeRoom order z t
    L.room into = placedGridRoom T (q t.val) ∧ L.roomCore into = placedGridCore T (q t.val) ∧
      annularArmIndex 2 (side t.val) ∈ L.arms into := by
  intro L into
  let j := (order z).symm ⟨.inl t.val, (inl_mem_cohortCombMembers S level len start top).mpr
    ((mem_groups S level len start top).mp t.property)⟩
  have hTag : (order z j).val = .inl t.val := by unfold j; rw [Equiv.apply_symm_apply]
  have hSite := hRead z j
  rw [hTag] at hSite
  refine ⟨?_, ?_, ?_⟩
  · change (placedGridRoom T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hSite]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridRoom]
  · change (placedGridCore T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hSite]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridCore]
  · let localSide (k : Fin (CohortSize S level len start top z + 1)) := (order z k).val.elim side (fun _ => false)
    have hArm := ((W z).physicalWithEntrances T hT (fun _ => cohortRoutingAxes.symm 2) localSide).reindex_arm
      cohortRoutingAxes.symm ((W z).physicalWithEntrances_has_arm T hT (fun _ => cohortRoutingAxes.symm 2) localSide j)
    have hSide : localSide j = side t.val := by simp [localSide, hTag]
    change annularArmIndex 2 (side t.val) ∈ ((W z).physicalTransverse T hT cohortRoutingAxes localSide).arms (terminal j)
    simpa only [Equiv.symm_symm, Equiv.apply_symm_apply, hSide, TwoSidedCohortComb.physicalTransverse] using hArm





end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Select the real regular event arrays and positive H cover with the early wall reserve. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray PrivateCohortComb RectilinearNetworkSkeleton

private theorem cohortNative_biUnion {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
    (z : Cut S level len start top) (U : Slot S level len start top → Finset (Site 3)) :
    (Finset.univ.biUnion fun t : CohortNative z => U t.val) = (groups S level len start top z).biUnion U := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨t, _, hx⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨t.val, t.property, hx⟩
  · intro h
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, hx⟩

private theorem castShoulderedPayload {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {U V core : Finset (Site 3)} {room B : HalfOpenLatticeBox 3}
    {a gap front arrayCount shoulder width bound reserve : ℕ}
    (h : U = V) :
    let Payload (R : Finset (Site 3)) :=
      ∃ Y : PhysicalCohortArrayPattern P M movie R room a gap front arrayCount,
      let collars (p : Fin Y.count) := paletteHalo (arrayFootprint movie (Y.array p) a) shoulder
      let holes := Finset.univ.biUnion fun p => (collars p).finsetCells
      ∃ H : AuxiliaryBasePrimitiveCover M width bound ((R ∪ core) \ holes),
        (∀ p, (collars p).IsNestedIn room) ∧
        (Pairwise fun p q => Disjoint (collars p).finsetCells (collars q).finsetCells) ∧
        (∀ p, (H.box p).NormalWallMargins B (H.normal p) reserve ∧
          (H.box p).NormalContactWidth B (H.normal p) reserve)
    Payload U → Payload V := by
  cases h
  exact id

theorem exists_shoulderedActualTwoSidedCohortPayload_uniformScale_four_p2mProof_f69650053176 {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M c d : ℕ+) (movie : Fin 4) (width coreWidth : ℕ) (hWide : 0 < width)
    (hc : width ≤ c) (hd : width ≤ d) (hcd : Nat.Coprime c d)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ)),
      (M : ℕ) ∣ (period : ℕ) → D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ maxPorts : ℕ, ∃ arrayCount : ℕ,
      ∀ N nativeCount : ℕ, ∃ regularFat regularClear : ℕ, 0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ shoulder : ℕ, (period : ℕ) ≤ shoulder → (period : ℕ) ∣ shoulder →
      ∀ {ι : Type} (S : Finset ι), S.card ≤ maxPorts →
      ∀ (B : HalfOpenLatticeBox 3) (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
        (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
        (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
          ↥(cohortCombMembers S level len start top z))
        (R : Slot S level len start top → HalfOpenLatticeBox 3)
        (fine q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
        (side : Slot S level len start top → Bool)
        (plane : Slot S level len start top → ℤ) (path : Slot S level len start top → Finset (Site 3))
        (T enlargement clearance : ℕ),
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      ∀ (hMesh : 0 < mesh) (z : Cut S level len start top),
      let L := twoSidedCohortLayout S level len start top W order side mesh hMesh z
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let raw := slotRawInput S level len start top F carrier
      let input := slotTrimmedInput S level len start top F carrier C
      let lead (t : CohortNative z) := nativeWideLeadTube (R t.val) mesh (q t.val) (side t.val) true
      let late := L.innerNetwork ∪ Finset.univ.biUnion (fun t : CohortNative z => (lead t).finsetCells)
      let core := Finset.univ.biUnion (fun t : CohortNative z => path t.val) ∪ late
      let cap := L.roomCore (localCohortOutputRoom order z)
      let U := (groups S level len start top z).biUnion input
      (∀ p ∈ S, (A p).Partitions) →
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ t, (C t).original.gTerminal = raw t.val) →
      (∀ t k, (M : ℕ) ∣ (C t).collarWidth k) →
      (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
      (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
      finiteRegionCharge (deleteAxisPalette P movie) ((groups S level len start top z).biUnion raw) = 0 →
      (∀ t j, (W t).roomSite (terminal j) = reindexSite cohortRoutingAxes ((order t j).val.elim q array)) →
      coreWidth ≤ mesh → (M : ℕ) ∣ mesh →
      (∀ t : CohortNative z, CohortCoreCover M coreWidth (path t.val)) →
      ∀ (branch : ∀ t : CohortNative z, NativeAuxiliaryBranch (nativeFat + 2 * reserve) (input t.val) (path t.val)
        (nativeLandingRoom (R t.val) T wing (fine t.val) (side t.val) (plane t.val))),
      (∀ j, B.lower j + 2 * (reserve : ℤ) < B.upper j) →
      L.arena ⊆ (⟨fun j => B.lower j + (reserve : ℤ) + 1,
        fun j => B.upper j - (reserve : ℤ) - 1⟩ : HalfOpenLatticeBox 3).finsetCells →
      (∀ t : CohortNative z, (R t.val).IsNestedIn B) →
      (∀ (t : CohortNative z) j, j ≠ (2 : Fin 3) →
        (R t.val).lower j ≤ (placedGridRoom mesh (q t.val)).lower j ∧
        (placedGridRoom mesh (q t.val)).upper j ≤ (R t.val).upper j) →
      (∀ t : CohortNative z, (reserve : ℤ) < (R t.val).upper 2 - (R t.val).lower 2) →
      reserve < mesh →
      (∀ (t : CohortNative z) j, j ≠ (2 : Fin 3) → fine t.val j = wideNativeFineLabel enlargement (q t.val j)) →
      (∀ t : CohortNative z, (R t.val).lower 2 ≤ plane t.val ∧ plane t.val ≤ (R t.val).upper 2) →
      (∀ (t : CohortNative z) j, j ≠ (2 : Fin 3) →
        let landing := nativeLandingRoom (R t.val) T wing (fine t.val) (side t.val) (plane t.val)
        (R t.val).lower j ≤ landing.lower j ∧ landing.upper j ≤ (R t.val).upper j) →
      (∀ t : CohortNative z, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (if side t.val then plane t.val - (R t.val).lower 2
        else (R t.val).upper 2 - plane t.val)) →
      (projectedOutletWindowWidth period a K gap : ℤ) + 2 * (reserve : ℤ) ≤ mesh →
      (∀ t : CohortNative z, (max mesh (depth + 2 * reserve) : ℤ) ≤
        (nativeWideLeadEnds (R t.val) mesh (q t.val) (side t.val)).2 -
        (nativeWideLeadEnds (R t.val) mesh (q t.val) (side t.val)).1) →
      regularFat + 2 * reserve ≤ mesh →
      (∀ t : CohortNative z, Disjoint L.innerNetwork (lead t).finsetCells) →
      (Pairwise fun t u : CohortNative z => Disjoint (lead t).finsetCells (lead u).finsetCells) →
      7 * Fintype.card (Room (CohortSize S level len start top z)) +
        Fintype.card (Link (CohortSize S level len start top z)) + Fintype.card (CohortNative z) ≤ N →
      Fintype.card (CohortNative z) ≤ nativeCount →
      (∀ t : CohortNative z, Disjoint (input t.val) (path t.val)) →
      (Pairwise fun t u : CohortNative z => Disjoint (input t.val ∪ path t.val) (input u.val ∪ path u.val)) →
      (∀ t : CohortNative z, input t.val ∪ path t.val ⊆ (R t.val).finsetCells) →
      (∀ t : CohortNative z, Disjoint late (R t.val).finsetCells) →
      (∀ (t : CohortNative z) j, (R t.val).lower j < (R t.val).upper j) →
      Disjoint ((groups S level len start top z).biUnion raw) core →
      (∀ j, (footprintPackingWidth (M : ℕ) a clearance arrayCount : ℤ) ≤ cap.upper j - cap.lower j) →
      (∀ t v, EarlyWallReserve.EligibleBox B ((branch t).chart.cell v) reserve) →
      (∀ t v, EarlyWallReserve.EligibleBox B ((branch t).inputChart.box v) reserve) →
      (∀ t : CohortNative z, EarlyWallReserve.EligibleBox B (R t.val) reserve) →
      U ∪ core ⊆ B.finsetCells →
      let paddingGap := max clearance (regularClear + 2 * reserve + 2 * (period : ℕ) + 1)
      let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
      let floor := nativeFat + regularFat + depth + span + 10 * reserve + 3
      let keep := max floor (footprintPackingWidth (M : ℕ) a paddingGap arrayCount)
      let count := 2 * (N + 11 * nativeCount) + 2
      (∀ j, (capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (shoulder - (period : ℕ))) : ℤ)
        ≤ cap.upper j - cap.lower j) →
      ∃ (_core : CohortCoreCover M coreWidth core)
        (Y : PhysicalCohortArrayPattern P M movie U cap a paddingGap (z.val - start).toNat arrayCount),
      let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) a
      let collars (p : Fin Y.count) := paletteHalo (atom p) shoulder
      let holes := Finset.univ.biUnion fun p => (collars p).finsetCells
      ∃ H : AuxiliaryBasePrimitiveCover M width bound ((U ∪ core) \ holes),
        (∀ p, (collars p).IsNestedIn cap) ∧
        (Pairwise fun p q => Disjoint (collars p).finsetCells (collars q).finsetCells) ∧
        (∀ p, (H.box p).NormalWallMargins B (H.normal p) reserve ∧
          (H.box p).NormalContactWidth B (H.normal p) reserve) := by
  classical
  obtain ⟨D, hD, upper⟩ := exists_shoulderedPlacedLeadUpperCohort_four movie M c d width hWide hc hd hcd hM
  refine ⟨D, hD, fun period hp hMP hDM reserve hr => ?_⟩
  obtain ⟨minimum, hMin, upper⟩ := upper period hp hMP hDM reserve hr
  refine ⟨minimum, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hFat, hClear, upper⟩ := upper a ha hPhase
  refine ⟨K, nativeFat, nativeClear, hFat, hClear, fun maxPorts => ?_⟩
  obtain ⟨arrayCount, pack⟩ := TwoAxisCondition.exists_uniform_refinedCohortArrayPattern_four hP M movie hM maxPorts
  refine ⟨arrayCount, fun N nativeCount => ?_⟩
  obtain ⟨regularFat, regularClear, hrF, hrC, upper⟩ := upper N arrayCount nativeCount
  refine ⟨regularFat, regularClear, hrF, hrC, fun gap depth hG hRG hDepth => ?_⟩
  obtain ⟨bound, upper⟩ := upper gap depth hG hRG hDepth
  refine ⟨bound, ?_⟩
  intro shoulder hShoulder hShoulderPeriod ι S hMax B A level len start top C W order R fine q array side plane path T enlargement clearance wing mesh
    hMesh z L F carrier raw input lead late core cap U
    hParts hCarrier hReadC hPerC hCY hCZ hRaw hRead hWidth hPer hPath hBranch hReserveRoom hArena hRN hRoomTang hRWidth hMeshR hFine hPlane hTang hDep
    hWindow hLength hRegFat hApart hPair hN hNat hIDis hIPair hIIn hLate hPos hRawCore hSize hCCut hFCut hRCut hSub paddingGap span floor keep count hShoulderSize
  let capRoom := localCohortOutputRoom order z
  have hCap : cap.finsetCells ⊆ core := by
    intro x hx
    apply Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_biUnion.mpr ⟨Sum.inl capRoom, Finset.mem_univ _, Finset.mem_union_left _ hx⟩
  have hOut (t : CohortNative z) : Disjoint (path t.val) late :=
    ((hLate t).mono_right ((Finset.subset_union_right : path t.val ⊆ input t.val ∪ path t.val).trans (hIIn t))).symm
  let cover : CohortCoreCover M coreWidth core :=
    twoSidedCohortCoreCover W order side mesh hMesh M coreWidth hWidth hPer R q path z hPath
      (fun t => (le_max_left (mesh : ℤ) ((depth : ℤ) + 2 * (reserve : ℤ))).trans (hLength t)) hApart hPair
      (fun _ _ h => (hIPair h).mono Finset.subset_union_right Finset.subset_union_right) hOut
  have hMod : Nat.ModEq (M : ℕ) a 1 := hPhase.of_dvd hMP
  obtain ⟨X⟩ := pack S hMax A level len start top z hParts hCarrier C core coreWidth a clearance cap
    hReadC hPerC hCY hCZ hRaw cover hRawCore hCap hMod hSize
  have hI : (Finset.univ.biUnion fun t : CohortNative z => input t.val) = U := cohortNative_biUnion z input
  let X' : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion fun t : CohortNative z => input t.val)
      cap a clearance (z.val - start).toNat arrayCount := hI.symm ▸ X
  have hIZ (t : CohortNative z) : Disjoint (input t.val) core := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hy
      by_cases h : t = u
      · subst u
        exact Finset.disjoint_left.mp (hIDis t) hx hu
      · exact Finset.disjoint_left.mp (hIPair h) (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hu)
    · exact Finset.disjoint_left.mp (hLate t) hy ((hIIn t) (Finset.mem_union_left _ hx))
  have hZ : Disjoint (Finset.univ.biUnion fun t : CohortNative z => input t.val) core := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (hIZ t) ht hy
  have hCoh :
      ∀ t : CohortNative z, L.room (localCohortNativeRoom order z t) = placedGridRoom mesh (q t.val) ∧
        L.roomCore (localCohortNativeRoom order z t) = placedGridCore mesh (q t.val) ∧
        annularArmIndex 2 (side t.val) ∈ L.arms (localCohortNativeRoom order z t) :=
    twoSidedCohortLayout_nativeRoom W order side q array hRead mesh hMesh z
  obtain ⟨Y, H, hHoles, hPairHoles, hWall⟩ := upper shoulder hShoulder hShoulderPeriod T enlargement B L (spine 0) capRoom (fun t : CohortNative z => R t.val)
    (fun t => fine t.val) (fun t => q t.val) (fun t => side t.val) (fun t => plane t.val)
    (localCohortNativeRoom order z) (fun t => input t.val) (fun t => path t.val)
    (z.val - start).toNat clearance coreWidth X' hBranch hReserveRoom hArena hRN hRoomTang hRWidth hMeshR (fun t => ⟨(hCoh t).1, (hCoh t).2.1⟩)
    hFine hPlane hTang hDep hWindow hLength hRegFat
    (twoSidedCohortLayout_connected S level len start top W order side mesh hMesh z)
    (fun t => (hCoh t).2.2) hApart hPair hN hNat hIDis hIPair hIIn hLate hPos cover hZ hCCut hFCut hRCut (by rwa [hI]) hShoulderSize
  exact ⟨cover, castShoulderedPayload hI ⟨Y, H, hHoles, hPairHoles, hWall⟩⟩

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_shoulderedActualTwoSidedCohortPayload_uniformScale_four_p2mProof_f69650053176 := @ContinuousRectangleTilings.LiteralCohortTags.exists_shoulderedActualTwoSidedCohortPayload_uniformScale_four_p2mProof_f69650053176
