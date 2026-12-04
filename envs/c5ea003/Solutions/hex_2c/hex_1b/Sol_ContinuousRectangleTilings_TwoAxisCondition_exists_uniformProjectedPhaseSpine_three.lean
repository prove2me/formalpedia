-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniformProjectedPhaseSpine_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:17:52.290702+00:00
-- url     : https://prove2.me/submissions/d2d50c9f-aeff-49e9-a38a-ddb84da01c06

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_52.hex_da.Def_RectangleTilingsProducerCollarInventory
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_29.hex_0e.Def_RectangleTilingsPrivateColumnDeparture
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_bc.hex_ab.Def_RectangleTilingsPrivateCollectorInventories
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_a3.hex_58.Def_RectangleTilingsCapCornerReservedBand
import Definitions.hex_55.hex_fd.Def_RectangleTilingsBilateralInsetCapProducerGuards
import Definitions.hex_78.hex_10.Def_RectangleTilingsMixedProducerGuardAssembly
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_1e.hex_4f.Def_RectangleTilingsWholeNativeSpineCatalogue
import Definitions.hex_81.hex_4b.Def_RectangleTilingsLiteralProducerCatalogue
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_0a.hex_2c.Def_RectangleTilingsLatticeShellConnectivity
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_fd.hex_27.Def_RectangleTilingsPrivateColumnExterior
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_93.hex_67.Def_RectangleTilingsPositiveSpinePhysicalReadback
import Definitions.hex_1a.hex_91.Def_RectangleTilingsProjectedCapBandScales
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_49.hex_1a.Def_RectangleTilingsInsetPhaseCapGrid
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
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
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_e6.hex_9f.Def_RectangleTilingsProjectedPhaseInputs
import Definitions.hex_1c.hex_ae.Def_RectangleTilingsProjectedSpineLateScales
import Definitions.hex_4c.hex_33.Def_RectangleTilingsCapCornerEscapeChain
import Definitions.hex_13.hex_17.Def_RectangleTilingsCapCornerLeadGeometry
import Definitions.hex_78.hex_f1.Def_RectangleTilingsCapLeadTopologyRegistry
import Definitions.hex_6c.hex_ce.Def_RectangleTilingsRealizedBilateralCapRelaySelection
import Definitions.hex_70.hex_5b.Def_RectangleTilingsRealizedBilateralCapRelayData
import Definitions.hex_0d.hex_1a.Def_RectangleTilingsLiteralCapCornerCatalogue
import Definitions.hex_2e.hex_ce.Def_RectangleTilingsInsetCapProducerGuardReadback
import Definitions.hex_3d.hex_ef.Def_RectangleTilingsCapRelayNeighborhoods
import Definitions.hex_1c.hex_f8.Def_RectangleTilingsCapReservedProducerGuards
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_59.hex_3c.Def_RectangleTilingsCapTopologyRegistryBounds
import Definitions.hex_09.hex_82.Def_RectangleTilingsRealizedBilateralCapRelayGeometry
import Definitions.hex_92.hex_63.Def_RectangleTilingsCapCornerLeadTail
import Definitions.hex_89.hex_38.Def_RectangleTilingsCapFourCellRelayChart
import Definitions.hex_12.hex_cd.Def_RectangleTilingsInsetLiteralCapPartition
import Definitions.hex_4c.hex_eb.Def_RectangleTilingsMixedProducerRegistryBounds
import Definitions.hex_1a.hex_5a.Def_RectangleTilingsRegisteredRibSliceExterior
import Definitions.hex_db.hex_da.Def_RectangleTilingsClippedBoxRemoval
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_ab.hex_3e.Def_RectangleTilingsOrientedWallTurnCollar
import Definitions.hex_04.hex_62.Def_RectangleTilingsProducerSliceShapes
import Definitions.hex_31.hex_3b.Def_RectangleTilingsCapLeadSliceShapes
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_16.hex_99.Def_RectangleTilingsPaletteBoundaryGaps
import Definitions.hex_53.hex_d5.Def_RectangleTilingsSelectedMixedNativeCapProducerGeometry
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsPrivateSpinePlacement
import Definitions.hex_65.hex_62.Def_RectangleTilingsPrivateCommonInterval
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_6c.hex_b6.Def_RectangleTilingsPrismConnectivity
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_b0.Def_RectangleTilingsMarkedNativeEscapes
import Definitions.hex_a2.hex_76.Def_RectangleTilingsCombPlacement
import Definitions.hex_09.hex_eb.Def_RectangleTilingsWallTurnCollar
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_1e.hex_d4.Def_RectangleTilingsCapEscapeEnvelope
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_37.hex_0a.Def_RectangleTilingsCapWallTurnSliceShape
import Definitions.hex_35.hex_15.Def_RectangleTilingsCapCornerEscapePlacement
import Definitions.hex_fc.hex_1c.Def_RectangleTilingsProjectedSpineScales
import Definitions.hex_a7.hex_ef.Def_RectangleTilingsProjectedNativeStage
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Theorems.hex_23.hex_25.Thm_ContinuousRectangleTilings_lowerWallTurnCollar_spec
import Theorems.hex_90.hex_27.Thm_ContinuousRectangleTilings_PrivateWrapper_SelectedPlacement_all_slices_connected_edges
import Theorems.hex_6f.hex_c6.Thm_ContinuousRectangleTilings_PrivateWrapper_SelectedPlacement_arena_slice_inside_base
import Theorems.hex_47.hex_6e.Thm_ContinuousRectangleTilings_PrivateWrapper_exists_boundary_backbone
import Theorems.hex_26.hex_0d.Thm_ContinuousRectangleTilings_ambient_exterior_connected_of_core
import Theorems.hex_55.hex_80.Thm_ContinuousRectangleTilings_remove_clipped_boxes_connected_nonempty
import Theorems.hex_89.hex_69.Thm_ContinuousRectangleTilings_exists_selectedHeterogeneousBoundaryProducerWindows
import Theorems.hex_82.hex_94.Thm_ContinuousRectangleTilings_mixedProducer_complete_guards
import Theorems.hex_05.hex_3f.Thm_ContinuousRectangleTilings_realizedNativeCap_mixed_guards
import Theorems.hex_dd.hex_ef.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_realizedInsetCapGridRelays_three
import Theorems.hex_c6.hex_3a.Thm_ContinuousRectangleTilings_InsetLiteralCapPartition_combine_originalCaps
import Theorems.hex_33.hex_25.Thm_ContinuousRectangleTilings_exists_selectedProducerScalarBudget
import Theorems.hex_c8.hex_9a.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_projectedNativeStages_three
import Theorems.hex_a9.hex_a0.Thm_ContinuousRectangleTilings_TwoAxisCondition_close_wholeNativePhaseCapSpine_three
import Theorems.hex_af.hex_fa.Thm_ContinuousRectangleTilings_ExteriorReceiver_exists_sourceCollarInventory
import Theorems.hex_ea.hex_ee.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_alignedPrivateCollector_edges_three

/-!
# Positive strips from a lower-dimensional tiling

A tiling of a transverse rectangle by the projected palette lifts
through any literal first-coordinate interval divisible by every
selected original first side.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings















theorem tailPrismBox_tailLatticeBox {n : ℕ} (a : ℤ) (L : ℕ)
    (B : HalfOpenLatticeBox (n + 1)) :
    tailPrismBox a L (tailLatticeBox B) = B.axisSlab 0 a (a + (L : ℤ)) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [tailPrismBox, tailLatticeBox, HalfOpenLatticeBox.axisSlab, Fin.succ_ne_zero]







end ContinuousRectangleTilings

/-! Choose each stationary collar inside the actual ambient box. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

theorem isNestedIn_of_nonempty_box_subset {d : ℕ} {B A : HalfOpenLatticeBox d}
    (hB : ∀ j, B.lower j < B.upper j) (hSub : B.finsetCells ⊆ A.finsetCells) :
    B.IsNestedIn A := by
  have hl : B.lower ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hB j⟩)
  let last : Site d := fun j => B.upper j - 1
  have hu : last ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr (fun j => by
    have h := hB j
    change B.lower j ≤ B.upper j - 1 ∧ B.upper j - 1 < B.upper j
    omega)
  intro j
  have h := (A.mem_finsetCells_iff _).mp (hSub hu) j |>.2
  change B.upper j - 1 < A.upper j at h
  exact ⟨((A.mem_finsetCells_iff _).mp (hSub hl) j).1, (hB j).le, by omega⟩

end ContinuousRectangleTilings.HalfOpenLatticeBox

namespace ContinuousRectangleTilings.StationaryColumnCollar









end ContinuousRectangleTilings.StationaryColumnCollar

end

/-! Literal phase padding for the normal supports of processor blocks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_phasePadding_endpoints (M : ℕ) (hM : 0 < M)
    (phase lower upper : ℤ) (gap : ℕ) :
    ∃ a b : ℤ,
      a ≡ phase [ZMOD (M : ℤ)] ∧ b ≡ phase [ZMOD (M : ℤ)] ∧
      lower - (gap : ℤ) - (M : ℤ) < a ∧ a ≤ lower - (gap : ℤ) ∧
      upper + (gap : ℤ) ≤ b ∧ b < upper + (gap : ℤ) + (M : ℤ) := by
  let origin := lower - (gap : ℤ) - (M : ℤ) + 1
  let a := residueLaneStart M origin 0 phase 0
  let b := residueLaneStart M (upper + (gap : ℤ)) 0 phase 0
  have hL := residueLaneStart_spec M hM origin 0 phase 0
  have hR := residueLaneStart_spec M hM (upper + (gap : ℤ)) 0 phase 0
  change origin + (0 : ℤ) * 0 ≤ a ∧ a < origin + (0 : ℤ) * 0 + (M : ℤ) ∧
    a ≡ phase [ZMOD (M : ℤ)] at hL
  change upper + (gap : ℤ) + (0 : ℤ) * 0 ≤ b ∧
    b < upper + (gap : ℤ) + (0 : ℤ) * 0 + (M : ℤ) ∧ b ≡ phase [ZMOD (M : ℤ)] at hR
  dsimp only [origin] at hL
  refine ⟨a, b, hL.2.2, hR.2.2, ?_, ?_, ?_, ?_⟩
  · have := hL.1; omega
  · have := hL.2.1; omega
  · have := hR.1; omega
  · have := hR.2.1; omega











end ContinuousRectangleTilings

end

/-! Exact projected charge of a wrapper containing both processor caps. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



theorem phaseCaps_partition (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ)
    (hL : B.lower i ≤ lo) (hM : lo ≤ hi) (hU : hi ≤ B.upper i) :
    let C := (B.axisSlab i lo hi).finsetCells
    Disjoint (phaseCapCells B i lo hi) C ∧ phaseCapCells B i lo hi ∪ C = B.finsetCells := by
  intro C
  have hLeft := B.axisSlab_finsetCells_disjoint i (B.lower i) lo hi
  have hRight := (B.axisSlab_finsetCells_disjoint i lo hi (B.upper i)).symm
  constructor
  · exact Finset.disjoint_union_left.mpr ⟨hLeft, hRight⟩
  · unfold phaseCapCells
    rw [Finset.union_right_comm]
    change ((B.axisSlab i (B.lower i) lo).finsetCells ∪ (B.axisSlab i lo hi).finsetCells) ∪
      (B.axisSlab i hi (B.upper i)).finsetCells = B.finsetCells
    rw [B.axisSlab_finsetCells_split i (B.lower i) lo hi hL hM,
      B.axisSlab_finsetCells_split i (B.lower i) hi (B.upper i) (hL.trans hM) hU,
      HalfOpenLatticeBox.axisSlab_eq_self]





end ContinuousRectangleTilings

end

/-!
# Literal three-piece terminal escapes

A source room and its private column have globally clear transverse
projections against the foreign columns. A bounded search supplies one
clear horizontal bridge. The resulting three boxes share that actual
horizontal band; no unverified planar detour is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

open SparseDetours











theorem source_mem (a : ℕ) (T : HalfOpenLatticeBox 2) (y : ℤ) :
    T.finsetCells ⊆ (sourceLeg a T y).finsetCells := by
  intro u hu
  have hh := (T.mem_finsetCells_iff u).mp hu
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · exact hh 0
  · change min (T.lower 1) y ≤ u 1 ∧ u 1 < max (T.upper 1) (y + a)
    exact ⟨(min_le_left _ _).trans (hh 1).1, (hh 1).2.trans_le (le_max_left _ _)⟩



theorem common_band (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    ∀ k, (piece a T q y k).lower 1 ≤ y ∧ y + a ≤ (piece a T q y k).upper 1 := by
  intro k
  fin_cases k
  · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · exact ⟨le_rfl, le_rfl⟩
  · change min (q 1) y ≤ y ∧ y + a ≤ max (q 1) y + a
    have hm := le_max_right (q 1) y
    exact ⟨min_le_right _ _, by omega⟩





























end ContinuousRectangleTilings.TerminalEscapes

end

/-! Actual lattice paths inside the three-box terminal escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes







theorem piece_subset_cells (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) (k : Fin 3) :
    (piece a T q y k).finsetCells ⊆ cells a T q y := by
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hu⟩







end ContinuousRectangleTilings.TerminalEscapes

end

/-! Literal exterior rays for the boundary-attached three-box escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes











































theorem hull_local_bound (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R) :
    ∀ j, T.lower j - (D + R) ≤ (hull a T q y).lower j ∧
      (hull a T q y).upper j ≤ T.upper j + (D + R) := by
  have hq0 := abs_le.mp (hQ 0)
  have hq1 := abs_le.mp (hQ 1)
  have hy' := abs_le.mp hy
  have hf0 := hFat 0
  have hf1 := hFat 1
  intro j
  fin_cases j
  · change T.lower 0 - (D + R) ≤ min (T.lower 0) (q 0) ∧
      max (T.upper 0) (q 0 + a) ≤ T.upper 0 + (D + R)
    exact ⟨le_min (by omega) (by omega), max_le (by omega) (by omega)⟩
  · change T.lower 1 - (D + R) ≤ min (min (T.lower 1) (q 1)) y ∧
      max (max (T.upper 1) (q 1 + a)) (y + a) ≤ T.upper 1 + (D + R)
    exact ⟨le_min (le_min (by omega) (by omega)) (by omega),
      max_le (max_le (by omega) (by omega)) (by omega)⟩



end ContinuousRectangleTilings.TerminalEscapes

end

/-!
# Removing the inactive private columns after the terminal nodes

Private columns are strictly interior. Their actual one-cell annuli are
connected and avoid the previously removed escape pieces by literal
one-unit box separation. No clearance from these columns was required
while the terminal-node collars were removed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes







theorem column_collar_avoids (Q T : HalfOpenLatticeBox 2) (hSep : Q.SeparatedBy T 1) :
    Disjoint (columnCollarOuter Q).cells T.cells := by
  obtain ⟨j, h | h⟩ := hSep
  all_goals
    apply Set.disjoint_left.mpr
    intro u hu hv
    have hq := hu j
    have ht := hv j
    change Q.lower j - 1 ≤ u j ∧ u j < Q.upper j + 1 at hq
    omega







end ContinuousRectangleTilings.TerminalEscapes

end

/-!
# A private disjoint chart retaining the literal terminal room

The source and target legs are each split into their original core and
two extensions. The seventh primitive is the actual intervening bridge.
Empty extensions can subsequently be omitted. No remote endpoint plane
is propagated through the terminal room.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapePartition

open TerminalEscapes SparseDetours





theorem verticalPart_cover (left right lower coreLower coreUpper upper : ℤ)
    (hLo : lower ≤ coreLower) (hCore : coreLower ≤ coreUpper) (hHi : coreUpper ≤ upper) :
    Finset.univ.biUnion (fun k => (verticalPart left right lower coreLower coreUpper upper k).finsetCells) =
      (rectangle left right lower upper).finsetCells := by
  ext u
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    have hx := ((verticalPart left right lower coreLower coreUpper upper k).mem_finsetCells_iff u).mp hk 0
    have hy := ((verticalPart left right lower coreLower coreUpper upper k).mem_finsetCells_iff u).mp hk 1
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · fin_cases k <;> exact hx
    · change lower ≤ u 1 ∧ u 1 < upper
      fin_cases k <;> dsimp [verticalPart, rectangle] at hy <;> omega
  · intro h
    have hx := ((rectangle left right lower upper).mem_finsetCells_iff u).mp h 0
    have hy := ((rectangle left right lower upper).mem_finsetCells_iff u).mp h 1
    change lower ≤ u 1 ∧ u 1 < upper at hy
    by_cases hl : u 1 < coreLower
    · refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ?_⟩
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hx
      · change lower ≤ u 1 ∧ u 1 < coreLower
        exact ⟨hy.1, hl⟩
    by_cases hh : u 1 < coreUpper
    · refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hx
      · change coreLower ≤ u 1 ∧ u 1 < coreUpper
        exact ⟨by omega, hh⟩
    · refine Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, ?_⟩
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hx
      · change coreUpper ≤ u 1 ∧ u 1 < upper
        exact ⟨by omega, hy.2⟩

















theorem sourcePart_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (y : ℤ) (hT : T.lower 1 ≤ T.upper 1) :
    Finset.univ.biUnion (fun k => (sourcePart a T y k).finsetCells) = (sourceLeg a T y).finsetCells :=
  verticalPart_cover _ _ _ _ _ _ (min_le_left _ _) hT (le_max_left _ _)

theorem targetPart_cover (a : ℕ) (q : Site 2) (y : ℤ) :
    Finset.univ.biUnion (fun k => (targetPart a q y k).finsetCells) =
      (CombPlacement.branch a (q 0) (q 1) y).finsetCells := by
  have he := verticalPart_cover (q 0) (q 0 + a) (min (q 1) y) (q 1) (q 1 + a)
    (max (q 1 + a) (y + a)) (min_le_left _ _) (by omega) (le_max_left _ _)
  have hBox : rectangle (q 0) (q 0 + a) (min (q 1) y) (max (q 1 + a) (y + a)) =
      CombPlacement.branch a (q 0) (q 1) y := by
    apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · exact max_add_add_right _ _ _
  rw [hBox] at he
  exact he




theorem bridge_legs_corridor_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hTX : T.lower 0 ≤ T.upper 0)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    ((sourceLeg a T y).finsetCells ∪ (CombPlacement.branch a (q 0) (q 1) y).finsetCells) ∪
      (corridor a T q y).finsetCells = cells a T q y := by
  have hSource (u : Site 2) (hx : T.lower 0 ≤ u 0 ∧ u 0 < T.upper 0)
      (hy : y ≤ u 1 ∧ u 1 < y + a) : u ∈ (sourceLeg a T y).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · have hb := common_band a T q y 0
      change min (T.lower 1) y ≤ u 1 ∧ u 1 < max (T.upper 1) (y + a)
      exact ⟨hb.1.trans hy.1, hy.2.trans_le hb.2⟩
  have hTarget (u : Site 2) (hx : q 0 ≤ u 0 ∧ u 0 < q 0 + a)
      (hy : y ≤ u 1 ∧ u 1 < y + a) : u ∈ (CombPlacement.branch a (q 0) (q 1) y).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · have hb := common_band a T q y 2
      exact ⟨hb.1.trans hy.1, hy.2.trans_le hb.2⟩
  have hCorr (u : Site 2) (hx : if T.upper 0 ≤ q 0 then T.upper 0 ≤ u 0 ∧ u 0 < q 0
      else q 0 + a ≤ u 0 ∧ u 0 < T.lower 0) (hy : y ≤ u 1 ∧ u 1 < y + a) :
      u ∈ (corridor a T q y).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    by_cases hb : T.upper 0 ≤ q 0
    · simp only [if_pos hb] at hx
      fin_cases j
      · simpa only [corridor, if_pos hb, rectangle, Matrix.cons_val_zero] using hx
      · simpa only [corridor, if_pos hb, rectangle, Matrix.cons_val_one] using hy
    · simp only [if_neg hb] at hx
      fin_cases j
      · simpa only [corridor, if_neg hb, rectangle, Matrix.cons_val_zero] using hx
      · simpa only [corridor, if_neg hb, rectangle, Matrix.cons_val_one] using hy
  ext u
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact piece_subset_cells a T q y 0 h
      · exact piece_subset_cells a T q y 2 h
    · have hx := (((corridor a T q y).mem_finsetCells_iff u).mp h) 0
      have hy := (((corridor a T q y).mem_finsetCells_iff u).mp h) 1
      refine piece_subset_cells a T q y 1 ?_
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      by_cases hb : T.upper 0 ≤ q 0
      · simp only [corridor, if_pos hb, rectangle, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
        fin_cases j
        · change min (T.lower 0) (q 0) ≤ u 0 ∧ u 0 < max (T.upper 0) (q 0 + a)
          have hl := min_le_left (T.lower 0) (q 0)
          have hh := le_max_right (T.upper 0) (q 0 + a)
          omega
        · exact hy
      · simp only [corridor, if_neg hb, rectangle, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
        fin_cases j
        · change min (T.lower 0) (q 0) ≤ u 0 ∧ u 0 < max (T.upper 0) (q 0 + a)
          have hl := min_le_right (T.lower 0) (q 0)
          have hh := le_max_left (T.upper 0) (q 0 + a)
          omega
        · exact hy
  · intro hu
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
    fin_cases k
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hk)
    · have hx := (((piece a T q y 1).mem_finsetCells_iff u).mp hk) 0
      have hy := (((piece a T q y 1).mem_finsetCells_iff u).mp hk) 1
      change min (T.lower 0) (q 0) ≤ u 0 ∧ u 0 < max (T.upper 0) (q 0 + a) at hx
      change y ≤ u 1 ∧ u 1 < y + a at hy
      by_cases hb : T.upper 0 ≤ q 0
      · rw [min_eq_left (hTX.trans hb), max_eq_right (by omega)] at hx
        by_cases hs : u 0 < T.upper 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hSource u ⟨hx.1, hs⟩ hy))
        by_cases hc : u 0 < q 0
        · exact Finset.mem_union_right _ (hCorr u (by simpa only [if_pos hb] using (show T.upper 0 ≤ u 0 ∧ u 0 < q 0 by omega)) hy)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hTarget u ⟨by omega, hx.2⟩ hy))
      · have hr : q 0 + (a : ℤ) ≤ T.lower 0 := hX.resolve_left hb
        rw [min_eq_right (by omega), max_eq_left (hr.trans hTX)] at hx
        by_cases hs : u 0 < q 0 + a
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hTarget u ⟨hx.1, hs⟩ hy))
        by_cases hc : u 0 < T.lower 0
        · exact Finset.mem_union_right _ (hCorr u (by simpa only [if_neg hb] using (show q 0 + a ≤ u 0 ∧ u 0 < T.lower 0 by omega)) hy)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hSource u ⟨by omega, hx.2⟩ hy))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hk)

theorem primitive_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    Finset.univ.biUnion (fun i => (primitive a T q y i).finsetCells) = cells a T q y := by
  have hSource (u : Site 2) : (∃ k, u ∈ (sourcePart a T y k).finsetCells) ↔ u ∈ (sourceLeg a T y).finsetCells := by
    rw [← sourcePart_cover a T y (hT 1)]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  have hTarget (u : Site 2) : (∃ k, u ∈ (targetPart a q y k).finsetCells) ↔
      u ∈ (CombPlacement.branch a (q 0) (q 1) y).finsetCells := by
    rw [← targetPart_cover a q y]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [← bridge_legs_corridor_cover a T q y (hT 0) hX]
  ext u
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    cases i with
    | inl i => exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hSource u).mp ⟨i, hi⟩))
    | inr i =>
      cases i with
      | inl i => exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hTarget u).mp ⟨i, hi⟩))
      | inr i => exact Finset.mem_union_right _ hi
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, hi⟩ := (hSource u).mpr h
        exact Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, hi⟩
      · obtain ⟨i, hi⟩ := (hTarget u).mpr h
        exact Finset.mem_biUnion.mpr ⟨.inr (.inl i), Finset.mem_univ _, hi⟩
    · exact Finset.mem_biUnion.mpr ⟨.inr (.inr ()), Finset.mem_univ _, h⟩









theorem live_card_le (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : (live a T q y).card ≤ 7 := by
  have hh := Finset.card_le_univ (live a T q y)
  simpa only [Index, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using hh

theorem live_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    (live a T q y).biUnion (fun i => (primitive a T q y i).finsetCells) = cells a T q y := by
  rw [← primitive_cover a T q y hT hX]
  ext u
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    refine Finset.mem_biUnion.mpr ⟨i, (mem_live _ _ _ _ _).mpr ?_, hi⟩
    intro j
    have hh := (((primitive a T q y i).mem_finsetCells_iff u).mp hi) j
    exact hh.1.trans_lt hh.2



end ContinuousRectangleTilings.TerminalEscapePartition

end

/-!
# A disjoint common comb for actual long private columns

The common spine avoids every private footprint in its y coordinate.
Each straight branch excludes both the footprint and the spine band.
Thus the whole spine is retained as one box, with no cut through a room.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.PrivateColumnComb

open SparseDetours TerminalEscapes TerminalEscapePartition





































theorem cells_fat {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (hH : a ≤ length)
    (hNormal : ∀ i, start i ≤ level ∧ level + (length : ℤ) ≤ start i + height i)
    (hWidth : (a : ℤ) ≤ right - left)
    (hY : ∀ i, q i 1 + (a : ℤ) + a ≤ s ∨ s + (a : ℤ) + a ≤ q i 1) :
    ∀ i j, (a : ℤ) ≤ (cell a q start height level length left right s i).upper j -
      (cell a q start height level length left right s i).lower j := by
  intro i j
  cases i with
  | inl i =>
    refine Fin.cases ?_ (fun j => ?_) j
    · change (a : ℤ) ≤ start i + (height i : ℤ) - start i
      have hh := Int.ofNat_le.mpr hH
      have hn := hNormal i
      omega
    · change (a : ℤ) ≤ q i j + a - q i j
      omega
  | inr i =>
    cases i with
    | inl i =>
      refine Fin.cases ?_ (fun j => ?_) j
      · change (a : ℤ) ≤ level + (length : ℤ) - level
        have hh := Int.ofNat_le.mpr hH
        omega
      · change (a : ℤ) ≤ (stem a (q i) s).upper j - (stem a (q i) s).lower j
        fin_cases j
        · by_cases hb : q i 1 + a ≤ s
          · simp only [stem, if_pos hb]
            change (a : ℤ) ≤ q i 0 + a - q i 0
            omega
          · simp only [stem, if_neg hb]
            change (a : ℤ) ≤ q i 0 + a - q i 0
            omega
        · by_cases hb : q i 1 + a ≤ s
          · simp only [stem, if_pos hb]
            change (a : ℤ) ≤ s - (q i 1 + a)
            rcases hY i with h | h <;> omega
          · simp only [stem, if_neg hb]
            change (a : ℤ) ≤ q i 1 - (s + a)
            rcases hY i with h | h <;> omega
    | inr i =>
      refine Fin.cases ?_ (fun j => ?_) j
      · change (a : ℤ) ≤ level + (length : ℤ) - level
        have hh := Int.ofNat_le.mpr hH
        omega
      · fin_cases j
        · exact hWidth
        · change (a : ℤ) ≤ s + a - s
          omega





end ContinuousRectangleTilings.PrivateColumnComb

end

/-!
# The disjoint collective physical wrapper

Local escapes retain their terminal cells and omit their private Q cell.
The omitted cell is contained in the actual long normal column. One whole
common spine and its straight branches join all those columns.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes TerminalEscapePartition SparseDetours









theorem columnHeight_cast {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) :
    (columnHeight start height level length i : ℤ) =
      columnFinish start height level length i - columnStart start level i := by
  apply Int.toNat_of_nonneg
  have hLow := min_le_left (start i) level
  have hHigh := le_max_left (start i + height i) (level + length)
  dsimp [columnFinish, columnStart]
  omega

theorem column_contains_native {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) :
    columnStart start level i ≤ start i ∧ start i + (height i : ℤ) ≤
      columnStart start level i + columnHeight start height level length i := by
  rw [columnHeight_cast]
  exact ⟨min_le_left _ _, by have hh := le_max_left (start i + height i) (level + length); dsimp [columnFinish]; omega⟩

theorem column_contains_common {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) :
    columnStart start level i ≤ level ∧ level + (length : ℤ) ≤
      columnStart start level i + columnHeight start height level length i := by
  rw [columnHeight_cast]
  exact ⟨min_le_right _ _, by have hh := le_max_right (start i + height i) (level + length); dsimp [columnFinish]; omega⟩















theorem index_card_le {κ : Type} [Fintype κ] (a : ℕ) (ha : 0 < a)
    (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y : κ → ℤ) :
    Fintype.card (Index a T q y) ≤ 8 * Fintype.card κ + 1 := by
  classical
  have hErase (i : κ) : ((live a (T i) (q i) (y i)).erase qIndex).card ≤ 6 := by
    have hQ : qIndex ∈ live a (T i) (q i) (y i) := by
      apply (mem_live _ _ _ _ _).mpr
      intro j
      rw [show primitive a (T i) (q i) (y i) qIndex = square a (q i) from primitive_target _ _ _ _]
      change q i j < q i j + (a : ℤ)
      have hh := Int.natCast_pos.mpr ha
      omega
    have hc := live_card_le a (T i) (q i) (y i)
    rw [Finset.card_erase_of_mem hQ]
    omega
  have hLocal : Fintype.card (LocalSlot a T q y) ≤ 6 * Fintype.card κ := by
    simp only [LocalSlot, Fintype.card_sigma, Fintype.card_coe]
    have hc := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset κ)) => hErase i)
    simpa [mul_comm] using hc
  simp only [Index, Fintype.card_sum, Fintype.card_unit]
  omega

theorem local_cell_subset {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (p : LocalSlot a T q y) :
    (cell a T q y start height level length left right s (.inl p)).finsetCells ⊆ localArena a T q y start height p.1 := by
  intro z hz
  change z ∈ (tailPrismBox (start p.1) (height p.1) (primitive a (T p.1) (q p.1) (y p.1) p.2.val)).finsetCells at hz
  rw [← tailPrismCells_box] at hz
  obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ z).mp hz
  apply (mem_tailPrismCells _ _ _ z).mpr
  refine ⟨hl, hu, ?_⟩
  rw [← primitive_cover a (T p.1) (q p.1) (y p.1) (hOrdered p.1) (hX p.1)]
  exact Finset.mem_biUnion.mpr ⟨p.2.val, Finset.mem_univ _, hp⟩

theorem native_q_subset_column {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (i : κ) :
    (tailPrismBox (start i) (height i) (square a (q i))).finsetCells ⊆
      (coreCell a q start height level length left right s (.inl i)).finsetCells := by
  intro z hz
  rw [← tailPrismCells_box] at hz
  obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ z).mp hz
  change z ∈ (tailPrismBox (columnStart start level i) (columnHeight start height level length i) (square a (q i))).finsetCells
  rw [← tailPrismCells_box]
  apply (mem_tailPrismCells _ _ _ z).mpr
  have hh := column_contains_native start height level length i
  exact ⟨hh.1.trans hl, hu.trans_le hh.2, hp⟩

theorem core_subset_arena {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ) :
    coreArena a q start height level length left right s ⊆ arena a T q y start height level length left right s := by
  intro z hz
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨.inr i, Finset.mem_univ _, hi⟩

theorem local_subset_arena {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0) (i : κ) :
    localArena a T q y start height i ⊆ arena a T q y start height level length left right s := by
  classical
  intro z hz
  obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ z).mp hz
  rw [← live_cover a (T i) (q i) (y i) (hOrdered i) (hX i)] at hp
  obtain ⟨p, hpL, hp⟩ := Finset.mem_biUnion.mp hp
  have hzp : z ∈ (tailPrismBox (start i) (height i) (primitive a (T i) (q i) (y i) p)).finsetCells := by
    rw [← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ z).mpr ⟨hl, hu, hp⟩
  by_cases he : p = qIndex
  · subst p
    rw [show primitive a (T i) (q i) (y i) qIndex = square a (q i) from primitive_target _ _ _ _] at hzp
    exact core_subset_arena a T q y start height level length left right s
      (Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, native_q_subset_column a q start height level length left right s i hzp⟩)
  · exact Finset.mem_biUnion.mpr ⟨.inl ⟨i, ⟨p, Finset.mem_erase.mpr ⟨he, hpL⟩⟩⟩, Finset.mem_univ _, hzp⟩

theorem arena_eq {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0) :
    arena a T q y start height level length left right s = coreArena a q start height level length left right s ∪
      Finset.univ.biUnion (localArena a T q y start height) := by
  ext z
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h
    cases p with
    | inl p => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
        local_cell_subset a T q y start height level length left right s hOrdered hX p hp⟩)
    | inr p => exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩)
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact core_subset_arena a T q y start height level length left right s h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      exact local_subset_arena a T q y start height level length left right s hOrdered hX i hi







end ContinuousRectangleTilings.PrivateWrapper

end

/-! Interior phased endpoints are actual cuts of the clipped regular grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_modEq_of_lt (start : ℤ) (N C k : ℕ) (hk : k < N / C) :
    regularIntervalCut start N C k ≡ start [ZMOD (C : ℤ)] := by
  rw [regularIntervalCut, if_pos hk]
  have hp : ((k * C : ℕ) : ℤ) ≡ 0 [ZMOD (C : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (dvd_mul_left C k))
  simpa only [add_zero] using (Int.ModEq.refl start).add hp

theorem regularIntervalCut_exists_of_phase (start x : ℤ) (N C : ℕ) (hC : 0 < C)
    (hPhase : x ≡ start [ZMOD (C : ℤ)]) (hLower : start ≤ x)
    (hUpper : x + (C : ℤ) ≤ start + N) :
    ∃ k ≤ N / C, x = regularIntervalCut start N C k := by
  have hPos : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hd : (C : ℤ) ∣ x - start := Int.modEq_zero_iff_dvd.mp
    (by simpa only [sub_self] using hPhase.sub (Int.ModEq.refl start))
  obtain ⟨q, hq⟩ := hd
  have hqNonneg : 0 ≤ q := by
    by_contra! hn
    have hm := mul_neg_of_pos_of_neg hPos hn
    omega
  have hqCast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hqNonneg
  have hMul : (q.toNat + 1) * C ≤ N := by
    apply Int.ofNat_le.mp
    push_cast
    rw [hqCast]
    nlinarith
  have hIndex : q.toNat < N / C := by
    have hh := (Nat.le_div_iff_mul_le hC).mpr hMul
    omega
  refine ⟨q.toNat, hIndex.le, ?_⟩
  rw [regularIntervalCut, if_pos hIndex]
  push_cast
  rw [hqCast, mul_comm]
  omega

theorem regularIntervalCut_window_endpoints (start x : ℤ) (N C : ℕ) (hC : 0 < C)
    (hPhase : x ≡ start [ZMOD (C : ℤ)]) (hLower : start ≤ x)
    (hUpper : x + 2 * (C : ℤ) ≤ start + N) :
    (∃ k ≤ N / C, x = regularIntervalCut start N C k) ∧
      ∃ k ≤ N / C, x + (C : ℤ) = regularIntervalCut start N C k := by
  have hPeriod : (C : ℤ) ≡ 0 [ZMOD (C : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hNextPhase : x + (C : ℤ) ≡ start [ZMOD (C : ℤ)] := by simpa only [add_zero] using hPhase.add hPeriod
  exact ⟨regularIntervalCut_exists_of_phase start x N C hC hPhase hLower (by omega),
    regularIntervalCut_exists_of_phase start (x + C) N C hC hNextPhase (by omega) (by omega)⟩

theorem HasRegularEndpoints.lower_modEq {d C : ℕ} {ambient source : HalfOpenLatticeBox d}
    (h : HasRegularEndpoints ambient C source) (hC : 0 < C)
    (hPositive : ∀ j, source.lower j < source.upper j) (j : Fin d) :
    source.lower j ≡ ambient.lower j [ZMOD (C : ℤ)] := by
  obtain ⟨l, hl, r, hr, hL, hU⟩ := h j
  have hLt : regularIntervalCut (ambient.lower j) (regularBoxWidth ambient j) C l <
      regularIntervalCut (ambient.lower j) (regularBoxWidth ambient j) C r := by rw [← hL, ← hU]; exact hPositive j
  have hlr : l < r := by
    by_contra! hn
    have hm := (regularIntervalCut_strictMonoOn (ambient.lower j) (regularBoxWidth ambient j) C hC).monotoneOn hr hl hn
    omega
  rw [hL]
  exact regularIntervalCut_modEq_of_lt _ _ _ _ (hlr.trans_le hr)

end ContinuousRectangleTilings

end

/-!
# Actual quantitative placement of the central marked wrapper

Columns are selected against the complete rod inventory. The common
movie interval is selected against native rooms and non-target rods;
only endpoints of long target-normal rods enter that search. The true
short-coordinate exclusions then certify every common stem and spine.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours PrivateColumnPlacement RodTerminalEscapes








theorem SelectedPlacement.sourceX {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY) :
    ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0 := by
  intro i
  have hc := h.native.terminalClear i (Finset.mem_univ _) i (Finset.mem_univ _) 0
  change q i 0 + (a : ℤ) + gap ≤ (T i).lower 0 ∨ (T i).upper 0 + (gap : ℤ) ≤ q i 0 at hc
  rcases hc with hc | hc
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)



end ContinuousRectangleTilings.PrivateWrapper

end

/-! Discover actual regular-grid labels for selected native columns and escape bands. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K mesh width gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : SelectedPlacement J T R normal own start height B lower upper phase N K mesh width mesh gap margin length q y level spineY)

include S

theorem SelectedPlacement.source_lower_phase
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i)) (i : κ) (j : Fin 2) :
    (T i).lower j ≡ B.lower j [ZMOD (mesh : ℤ)] := by
  apply (hRegular i).lower_modEq S.periodPositive
  intro k
  have hh := S.sourceFat i k
  have hp : (0 : ℤ) < mesh := Int.natCast_pos.mpr S.periodPositive
  omega

theorem SelectedPlacement.q_regular_cut_labels
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i)) (hMargin : mesh ≤ margin)
    (i : κ) (j : Fin 2) :
    (∃ k ≤ regularBoxWidth B j / mesh, q i j = regularIntervalCut (B.lower j) (regularBoxWidth B j) mesh k) ∧
      ∃ k ≤ regularBoxWidth B j / mesh, q i j + (mesh : ℤ) = regularIntervalCut (B.lower j) (regularBoxWidth B j) mesh k := by
  have hBounds := S.native.columns i (Finset.mem_univ _) j
  have hm : (mesh : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  have hB (k : Fin 2) : (mesh : ℤ) ≤ B.upper k - B.lower k := by
    have hh := S.columnRoom k
    have hn : (0 : ℤ) ≤ PrivateColumnPlacement.lookupWidth N (N + K) mesh width mesh gap := Int.natCast_nonneg _
    omega
  apply regularIntervalCut_window_endpoints (B.lower j) (q i j) (regularBoxWidth B j) mesh S.periodPositive
    (hBounds.2.2.2.trans (S.source_lower_phase hRegular i j))
  · omega
  · rw [regularBoxWidth_cast B mesh hB j]
    omega





end ContinuousRectangleTilings.PrivateWrapper

end

/-! Every actual native primitive has endpoints in the common regular grid. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings



theorem regularCutAt_min {d C : ℕ} {ambient : HalfOpenLatticeBox d} {j : Fin d} {x y : ℤ}
    (hx : RegularCutAt ambient C j x) (hy : RegularCutAt ambient C j y) : RegularCutAt ambient C j (min x y) := by
  rcases le_total x y with hh | hh
  · simpa only [min_eq_left hh] using hx
  · simpa only [min_eq_right hh] using hy

theorem regularCutAt_max {d C : ℕ} {ambient : HalfOpenLatticeBox d} {j : Fin d} {x y : ℤ}
    (hx : RegularCutAt ambient C j x) (hy : RegularCutAt ambient C j y) : RegularCutAt ambient C j (max x y) := by
  rcases le_total x y with hh | hh
  · simpa only [max_eq_right hh] using hy
  · simpa only [max_eq_left hh] using hx

theorem HasRegularEndpoints.of_cutAt {d C : ℕ} {ambient box : HalfOpenLatticeBox d}
    (hLower : ∀ j, RegularCutAt ambient C j (box.lower j))
    (hUpper : ∀ j, RegularCutAt ambient C j (box.upper j)) : HasRegularEndpoints ambient C box := by
  intro j
  obtain ⟨l, hl, hL⟩ := hLower j
  obtain ⟨r, hr, hU⟩ := hUpper j
  exact ⟨l, hl, r, hr, hL, hU⟩

theorem TerminalEscapePartition.primitive_regularEndpoints
    {ambient T : HalfOpenLatticeBox 2} {C a : ℕ} {q : Site 2} {y : ℤ}
    (hT : HasRegularEndpoints ambient C T)
    (hQ : ∀ j, RegularCutAt ambient C j (q j) ∧ RegularCutAt ambient C j (q j + (a : ℤ)))
    (hY : RegularCutAt ambient C 1 y ∧ RegularCutAt ambient C 1 (y + (a : ℤ)))
    (index : TerminalEscapePartition.Index) :
    HasRegularEndpoints ambient C (TerminalEscapePartition.primitive a T q y index) := by
  have hTL (j) : RegularCutAt ambient C j (T.lower j) := by obtain ⟨l, hl, _, _, hL, _⟩ := hT j; exact ⟨l, hl, hL⟩
  have hTU (j) : RegularCutAt ambient C j (T.upper j) := by obtain ⟨_, _, r, hr, _, hU⟩ := hT j; exact ⟨r, hr, hU⟩
  have hQL (j) := (hQ j).1
  have hQU (j) := (hQ j).2
  obtain ⟨hYL, hYU⟩ := hY
  have hMaxQA : RegularCutAt ambient C 1 (max (q 1) y + (a : ℤ)) := by
    rw [← max_add_add_right]
    exact regularCutAt_max (hQU 1) hYU
  apply HasRegularEndpoints.of_cutAt
  all_goals
    intro j
    cases index with
    | inl k =>
      fin_cases k <;> fin_cases j <;>
        dsimp only [TerminalEscapePartition.primitive, TerminalEscapePartition.sourcePart,
          TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle] <;>
        aesop (add safe apply [regularCutAt_min, regularCutAt_max])
    | inr rest =>
      cases rest with
      | inl k =>
        fin_cases k <;> fin_cases j <;>
          dsimp only [TerminalEscapePartition.primitive, TerminalEscapePartition.targetPart,
            TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle] <;>
          aesop (add safe apply [regularCutAt_min, regularCutAt_max])
      | inr z =>
        fin_cases j <;>
          simp only [TerminalEscapePartition.primitive, Sum.elim_inr, TerminalEscapePartition.corridor]
        all_goals
          split_ifs <;> dsimp only [TerminalEscapePartition.rectangle] <;>
            aesop (add safe apply [regularCutAt_min, regularCutAt_max])



end ContinuousRectangleTilings

end

/-! Disjoint cells and exact marked-port residuals of selected wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours RodTerminalEscapes

theorem localArena_mem_piece {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ) (i : κ) {u : Site 3}
    (hu : u ∈ localArena a T q y start height i) :
    ∃ k : Fin 3, u ∈ (tailPrismBox (start i) (height i) (piece a (T i) (q i) (y i) k)).finsetCells := by
  have hn := (mem_tailPrismCells _ _ _ u).mp hu
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn.2.2
  refine ⟨k, ?_⟩
  rw [← tailPrismCells_box]
  exact (mem_tailPrismCells _ _ _ u).mpr ⟨hn.1, hn.2.1, hk⟩

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}

theorem SelectedPlacement.local_disjoint
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY) :
    Pairwise fun i k => Disjoint (localArena a T q y start height i) (localArena a T q y start height k) := by
  intro i k hik
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨s, hs⟩ := localArena_mem_piece a T q y start height i hu
  obtain ⟨t, ht⟩ := localArena_mem_piece a T q y start height k hv
  exact Finset.disjoint_left.mp
    ((h.native.localPair i (Finset.mem_univ _) k (Finset.mem_univ _) hik s t).disjoint_finsetCells
      (Int.natCast_nonneg gap)) hs ht







end ContinuousRectangleTilings.PrivateWrapper

end

/-!
# Finite own-hole families in selected native receiver rooms

The marked own obstacle can be a cap or finger. It need not be the hole
itself, nor injectively assigned to native rooms. The literal holes are
an independent finite family contained in each native room.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours RodTerminalEscapes

theorem nativeRoom_subset_localArena {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ) (i : κ) :
    (tailPrismBox (start i) (height i) (T i)).finsetCells ⊆ localArena a T q y start height i := by
  intro u hu
  rw [← tailPrismCells_box] at hu
  have hn := (mem_tailPrismCells _ _ _ u).mp hu
  apply (mem_tailPrismCells _ _ _ u).mpr
  exact ⟨hn.1, hn.2.1, piece_subset_cells a (T i) (q i) (y i) 0 (source_mem a (T i) (y i) hn.2.2)⟩

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}







theorem SelectedPlacement.port_families_pairwise_disjoint
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (port : κ → Finset (Site 3))
    (hPort : ∀ i, port i ⊆ (tailPrismBox (start i) (height i) (T i)).finsetCells) :
    Pairwise fun i k => Disjoint (port i) (port k) := by
  intro i k hik
  exact (h.local_disjoint hik).mono
    ((hPort i).trans (nativeRoom_subset_localArena a T q y start height i))
    ((hPort k).trans (nativeRoom_subset_localArena a T q y start height k))

end ContinuousRectangleTilings.PrivateWrapper

end

/-! Discover all movie-slice paths and uniform counts from selected placements. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours RodTerminalEscapes PrivateColumnPlacement





variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}

theorem SelectedPlacement.radiusNat_cast
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY) :
    (selectedRadiusNat N K M width a gap margin : ℤ) = radius N K M width a gap margin := by
  have hc : ((reach N M a a gap).toNat : ℤ) = reach N M a a gap :=
    Int.toNat_of_nonneg (reach_nonneg _ _ _ _ _ h.periodPositive)
  simp only [selectedRadiusNat, Nat.cast_add, hc, radius]

theorem SelectedPlacement.hull_width_bound
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY) :
    ∀ i j, (hull a (T i) (q i) (y i)).upper j - (hull a (T i) (q i) (y i)).lower j ≤
      (selectedHullBound N K M width a gap margin : ℤ) := by
  intro i j
  have hr := hull_local_bound a (T i) (q i) (y i)
    ((lookupWidth N (N + K) M width a gap : ℤ) + margin) (reach N M a a gap)
    (by positivity) (reach_nonneg _ _ _ _ _ h.periodPositive) (h.sourceFat i)
    (fun k => (h.native.columns i (Finset.mem_univ _) k).2.2.1)
    (h.native.escape.near i (Finset.mem_univ _)) j
  have hw := h.sourceWidth i j
  have hc := h.radiusNat_cast
  have hb : (selectedHullBound N K M width a gap margin : ℤ) =
      (width : ℤ) + a + 2 * radius N K M width a gap margin := by
    change (width : ℤ) + a + 2 * (selectedRadiusNat N K M width a gap margin : ℤ) = _
    rw [hc]
  rw [hb]
  dsimp [radius] at *
  omega





end ContinuousRectangleTilings.PrivateWrapper

end

/-! Read physical movie columns along the normal of a central phase strip. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



theorem mem_phaseNormalClip {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (a b : ℤ) (u : Site d) :
    u ∈ (phaseNormalClip B i a b).finsetCells ↔
      u ∈ B.finsetCells ∧ a ≤ u i ∧ u i < b := by
  have hB : u ∈ B.finsetCells ↔ B.lower i ≤ u i ∧ u i < B.upper i ∧
      ∀ j ≠ i, B.lower j ≤ u j ∧ u j < B.upper j := by
    simpa only [HalfOpenLatticeBox.axisSlab_eq_self] using B.mem_axisSlab_finsetCells i (B.lower i) (B.upper i) u
  rw [phaseNormalClip, B.mem_axisSlab_finsetCells, hB]
  constructor
  · rintro ⟨hl, hr, hBase⟩
    exact ⟨⟨(le_max_right _ _).trans hl, hr.trans_le (min_le_right _ _), hBase⟩,
      (le_max_left _ _).trans hl, hr.trans_le (min_le_left _ _)⟩
  · rintro ⟨⟨hl, hr, hBase⟩, ha, hb⟩
    exact ⟨max_le ha hl, lt_min hb hr, hBase⟩





end ContinuousRectangleTilings

end

/-! The actual selected middle wrapper is neutral, including whole cap fingers. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

private theorem whole_min_phase (M : ℕ) (x y phase : ℤ)
    (hx : x ≡ phase [ZMOD (M : ℤ)]) (hy : y ≡ phase [ZMOD (M : ℤ)]) :
    min x y ≡ phase [ZMOD (M : ℤ)] := by
  rcases le_total x y with h | h
  · simpa only [min_eq_left h] using hx
  · simpa only [min_eq_right h] using hy

private theorem whole_max_phase (M : ℕ) (x y phase : ℤ)
    (hx : x ≡ phase [ZMOD (M : ℤ)]) (hy : y ≡ phase [ZMOD (M : ℤ)]) :
    max x y ≡ phase [ZMOD (M : ℤ)] := by
  rcases le_total x y with h | h
  · simpa only [max_eq_right h] using hy
  · simpa only [max_eq_left h] using hx

theorem PrivateWrapper.cell_clipped_normal_phases {κ : Type} [Fintype κ]
    (M a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ)
    (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right spineY lo hi phase : ℤ)
    (hSource : ∀ i, max lo (start i) ≡ phase [ZMOD (M : ℤ)] ∧
      min hi (start i + (height i : ℤ)) ≡ phase [ZMOD (M : ℤ)])
    (hLevel : lo ≤ level) (hFinish : level + (length : ℤ) ≤ hi)
    (hPhase : level ≡ phase [ZMOD (M : ℤ)])
    (hEndPhase : level + (length : ℤ) ≡ phase [ZMOD (M : ℤ)]) :
    ∀ v, max lo ((PrivateWrapper.cell a T q y start height level length left right spineY v).lower 0)
        ≡ phase [ZMOD (M : ℤ)] ∧
      min hi ((PrivateWrapper.cell a T q y start height level length left right spineY v).upper 0)
        ≡ phase [ZMOD (M : ℤ)] := by
  intro v
  cases v with
  | inl p => exact hSource p.1
  | inr v =>
    cases v with
    | inl i =>
      have he : PrivateWrapper.columnStart start level i +
          (PrivateWrapper.columnHeight start height level length i : ℤ) =
          max (start i + (height i : ℤ)) (level + (length : ℤ)) := by
        rw [PrivateWrapper.columnHeight_cast]
        dsimp [PrivateWrapper.columnFinish]
        omega
      change max lo (min (start i) level) ≡ phase [ZMOD (M : ℤ)] ∧
        min hi (PrivateWrapper.columnStart start level i +
          (PrivateWrapper.columnHeight start height level length i : ℤ)) ≡ phase [ZMOD (M : ℤ)]
      rw [he, max_min_distrib_left, max_eq_right hLevel, min_max_distrib_left, min_eq_right hFinish]
      exact ⟨whole_min_phase _ _ _ _ (hSource i).1 hPhase,
        whole_max_phase _ _ _ _ (hSource i).2 hEndPhase⟩
    | inr v =>
      cases v <;>
        change max lo level ≡ phase [ZMOD (M : ℤ)] ∧
          min hi (level + (length : ℤ)) ≡ phase [ZMOD (M : ℤ)] <;>
        simpa only [max_eq_right hLevel, min_eq_right hFinish] using And.intro hPhase hEndPhase

open SparseDetours TerminalEscapes TerminalEscapePartition



end ContinuousRectangleTilings

end

/-! The actual native primitive catalogue and receiver cubes avoid every nonowner stream. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings





theorem TerminalEscapePartition.primitive_coarse_bounds
    (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (index : TerminalEscapePartition.Index) :
    ∃ k : Fin 3, ∀ j, (TerminalEscapes.piece a T q y k).lower j ≤
      (TerminalEscapePartition.primitive a T q y index).lower j ∧
      (TerminalEscapePartition.primitive a T q y index).upper j ≤ (TerminalEscapes.piece a T q y k).upper j := by
  have hMinT := min_le_left (T.lower 1) y
  have hMaxT := le_max_left (T.upper 1) (y + (a : ℤ))
  have hMinQ := min_le_left (q 1) y
  have hMaxQ := le_max_left (q 1) y
  have hMinX := min_le_left (T.lower 0) (q 0)
  have hMinX' := min_le_right (T.lower 0) (q 0)
  have hMaxX := le_max_left (T.upper 0) (q 0 + (a : ℤ))
  have hMaxX' := le_max_right (T.upper 0) (q 0 + (a : ℤ))
  have hT0 := hT 0
  have hT1 := hT 1
  cases index with
  | inl k =>
    refine ⟨0, ?_⟩
    intro j
    fin_cases k <;> fin_cases j <;>
      dsimp [primitive, sourcePart, verticalPart, rectangle, TerminalEscapes.piece, TerminalEscapes.sourceLeg] <;>
      omega
  | inr index =>
    cases index with
    | inl k =>
      refine ⟨2, ?_⟩
      intro j
      fin_cases k <;> fin_cases j <;>
        dsimp [primitive, targetPart, verticalPart, rectangle, TerminalEscapes.piece, CombPlacement.branch] <;>
        (try simp only [← max_add_add_right]) <;> omega
    | inr z =>
      refine ⟨1, ?_⟩
      intro j
      fin_cases j <;>
        dsimp [primitive, corridor, rectangle, TerminalEscapes.piece, TerminalEscapes.bridge] <;>
        split_ifs <;> dsimp only [rectangle, Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega





end ContinuousRectangleTilings

end

/-! The rounded rods use the same fixed cut sets as the endpoint-window charts. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem wallTrimmedGridCuts_mem_of_interior (lo hi phase z : ℤ) (mesh : ℕ)
    (hPhase : z ≡ phase [ZMOD (mesh : ℤ)]) (hl : (mesh : ℤ) ≤ z - lo) (hu : (mesh : ℤ) ≤ hi - z) :
    z ∈ wallTrimmedGridCuts lo hi phase mesh := by
  classical
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ?_))
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hPhase⟩



end ContinuousRectangleTilings

/-! Every lateral endpoint of the actual collector belongs to the same
regular grid, including a nondivisible final ambient cell. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings





theorem PrivateColumnComb.stem_regularEndpoints {B : HalfOpenLatticeBox 2} {C a : ℕ} {q : Site 2} {s : ℤ}
    (hQ : ∀ j, RegularCutAt B C j (q j) ∧ RegularCutAt B C j (q j + (a : ℤ)))
    (hS : RegularCutAt B C 1 s ∧ RegularCutAt B C 1 (s + (a : ℤ))) :
    HasRegularEndpoints B C (PrivateColumnComb.stem a q s) := by
  apply HasRegularEndpoints.of_cutAt
  all_goals
    intro j
    unfold PrivateColumnComb.stem
    split_ifs <;> fin_cases j <;> simp only [TerminalEscapePartition.rectangle]
  all_goals first | exact (hQ 0).1 | exact (hQ 0).2 | exact (hQ 1).1 | exact (hQ 1).2 | exact hS.1 | exact hS.2

theorem PrivateColumnComb.spine_regularEndpoints {B : HalfOpenLatticeBox 2} {C a : ℕ} {left right s : ℤ}
    (hL : RegularCutAt B C 0 left) (hR : RegularCutAt B C 0 right)
    (hS : RegularCutAt B C 1 s ∧ RegularCutAt B C 1 (s + (a : ℤ))) :
    HasRegularEndpoints B C (PrivateColumnComb.spine a left right s) := by
  apply HasRegularEndpoints.of_cutAt
  all_goals
    intro j
    fin_cases j <;> simp only [PrivateColumnComb.spine, TerminalEscapePartition.rectangle]
  · exact hL
  · exact hS.1
  · exact hR
  · exact hS.2

theorem PrivateWrapper.cell_transverse_regularEndpoints {κ : Type} [Fintype κ]
    {B : HalfOpenLatticeBox 2} {C a : ℕ} (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right spineY : ℤ)
    (hT : ∀ i, HasRegularEndpoints B C (T i))
    (hQ : ∀ i j, RegularCutAt B C j (q i j) ∧ RegularCutAt B C j (q i j + (a : ℤ)))
    (hY : ∀ i, RegularCutAt B C 1 (y i) ∧ RegularCutAt B C 1 (y i + (a : ℤ)))
    (hL : RegularCutAt B C 0 left) (hR : RegularCutAt B C 0 right)
    (hS : RegularCutAt B C 1 spineY ∧ RegularCutAt B C 1 (spineY + (a : ℤ))) :
    ∀ v, HasRegularEndpoints B C (RodPrivateColumns.transverse
      (PrivateWrapper.cell a T q y start height level length left right spineY v)) := by
  intro v
  cases v with
  | inl p => exact TerminalEscapePartition.primitive_regularEndpoints (hT p.1) (hQ p.1) (hY p.1) p.2.val
  | inr v =>
    cases v with
    | inl i =>
      apply HasRegularEndpoints.of_cutAt
      · intro j
        exact (hQ i j).1
      · intro j
        exact (hQ i j).2
    | inr v =>
      cases v with
      | inl i => exact PrivateColumnComb.stem_regularEndpoints (hQ i) hS
      | inr u => exact PrivateColumnComb.spine_regularEndpoints hL hR hS

end ContinuousRectangleTilings

end

/-! The unchanged actual output of a cap/native producer is a legal old
inventory in a one-sided collar starting at the producer's literal face. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings







theorem ExteriorReceiver.sourceCollar_normal_geometry
    {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (height : ℕ) :
    (R.upper 0 ≤ X.sourceCollarStart height ∨ X.sourceCollarStart height + (height : ℤ) ≤ R.lower 0) ∧
    (if X.reflected then X.sourceCollarStart height + (height : ℤ) = R.lower 0
      else X.sourceCollarStart height = R.upper 0) := by
  cases hr : X.reflected <;> simp [ExteriorReceiver.sourceCollarStart, hr]

theorem ExteriorReceiver.sourceCollar_normal_phases
    {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (height period : ℕ) (phase : ℤ)
    (hPeriod : period ∣ height)
    (hFace : (if X.reflected then R.lower 0 else R.upper 0) ≡ phase [ZMOD (period : ℤ)]) :
    X.sourceCollarStart height ≡ phase [ZMOD (period : ℤ)] ∧
      X.sourceCollarStart height + (height : ℤ) ≡ phase [ZMOD (period : ℤ)] := by
  have hZero : (height : ℤ) ≡ 0 [ZMOD (period : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hPeriod)
  cases hr : X.reflected <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at hFace <;>
    simp only [ExteriorReceiver.sourceCollarStart, hr, Bool.false_eq_true, if_false, if_true]
  · exact ⟨hFace, by simpa only [add_zero] using hFace.add hZero⟩
  · exact ⟨by simpa only [sub_zero] using hFace.sub hZero,
      by simpa only [sub_add_cancel] using hFace⟩

end ContinuousRectangleTilings

end

/-! Independently selected left and right regular-grid spine endpoints.
The actual final residue cell is retained in the grid definition, while
both chosen endpoints have the requested positive outer margin. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_regularSpineEnds (start : ℤ) (N C margin a : ℕ)
    (hC : 0 < C) (hMargin : 0 < margin) (hRoom : 2 * margin + 4 * C + a ≤ N) :
    ∃ left right : ℕ, left ≤ N / C ∧ right ≤ N / C ∧
      start + (margin : ℤ) ≤ regularIntervalCut start N C left ∧
      regularIntervalCut start N C left ≤ start + (margin : ℤ) + 2 * (C : ℤ) ∧
      start + (N : ℤ) - margin - 2 * (C : ℤ) ≤ regularIntervalCut start N C right ∧
      regularIntervalCut start N C right ≤ start + (N : ℤ) - margin ∧
      (a : ℤ) ≤ regularIntervalCut start N C right - regularIntervalCut start N C left ∧
      (∀ k ≤ N / C, start + (margin : ℤ) ≤ regularIntervalCut start N C k →
        regularIntervalCut start N C left ≤ regularIntervalCut start N C k) ∧
      (∀ k ≤ N / C, regularIntervalCut start N C k ≤ start + (N : ℤ) - margin →
        regularIntervalCut start N C k ≤ regularIntervalCut start N C right) := by
  have hN : C ≤ N := by omega
  have hRoomInt : 2 * (margin : ℤ) + 4 * (C : ℤ) + a ≤ N := by exact_mod_cast hRoom
  have hCInt : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hMarginInt : (0 : ℤ) < margin := Int.natCast_pos.mpr hMargin
  let cut := regularIntervalCut start N C
  have hs := regularIntervalCut_strictMonoOn start N C hC
  obtain ⟨l, hl, _⟩ := existsUnique_regularIntervalCell start N C hC hN (start + (margin : ℤ))
    ⟨by omega, by omega⟩
  obtain ⟨r, hr, _⟩ := existsUnique_regularIntervalCell start N C hC hN (start + (N : ℤ) - margin)
    ⟨by omega, by omega⟩
  have hwL := (regularIntervalCut_width start N C l.val hC l.isLt).2
  have hwR := (regularIntervalCut_width start N C r.val hC r.isLt).2
  have hRight : ∀ k ≤ N / C, cut k ≤ start + (N : ℤ) - margin → cut k ≤ cut r.val := by
    intro k hk hku
    by_cases hkr : k ≤ r.val
    · exact hs.monotoneOn hk r.isLt.le hkr
    · have hh : cut (r.val + 1) ≤ cut k :=
        hs.monotoneOn (show r.val + 1 ≤ N / C by omega) hk (by omega)
      have hu := hr.2
      exact (not_lt_of_ge (hh.trans hku) hu).elim
  have hRightLow : start + (N : ℤ) - margin - 2 * (C : ℤ) ≤ cut r.val := by
    change regularIntervalCut start N C r.val ≤ start + (N : ℤ) - margin ∧
      start + (N : ℤ) - margin < regularIntervalCut start N C (r.val + 1) at hr
    dsimp only [cut]
    omega
  by_cases he : start + (margin : ℤ) = cut l.val
  · refine ⟨l.val, r.val, l.isLt.le, r.isLt.le, he.le, ?_, hRightLow, hr.1, ?_, ?_, hRight⟩
    · dsimp only [cut] at he
      omega
    · change (a : ℤ) ≤ cut r.val - cut l.val
      omega
    · intro k hk hku
      exact he.ge.trans hku
  · have hLeft : ∀ k ≤ N / C, start + (margin : ℤ) ≤ cut k → cut (l.val + 1) ≤ cut k := by
      intro k hk hku
      by_cases hlk : l.val + 1 ≤ k
      · exact hs.monotoneOn (show l.val + 1 ≤ N / C by omega) hk hlk
      · have hh : cut k ≤ cut l.val := hs.monotoneOn hk l.isLt.le (by omega)
        have hlo := hl.1
        change cut l.val ≤ start + (margin : ℤ) at hlo
        exact (he (le_antisymm (hku.trans hh) hlo)).elim
    have hLeftHigh : cut (l.val + 1) ≤ start + (margin : ℤ) + 2 * (C : ℤ) := by
      have hlo := hl.1
      dsimp only [cut]
      omega
    refine ⟨l.val + 1, r.val, l.isLt, r.isLt.le, hl.2.le, hLeftHigh, hRightLow, hr.1, ?_, hLeft, hRight⟩
    change (a : ℤ) ≤ cut r.val - cut (l.val + 1)
    omega

end ContinuousRectangleTilings

end

/-! Moving only the two spine ends inward retains every source, column
and stem and inherits every old carrier avoidance from literal inclusion. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

theorem arena_edges_mono {κ : Type} [Fintype κ]
    (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ)
    (spineY left right innerLeft innerRight : ℤ)
    (hLeft : left ≤ innerLeft) (hRight : innerRight ≤ right) :
    arena a T q y start height level length innerLeft innerRight spineY ⊆
      arena a T q y start height level length left right spineY := by
  classical
  intro u hu
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
  refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, ?_⟩
  cases v with
  | inl p => exact hv
  | inr v =>
    cases v with
    | inl i => exact hv
    | inr v =>
      cases v with
      | inl i => exact hv
      | inr p =>
        rw [HalfOpenLatticeBox.mem_finsetCells_iff] at hv ⊢
        intro j
        have hh := hv j
        fin_cases j
        · exact hh
        · change innerLeft ≤ u 1 ∧ u 1 < innerRight at hh
          change left ≤ u 1 ∧ u 1 < right
          omega
        · exact hh

end ContinuousRectangleTilings.PrivateWrapper

end

/-!
# Global medium separation of actual packet-owner fragments

Different requests use the proved sparse private palette geometry; boxes
of one request use its retained internal lane guard. Clipping to any owner
preserves the same literal `SeparatedBy G` certificate.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem HalfOpenLatticeBox.SeparatedBy.weaken_gap {d : ℕ} {B C : HalfOpenLatticeBox d}
    {large small : ℤ} (h : B.SeparatedBy C large) (hg : small ≤ large) : B.SeparatedBy C small := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inl (by omega)⟩
  · exact ⟨i, Or.inr (by omega)⟩







end ContinuousRectangleTilings

end

/-! All literal normal slices remain connected and nonempty after adding
fixed cap ribs from the selected registry. An own rib may touch its source
at the producer face; the half-open normal intervals prevent overlap. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem projected_separation_of_common_normal (A B : HalfOpenLatticeBox 3) (gap z : ℤ)
    (hGap : 0 ≤ gap) (hA : A.lower 0 ≤ z ∧ z < A.upper 0)
    (hB : B.lower 0 ≤ z ∧ z < B.upper 0) (hSep : A.SeparatedBy B gap) :
    (RodPrivateColumns.transverse A).SeparatedBy (RodPrivateColumns.transverse B) gap := by
  obtain ⟨j, hj⟩ := hSep
  refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
  intro hn
  rcases hn with hn | hn <;> omega

theorem collar_avoids_separated_box_slice (R F : HalfOpenLatticeBox 3) (gap z : ℤ)
    (hGap : 1 ≤ gap) (hR : R.lower 0 ≤ z ∧ z < R.upper 0) (hSep : F.SeparatedBy R gap) :
    Disjoint (TerminalEscapes.columnCollarOuter (RodPrivateColumns.transverse R)).cells
      {p | liftSite z p ∈ F.finsetCells} := by
  apply Set.disjoint_left.mpr
  intro p hp hf
  have hNormal : F.lower 0 ≤ z ∧ z < F.upper 0 := by
    simpa only [liftSite, Fin.cons_zero] using ((F.mem_finsetCells_iff _).mp hf) 0
  have hProj := projected_separation_of_common_normal F R gap z (by omega) hNormal hR hSep
  obtain ⟨j, hj⟩ := hProj.weaken_gap hGap
  have hReverse : (RodPrivateColumns.transverse R).SeparatedBy (RodPrivateColumns.transverse F) 1 :=
    ⟨j, hj.elim Or.inr Or.inl⟩
  apply Set.disjoint_left.mp (TerminalEscapes.column_collar_avoids _ _ hReverse) hp
  intro k
  simpa only [RodPrivateColumns.transverse, liftSite, Fin.cons_succ] using ((F.mem_finsetCells_iff _).mp hf) k.succ



namespace PrivateWrapper

theorem SelectedPlacement.registered_rib_collar_avoids_slice {κ ι : Type} [Fintype κ]
    {J I : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (hGap : 1 ≤ gap) (hIJ : I ⊆ J)
    (hOwn : ∀ i r, r ∈ I → r = own i →
      (R r).upper 0 ≤ start i ∨ start i + (height i : ℤ) ≤ (R r).lower 0)
    (z : ℤ) (r : ι) (hr : r ∈ I) (hActive : (R r).lower 0 ≤ z ∧ z < (R r).upper 0) :
    Disjoint (TerminalEscapes.columnCollarOuter (RodPrivateColumns.transverse (R r))).cells
      {p | liftSite z p ∈ arena a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY} := by
  classical
  have hGapInt : (1 : ℤ) ≤ gap := Int.ofNat_le.mpr hGap
  apply Set.disjoint_left.mpr
  intro p hp hu
  rw [arena_eq a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY
    (fun i j => (S.sourceInside i j).2.1) S.sourceX] at hu
  rcases Finset.mem_union.mp hu with hCore | hNative
  · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hCore
    have hSep : (coreCell a q start height level length (leftEdge B margin) (rightEdge B margin) spineY v).SeparatedBy (R r) gap := by
      cases v with
      | inl i => exact S.native.columnRod i (Finset.mem_univ _) r (hIJ hr) _ _
      | inr v =>
        cases v with
        | inl i => exact S.stemsProtected i r (hIJ hr)
        | inr u => exact S.spineProtected r (hIJ hr)
    exact Set.disjoint_left.mp (collar_avoids_separated_box_slice _ _ gap z hGapInt hActive hSep) hp hv
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hNative
    by_cases he : r = own i
    · have hNorm := ((mem_tailPrismCells _ _ _ (liftSite z p)).mp hi)
      have hl : start i ≤ z := hNorm.1
      have hh : z < start i + (height i : ℤ) := hNorm.2.1
      rcases hOwn i r hr he with hs | hs <;> omega
    · obtain ⟨k, hk⟩ := localArena_mem_piece a T q y start height i hi
      have hSep := S.native.localProtected i (Finset.mem_univ _) r (hIJ hr) he k
      exact Set.disjoint_left.mp (collar_avoids_separated_box_slice _ _ gap z hGapInt hActive hSep) hp hk



end PrivateWrapper
end ContinuousRectangleTilings

end

/-! A regular native construction can use a box inside the actual
phase chart. Its two edges and all coarser interior cuts belong to
the same wall-trimmed cut set. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_wallTrimmedAlignedCore {d : ℕ} (A : HalfOpenLatticeBox d) (phase : Site d)
    (mesh coarse : ℕ) (hMesh : 0 < mesh)
    (hRoom : ∀ j, ((coarse + 4 * mesh : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    ∃ B : HalfOpenLatticeBox d, B.IsNestedIn A ∧
      (∀ j, (coarse : ℤ) ≤ B.upper j - B.lower j) ∧
      (∀ j, (mesh : ℤ) ≤ B.lower j - A.lower j ∧ (mesh : ℤ) ≤ A.upper j - B.upper j) ∧
      (∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) ∧
      (∀ j, B.lower j - A.lower j < (2 * mesh : ℕ) ∧ A.upper j - B.upper j < (2 * mesh : ℕ)) := by
  have interval (j : Fin d) : ∃ lo hi : ℤ,
      lo ≡ phase j [ZMOD (mesh : ℤ)] ∧ hi ≡ phase j [ZMOD (mesh : ℤ)] ∧
      A.lower j + (mesh : ℤ) ≤ lo ∧ lo < A.lower j + (mesh : ℤ) + (mesh : ℤ) ∧
      A.upper j - (mesh : ℤ) - (mesh : ℤ) < hi ∧ hi ≤ A.upper j - (mesh : ℤ) := by
    let x := A.lower j + (mesh : ℤ)
    let y := A.upper j - (mesh : ℤ)
    obtain ⟨hi, lo, hHi, hLo, h₁, h₂, h₃, h₄⟩ := exists_phasePadding_endpoints mesh hMesh (phase j) y x 0
    simp only [Nat.cast_zero, sub_zero, add_zero] at h₁ h₂ h₃ h₄
    exact ⟨lo, hi, hLo, hHi, h₃, h₄, h₁, h₂⟩
  choose lo hi hlo hhi hla hlb hua hub using interval
  let B : HalfOpenLatticeBox d := ⟨lo, hi⟩
  have hm := Int.natCast_pos.mpr hMesh
  have hc : (0 : ℤ) ≤ coarse := Int.natCast_nonneg _
  have hSize (j : Fin d) : (coarse : ℤ) ≤ hi j - lo j := by
    have h := hRoom j
    push_cast at h
    have hL := hlb j
    have hU := hua j
    omega
  refine ⟨B, ?_, hSize, ?_, fun j => ⟨hlo j, hhi j⟩, ?_⟩
  · intro j
    change A.lower j ≤ lo j ∧ lo j ≤ hi j ∧ hi j ≤ A.upper j
    have h₁ := hla j
    have h₂ := hub j
    have h₃ := hSize j
    omega
  · intro j
    change (mesh : ℤ) ≤ lo j - A.lower j ∧ (mesh : ℤ) ≤ A.upper j - hi j
    have h₁ := hla j
    have h₂ := hub j
    omega
  · intro j
    change lo j - A.lower j < ((2 * mesh : ℕ) : ℤ) ∧ A.upper j - hi j < ((2 * mesh : ℕ) : ℤ)
    push_cast
    have h₁ := hlb j
    have h₂ := hua j
    omega



end ContinuousRectangleTilings

end

/-! Coalesce the near-wall intervals using existing fine phase cuts. Every
uncovered cap corner then has an entire fine-grid interval inside the
aligned inner base in each lateral coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem mem_insetPhaseCapCuts_of_wall_or_margin (A B : HalfOpenLatticeBox 2)
    (phase : Site 2) (mesh : ℕ) (j : Fin 2) (q : ℤ)
    (hNearL : B.lower j - A.lower j < ((2 * mesh : ℕ) : ℤ))
    (hNearU : A.upper j - B.upper j < ((2 * mesh : ℕ) : ℤ))
    (hGrid : q ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh)
    (hClear : q = A.lower j ∨ q = A.upper j ∨
      A.lower j + ((3 * mesh : ℕ) : ℤ) ≤ q ∧ q + ((3 * mesh : ℕ) : ℤ) ≤ A.upper j) :
    q ∈ insetPhaseCapCuts A B phase mesh j := by
  refine Finset.mem_filter.mpr ⟨hGrid, hClear.imp_right (Or.imp_right ?_)⟩
  intro h
  push_cast at h hNearL hNearU
  exact ⟨by omega, by omega⟩









end ContinuousRectangleTilings

end

/-! The corner escape is a literal four-cell chain. The narrow initial
column ends before the band, and the turn omits both its wall-strip overlap
and its final wide room. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours



attribute [local simp] cons3_one cons3_two







theorem capEscapeChainCell_fat (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide fat : ℕ) (reflected lowerWall : Bool)
    (hHeight : fat ≤ height) (hWide : fat ≤ wide)
    (hC : ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j)
    (hColumn : if reflected then z + (height : ℤ) + fat ≤ cut else cut + (fat : ℤ) ≤ z)
    (hTurn : if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1 else q 1 + (wide : ℤ) + fat ≤ C.lower 1) :
    ∀ i j, (fat : ℤ) ≤ (capEscapeChainCell C q cut z height wide reflected lowerWall i).upper j -
      (capEscapeChainCell C q cut z height wide reflected lowerWall i).lower j := by
  have hH : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hHeight
  have hW : (fat : ℤ) ≤ wide := Int.ofNat_le.mpr hWide
  intro i j
  fin_cases i
  · refine Fin.cases ?_ (fun k => ?_) j
    · cases reflected <;>
        simp [capEscapeChainCell, capEscapeInitialColumn] at hColumn ⊢ <;> omega
    · exact hC k
  · refine Fin.cases ?_ (fun k => ?_) j
    · simpa [capEscapeChainCell, tailPrismBox] using hH
    · fin_cases k
      · change (fat : ℤ) ≤ max (C.upper 0) (q 0 + wide) - min (C.lower 0) (q 0)
        have hmax := le_max_right (C.upper 0) (q 0 + (wide : ℤ))
        have hmin := min_le_right (C.lower 0) (q 0)
        omega
      · exact hC 1
  · refine Fin.cases ?_ (fun k => ?_) j
    · simpa [capEscapeChainCell, tailPrismBox] using hH
    · fin_cases k
      · simpa [capEscapeChainCell, capEscapeTrimmedTurn, tailPrismBox] using hW
      · cases lowerWall <;>
          simp [capEscapeChainCell, capEscapeTrimmedTurn, tailPrismBox] at hTurn ⊢ <;> omega
  · refine Fin.cases ?_ (fun _ => ?_) j
    · simpa [capEscapeChainCell, tailPrismBox] using hH
    · simpa [capEscapeChainCell, tailPrismBox, square] using hW




end ContinuousRectangleTilings

end

/-! Exact cap/body/outgoing-layer separation for the actual four cells.
All claims use their literal normal endpoints, including both orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capEscapeChainCell_normal_bounds (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide : ℕ) (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    ∀ v, (if upper then z else cut) ≤ (capEscapeChainCell C q cut z height wide upper lowerWall v).lower 0 ∧
      (capEscapeChainCell C q cut z height wide upper lowerWall v).upper 0 ≤
        (if upper then cut else z + (height : ℤ)) := by
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  intro v
  fin_cases v <;> cases upper <;>
    simp [capEscapeChainCell, capEscapeInitialColumn, tailPrismBox] at hDirection ⊢ <;> omega







end ContinuousRectangleTilings

end

/-! Extend only the final receiver in the outgoing normal direction.
Its short sides and the other three cells are unchanged. The resulting
producer seed clears every earlier piece of its own relay by a late gap. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours



attribute [local simp] lead_cons3_one lead_cons3_two




theorem capEscapeLeadCell_fat (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead fat : ℕ) (upper lowerWall : Bool)
    (hHeight : fat ≤ height) (hWide : fat ≤ wide)
    (hC : ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j)
    (hColumn : if upper then z + (height : ℤ) + fat ≤ cut else cut + (fat : ℤ) ≤ z)
    (hTurn : if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1 else q 1 + (wide : ℤ) + fat ≤ C.lower 1) :
    ∀ v j, (fat : ℤ) ≤ (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).upper j -
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).lower j := by
  intro v j
  by_cases hv : v = 3
  · subst v
    simp only [capEscapeLeadCell]
    refine Fin.cases ?_ (fun k => ?_) j
    · have hh : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hHeight
      have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
      cases upper <;> simp [capEscapeLeadTail, tailPrismBox, Nat.cast_add] <;> omega
    · simpa [capEscapeLeadTail, tailPrismBox, square] using Int.ofNat_le.mpr hWide
  · simpa only [capEscapeLeadCell, if_neg hv] using
      capEscapeChainCell_fat C q cut z height wide fat upper lowerWall hHeight hWide hC hColumn hTurn v j



end ContinuousRectangleTilings

end

/-! Use the original two phase slices, with no extra source when a slice
has zero depth. The two actual corner catalogues remain distinct. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem phaseCapSide_box_eq_slab (A : HalfOpenLatticeBox 3) (lo hi : ℤ)
    (hLo : A.lower 0 ≤ lo) (hHi : hi ≤ A.upper 0) (upper : Bool) :
    inwardCapPrism (phaseCapSideCut lo hi upper) (phaseCapSideDepth A lo hi upper) (!upper) (tailLatticeBox A) =
      if upper then A.axisSlab 0 hi (A.upper 0) else A.axisSlab 0 (A.lower 0) lo := by
  have hL := Int.toNat_of_nonneg (sub_nonneg.mpr hLo)
  have hU := Int.toNat_of_nonneg (sub_nonneg.mpr hHi)
  cases upper
  · simp only [phaseCapSideCut, phaseCapSideDepth, inwardCapPrism, Bool.false_eq_true,
      Bool.not_false, if_false, if_true, tailPrismBox_tailLatticeBox, hL]
    congr 1 <;> omega
  · simp only [phaseCapSideCut, phaseCapSideDepth, inwardCapPrism, Bool.false_eq_true,
      Bool.not_true, if_false, if_true, tailPrismBox_tailLatticeBox, hU]
    congr 1 <;> omega





end ContinuousRectangleTilings

end

/-! Place both inward cap bands near their own literal cuts. The entire
turn, lead and outgoing collar fit before the opposite band. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_bilateralCapBandIntervals (M : ℕ+) (lo hi : ℤ)
    (columnMin bandBudget middleGap : ℕ) (hPhase : hi ≡ lo [ZMOD (M : ℤ)])
    (hRoom : ((2 * ((M : ℕ) * (columnMin + bandBudget)) + middleGap : ℕ) : ℤ) ≤ hi - lo) :
    ∃ L U : EventInterval,
      lo + (columnMin : ℤ) ≤ L.lower ∧ L.lower ≡ lo [ZMOD (M : ℤ)] ∧
      U.upper + (columnMin : ℤ) ≤ hi ∧ U.lower ≡ hi [ZMOD (M : ℤ)] ∧
      (bandBudget : ℤ) ≤ L.upper - L.lower ∧ (bandBudget : ℤ) ≤ U.upper - U.lower ∧
      L.upper + (middleGap : ℤ) ≤ U.lower ∧
      L.upper - lo = ((M : ℕ) * (columnMin + bandBudget) : ℕ) ∧
      hi - U.lower = ((M : ℕ) * (columnMin + bandBudget) : ℕ) := by
  let c := ((M : ℕ) * columnMin : ℕ)
  let b := ((M : ℕ) * bandBudget : ℕ)
  have hc : columnMin ≤ c := Nat.le_mul_of_pos_left _ M.pos
  have hb : bandBudget ≤ b := Nat.le_mul_of_pos_left _ M.pos
  have hcZ : (columnMin : ℤ) ≤ c := Int.ofNat_le.mpr hc
  have hbZ : (bandBudget : ℤ) ≤ b := Int.ofNat_le.mpr hb
  have hcz : (c : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _))
  have hbz : (b : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _))
  let L : EventInterval := ⟨lo + (c : ℤ), lo + (c : ℤ) + b, by omega⟩
  let U : EventInterval := ⟨hi - (c : ℤ) - b, hi - (c : ℤ), by omega⟩
  have hSplit : ((M : ℕ) * (columnMin + bandBudget) : ℕ) = c + b := Nat.mul_add _ _ _
  rw [hSplit] at hRoom ⊢
  push_cast at hRoom ⊢
  refine ⟨L, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [L]
    omega
  · simpa only [L, add_zero] using (Int.ModEq.refl lo).add hcz
  · dsimp [U]
    omega
  · simpa only [U, sub_zero] using ((Int.ModEq.refl hi).sub hcz).sub hbz
  · dsimp [L]
    omega
  · dsimp [U]
    omega
  · dsimp [L, U]
    omega
  · dsimp [L]
    omega
  · dsimp [U]
    omega

end ContinuousRectangleTilings

end

/-! Select both literal cap catalogues and all their phased producers
from the common early constants and one actual pair of inward bands. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours

theorem TwoAxisCondition.exists_realizedBilateralInsetCapRelays_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K depth meshMin columnMin fat clear : ℕ,
      0 < depth ∧ 0 < meshMin ∧ 0 < columnMin ∧ 0 < fat ∧ 0 < clear ∧
    ∀ {ι ν : Type} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
      (J : Finset ν) (F : ν → HalfOpenLatticeBox 3) (own : ν → Fin 3)
      (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2)
      (phase : Site 2) (mesh : ℕ+) (rodBound N height wide lead outputHeight earlyGap lateGap geometryGap margin middleGap : ℕ)
      (lo hi : ℤ),
    let U := tailLatticeBox A
    let total := height + lead + outputHeight
    let allowance := (J.card + 1) * ((total + rodBound + 2 * geometryGap + 1) * (M : ℕ))
    let cornerReach := reach N mesh rodBound wide geometryGap +
      ((2 * (mesh : ℕ) + 3 * (mesh : ℕ) + wide + margin : ℕ) : ℤ) + 3 * (mesh : ℤ) + wide
    let depthAt := phaseCapSideDepth A lo hi
    let cutAt := phaseCapSideCut lo hi
    let cap := fun b => inwardCapPrism (cutAt b) (depthAt b) (!b) U
    (∀ b : Bool, depthAt b = 0 ∨ depth ≤ depthAt b) → meshMin ≤ (mesh : ℕ) → (M : ℕ) ∣ (mesh : ℕ) →
    (∀ j, (mesh : ℤ) ≤ B.lower j - U.lower j ∧ (mesh : ℤ) ≤ U.upper j - B.upper j) →
    (∀ j, B.lower j - U.lower j < ((2 * (mesh : ℕ) : ℕ) : ℤ) ∧
      U.upper j - B.upper j < ((2 * (mesh : ℕ) : ℕ) : ℤ)) →
    (∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
    (∀ j, ((2 * (mesh : ℕ) : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ b : Bool, ∀ i ∈ I, ((R i).upper 0 ≤ (cap b).lower 0 ∨ (cap b).upper 0 ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ (cap b).lower 0 ∧ (cap b).upper 0 ≤ (R i).upper 0) →
    (∀ b : Bool, ∀ i ∈ I, (R i).lower 0 ≤ (cap b).lower 0 → (cap b).upper 0 ≤ (R i).upper 0 →
      ∀ j, (tailLatticeBox (R i)).lower j ∈ insetPhaseCapCuts U B phase mesh j ∧
        (tailLatticeBox (R i)).upper j ∈ insetPhaseCapCuts U B phase mesh j) →
    (∀ r ∈ J, (F r).lower 0 ≤ (F r).upper 0) →
    (∀ r ∈ J, ∀ j ≠ own r, (F r).upper j - (F r).lower j ≤ (rodBound : ℤ)) →
    (∀ r ∈ J, ∀ j ≠ own r, A.lower j + ((3 * (mesh : ℕ) + earlyGap : ℕ) : ℤ) ≤ (F r).lower j ∧
      (F r).upper j + ((3 * (mesh : ℕ) + earlyGap : ℕ) : ℤ) ≤ A.upper j) →
    J.card ≤ N → (M : ℕ) ∣ height → (M : ℕ) ∣ lead → (M : ℕ) ∣ outputHeight →
    (mesh : ℕ) ∣ wide → (mesh : ℕ) ∣ margin →
    clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ outputHeight →
    max fat (a * (M : ℕ) + lateGap) ≤ height →
    max fat (projectedOutletWindowWidth M a K lateGap) ≤ wide →
    (∀ j, 2 * reach N mesh rodBound wide geometryGap + (wide : ℤ) + 2 * (margin : ℤ) ≤ B.upper j - B.lower j) →
    earlyGap ≤ geometryGap → 3 * (mesh : ℕ) + fat ≤ margin →
    hi ≡ lo [ZMOD (M : ℤ)] →
    ((2 * ((M : ℕ) * (columnMin + allowance)) + middleGap : ℕ) : ℤ) ≤ hi - lo →
    ∃ L V : EventInterval,
      lo ≤ L.lower ∧ L.upper + (middleGap : ℤ) ≤ V.lower ∧ V.upper ≤ hi ∧
      L.upper - lo = ((M : ℕ) * (columnMin + allowance) : ℕ) ∧
      hi - V.lower = ((M : ℕ) * (columnMin + allowance) : ℕ) ∧
      ∀ upper : Bool,
        let cut := cutAt upper
        let capHeight := depthAt upper
        let start := if upper then V.lower else L.lower
        let finish := if upper then V.upper else L.upper
        ∃ S : InsetLiteralCapPartition P U B I R phase mesh cut capHeight upper,
          ∀ C : ↥S.corners, ∃ (band : ℤ) (q : Site 2),
            let z := capEscapeTurnStart band lead outputHeight upper
            let lowerWall := decide (C.val.lower 1 = A.lower 2)
            let cell := capEscapeLeadCell C.val q cut z height wide lead upper lowerWall
            let body := Finset.univ.biUnion (fun v => (cell v).finsetCells)
            let envelope := capEscapeEnvelope C.val q wide
            start ≤ band ∧ band + (total : ℤ) ≤ finish ∧
            (∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) ∧
            (if lowerWall then C.val.upper 1 + (fat : ℤ) ≤ q 1
              else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.val.lower 1) ∧
            (square wide q).IsNestedIn B ∧ NearSameCapCorner U C.val envelope cornerReach ∧
            (∀ v, (tailLatticeBox (cell v)).IsNestedIn envelope) ∧
            (tailLatticeBox ((cell 3).farLayerBox 0 upper outputHeight)).IsNestedIn envelope ∧
            (∀ v j, (cell v).lower j.succ ∈ wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh ∧
              (cell v).upper j.succ ∈ wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh) ∧
            (∀ v, (cell v).lower 0 ≡ cut [ZMOD (M : ℤ)] ∧ (cell v).upper 0 ≡ cut [ZMOD (M : ℤ)]) ∧
            finiteRegionCharge P body = 0 ∧
            (∀ r ∈ J, (cell 0).SeparatedBy (F r) (earlyGap : ℤ) ∧ (cell 1).SeparatedBy (F r) (earlyGap : ℤ) ∧
              (cell 2).SeparatedBy (F r) (geometryGap : ℤ) ∧ (cell 3).SeparatedBy (F r) (geometryGap : ℤ) ∧
              ((cell 3).farLayerBox 0 upper outputHeight).SeparatedBy (F r) (geometryGap : ℤ)) ∧
            ∃ X : ExteriorReceiver P M a K lateGap (cell 3),
              X.source = cell 3 ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = outputHeight ∧
              (∀ j : Fin 2, (cell 3).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
                X.frame.frame.box.upper j.succ ≤ (cell 3).upper j.succ) ∧
              FiniteRegionTiling P (((inwardCapPrism cut capHeight (!upper) C.val).finsetCells ∪ body) ∪ X.output) ∧
              finiteRegionCharge P X.output = -finiteRegionCharge P (inwardCapPrism cut capHeight (!upper) C.val).finsetCells := by
  obtain ⟨D, hD, fill⟩ := hP.exists_realizedInsetCapGridRelays_three
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, ?_⟩
  intro a ha haM
  obtain ⟨K, depth, meshMin, columnMin, fat, clear, hDepth, hMeshMin, hColumnMin, hFat, hClear, fill⟩ :=
    fill a ha haM
  refine ⟨K, depth, meshMin, columnMin, fat, clear, hDepth, hMeshMin, hColumnMin, hFat, hClear, ?_⟩
  intro ι ν I R J F own A B phase mesh rodBound N height wide lead outputHeight earlyGap lateGap geometryGap
    margin middleGap lo hi U total allowance cornerReach depthAt cutAt cap
    hCap hMesh hMmesh hInset hNear hPhase hSpan hRShape hReserve hOrder hRod hGuard hCount hHeight hLead hOutput
    hWideDiv hMarginDiv hClearLate hOut hH hWide hBRoom hEarly hMargin hCuts hRoom
  obtain ⟨L, V, hL, hLPhase, hV, hVPhase, hLRoom, hVRoom, hGap, hLReach, hVReach⟩ :=
    exists_bilateralCapBandIntervals M lo hi columnMin allowance middleGap hCuts hRoom
  have hC : (0 : ℤ) ≤ columnMin := Int.natCast_nonneg _
  refine ⟨L, V, by omega, hGap, by omega, hLReach, hVReach, ?_⟩
  intro upper cut capHeight start finish
  have hs : start ≡ cut [ZMOD (M : ℤ)] := by
    cases upper
    · exact hLPhase
    · exact hVPhase
  have hc : if upper then finish + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ start := by
    cases upper
    · exact hL
    · exact hV
  have hb : (allowance : ℤ) ≤ finish - start := by
    cases upper
    · exact hLRoom
    · exact hVRoom
  exact fill I R J F own A B phase mesh rodBound N height wide lead outputHeight earlyGap lateGap geometryGap margin
    cut start finish capHeight upper (hCap upper) hMesh hMmesh hInset hNear hPhase hSpan (hRShape upper) (hReserve upper)
    hOrder hRod hGuard hCount hHeight hLead hOutput hWideDiv hMarginDiv hClearLate hOut hH hWide hBRoom
    hEarly hMargin hs hc hb

end ContinuousRectangleTilings

end

/-! Extend a private collector built on an aligned inner base to the
actual ambient lateral box, without aligning either physical wall. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}



theorem SelectedPlacement.all_slices_connected_outer_base_edges
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (A : HalfOpenLatticeBox 2) (hNest : B.IsNestedIn A)
    (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (left right : ℤ) (_hInLeft : leftEdge B margin ≤ left) (hInRight : right ≤ rightEdge B margin)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * RodTerminalEscapes.radius N K M width a gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 + 1 ≤ B.upper j - B.lower j) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY}) ∧
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY}).Nonempty := by
  have hBasePos (j : Fin 2) : B.lower j < B.upper j := by
    have hh := hBackboneRoom j
    have hr := reach_nonneg (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 (by decide)
    omega
  have hColumns (i : κ) : B.lower 0 < q i 0 := by
    have hh := S.native.columns i (Finset.mem_univ _) 0
    have hm := Int.natCast_pos.mpr hMargin
    omega
  obtain ⟨p, hp, hFace, hFree⟩ := exists_boundary_backbone a N (selectedHullBound N K M width a gap margin)
    B T q y start height level length left right spineY S.nativeCount
    (by dsimp [selectedHullBound]; omega) (fun i => S.hull_width_bound i 1)
    (fun i j => (S.sourceInside i j).2.1) S.sourceX (hBasePos 0) hColumns hLeft (hBackboneRoom 1)
  have hL : B.lower 0 ≤ left := hLeft.le
  have hR : right ≤ B.upper 0 := by have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _; dsimp [rightEdge] at hInRight; omega
  intro z
  exact ambient_exterior_connected_of_core A B _ hNest hBasePos hInset
    (S.arena_slice_inside_base left right hL hR z)
    (S.all_slices_connected_edges left right hSpan hLeft hWidth ha hMargin hGap hLateral z)
    p ⟨hp, hFree z⟩ hFace

end ContinuousRectangleTilings.PrivateWrapper

end

/-! Literal box collars clipped at ambient walls. Two nonspanning
coordinates suffice, including simultaneous contacts at corners. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes





theorem clippedBoxCollar_nested {d : ℕ} (B R : HalfOpenLatticeBox d) (h : R.IsNestedIn B) :
    R.IsNestedIn (clippedBoxCollarOuter B R) ∧ (clippedBoxCollarOuter B R).IsNestedIn B := by
  have hL (j) : (clippedBoxCollarOuter B R).lower j ≤ R.lower j := max_le (h j).1 (by omega)
  have hU (j) : R.upper j ≤ (clippedBoxCollarOuter B R).upper j := le_min (h j).2.2 (by omega)
  exact ⟨fun j => ⟨hL j, (h j).2.1, hU j⟩,
    fun j => ⟨le_max_left _ _, (hL j).trans ((h j).2.1.trans (hU j)), min_le_left _ _⟩⟩

theorem clippedBoxCollar_nonempty {d : ℕ} (B R : HalfOpenLatticeBox d) (hNest : R.IsNestedIn B)
    (hPos : ∀ j, R.lower j < R.upper j) (hGap : TwoNonspanningCoordinates B R) :
    ((clippedBoxCollarOuter B R).cells \ R.cells).Nonempty := by
  obtain ⟨j, _, _, hJ, _⟩ := hGap
  have hN := (clippedBoxCollar_nested B R hNest).1
  rcases hJ with hJ | hJ
  · let u := Function.update R.lower j ((clippedBoxCollarOuter B R).lower j)
    have hLow : (clippedBoxCollarOuter B R).lower j < R.lower j := max_lt hJ (by omega)
    refine ⟨u, ?_, ?_⟩
    · intro k
      by_cases hk : k = j
      · subst k
        simp only [u, Function.update_self]
        exact ⟨le_rfl, hLow.trans ((hPos j).trans_le (hN j).2.2)⟩
      · simp only [u, Function.update_of_ne hk]
        exact ⟨(hN k).1, (hPos k).trans_le (hN k).2.2⟩
    · intro hu
      have hh := (hu j).1
      simp only [u, Function.update_self] at hh
      omega
  · let u := Function.update R.lower j (R.upper j)
    have hUp : R.upper j < (clippedBoxCollarOuter B R).upper j := lt_min hJ (by omega)
    refine ⟨u, ?_, ?_⟩
    · intro k
      by_cases hk : k = j
      · subst k
        simp only [u, Function.update_self]
        exact ⟨(hN j).1.trans (hPos j).le, hUp⟩
      · simp only [u, Function.update_of_ne hk]
        exact ⟨(hN k).1, (hPos k).trans_le (hN k).2.2⟩
    · intro hu
      have hh := (hu j).2
      simp only [u, Function.update_self] at hh
      omega

theorem clippedBoxCollar_connected {d : ℕ} (B R : HalfOpenLatticeBox d) (hNest : R.IsNestedIn B)
    (hPos : ∀ j, R.lower j < R.upper j) (hGap : TwoNonspanningCoordinates B R) :
    RegionPathConnected LatticeUnitAdjacent ((clippedBoxCollarOuter B R).cells \ R.cells) := by
  obtain ⟨j, k, hjk, hJ, hK⟩ := hGap
  have gap (t : Fin d) (ht : B.lower t < R.lower t ∨ R.upper t < B.upper t) :
      ∃ side : Bool, (annularGridInterval (clippedBoxCollarOuter B R) R t (some side)).1 <
        (annularGridInterval (clippedBoxCollarOuter B R) R t (some side)).2 := by
    rcases ht with ht | ht
    · refine ⟨false, ?_⟩
      change max (B.lower t) (R.lower t - 1) < R.lower t
      exact max_lt ht (by omega)
    · refine ⟨true, ?_⟩
      change R.upper t < min (B.upper t) (R.upper t + 1)
      exact lt_min ht (by omega)
  obtain ⟨sj, hsJ⟩ := gap j hJ
  obtain ⟨sk, hsK⟩ := gap k hK
  intro u v hu hv
  have convert {p : Site d} (hp : p ∈ (clippedBoxCollarOuter B R).cells \ R.cells) :
      p ∈ (clippedBoxCollarOuter B R).finsetCells \ R.finsetCells :=
    Finset.mem_sdiff.mpr ⟨((clippedBoxCollarOuter B R).mem_finsetCells_iff _).mpr hp.1,
      fun h => hp.2 ((R.mem_finsetCells_iff _).mp h)⟩
  have hp := shell_unit_connected (clippedBoxCollarOuter B R) R (clippedBoxCollar_nested B R hNest).1
    hPos j k hjk sj sk hsJ hsK u v (convert hu) (convert hv)
  apply Relation.ReflTransGen.mono ?_ hp
  intro x z h
  have hx := Finset.mem_sdiff.mp h.1
  have hz := Finset.mem_sdiff.mp h.2.1
  exact ⟨⟨((clippedBoxCollarOuter B R).mem_finsetCells_iff _).mp hx.1,
      fun hr => hx.2 ((R.mem_finsetCells_iff _).mpr hr)⟩,
    ⟨((clippedBoxCollarOuter B R).mem_finsetCells_iff _).mp hz.1,
      fun hr => hz.2 ((R.mem_finsetCells_iff _).mpr hr)⟩, h.2.2⟩



end ContinuousRectangleTilings

end

/-! A common-phase collector can be built in an aligned inner base,
while its original producers keep contacts with the actual ambient walls.
All literal normal slices of their union have connected nonempty exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours

theorem SelectedPlacement.all_slices_with_registered_producers_outer_base_edges {κ ι : Type} [Fintype κ]
    {J I : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (A : HalfOpenLatticeBox 2) (hNest : B.IsNestedIn A)
    (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (left right : ℤ) (hInLeft : leftEdge B margin ≤ left) (hInRight : right ≤ rightEdge B margin)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * RodTerminalEscapes.radius N K M width a gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (hIJ : I ⊆ J)
    (hOwn : ∀ i r, r ∈ I → r = own i →
      (R r).upper 0 ≤ start i ∨ start i + (height i : ℤ) ≤ (R r).lower 0)
    (hProducerInside : ∀ r ∈ I, (RodPrivateColumns.transverse (R r)).IsNestedIn A)
    (hProducerPositive : ∀ r ∈ I, ∀ j : Fin 2, (R r).lower j.succ < (R r).upper j.succ)
    (hProducerNonspan : ∀ r ∈ I, ∀ j : Fin 2,
      A.lower j < (R r).lower j.succ ∨ (R r).upper j.succ < A.upper j)
    (hProducerPair : (I : Set ι).Pairwise fun r s => (R r).SeparatedBy (R s) 1) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion (fun r => (R r).finsetCells)}) ∧
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion (fun r => (R r).finsetCells)}).Nonempty := by
  classical
  have hGeometry := S.all_slices_connected_outer_base_edges A hNest hInset left right hInLeft hInRight
    hSpan hLeft hWidth ha hMargin hGap hLateral hBackboneRoom
  intro z
  let active := I.filter fun r => (R r).lower 0 ≤ z ∧ z < (R r).upper 0
  let Q := fun r => RodPrivateColumns.transverse (R r)
  let removed := {p | liftSite z p ∈ arena a T q y start height level length left right spineY}
  have hRead : {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion (fun r => (R r).finsetCells)} =
      removed ∪ {p | ∃ r ∈ active, p ∈ (Q r).cells} := by
    ext p
    constructor
    · intro h
      rcases Finset.mem_union.mp h with hh | hh
      · exact Or.inl hh
      · obtain ⟨r, hr, hp⟩ := Finset.mem_biUnion.mp hh
        obtain ⟨hl, hh, hq⟩ := (mem_liftSite_box _ _ _).mp hp
        exact Or.inr ⟨r, Finset.mem_filter.mpr ⟨hr, hl, hh⟩, hq⟩
    · rintro (hh | ⟨r, hr, hp⟩)
      · exact Finset.mem_union_left _ hh
      · obtain ⟨hr, hz⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, (mem_liftSite_box _ _ _).mpr ⟨hz.1, hz.2, hp⟩⟩)
  rw [hRead]
  apply remove_clipped_boxes_connected_nonempty A removed active Q (hGeometry z).1 (hGeometry z).2
  · intro r hr
    exact hProducerInside r (Finset.mem_filter.mp hr).1
  · intro r hr
    exact hProducerPositive r (Finset.mem_filter.mp hr).1
  · intro r hr
    exact ⟨0, 1, by decide, hProducerNonspan r (Finset.mem_filter.mp hr).1 0,
      hProducerNonspan r (Finset.mem_filter.mp hr).1 1⟩
  · intro r hr s hs hrs
    have hR := Finset.mem_filter.mp hr
    have hS := Finset.mem_filter.mp hs
    exact projected_separation_of_common_normal (R r) (R s) 1 z (by decide) hR.2 hS.2 (hProducerPair hR.1 hS.1 hrs)
  · intro r hr
    have hR := Finset.mem_filter.mp hr
    apply (S.registered_rib_collar_avoids_slice hGap hIJ hOwn z r hR.1 hR.2).mono
    · intro p hp j
      have hj := hp j
      change max (A.lower j) ((Q r).lower j - 1) ≤ p j ∧
        p j < min (A.upper j) ((Q r).upper j + 1) at hj
      exact ⟨(le_max_right _ _).trans hj.1, hj.2.trans_le (min_le_right _ _)⟩
    · intro p hp
      exact arena_edges_mono a T q y start height level length spineY (leftEdge B margin) (rightEdge B margin)
        left right hInLeft hInRight hp

end ContinuousRectangleTilings.PrivateWrapper

end

/-! Actual regular-grid spine ends preserve every already regular private
column, including grids whose last interval absorbs a nonzero remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_regularCollectorEndpoints (B : HalfOpenLatticeBox 2) (C margin a : ℕ)
    (hC : 0 < C) (hMargin : 0 < margin)
    (hRoom : ((2 * margin + 4 * C + a : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0) :
    ∃ l r : ℕ, l ≤ regularBoxWidth B 0 / C ∧ r ≤ regularBoxWidth B 0 / C ∧
      let left := regularIntervalCut (B.lower 0) (regularBoxWidth B 0) C l
      let right := regularIntervalCut (B.lower 0) (regularBoxWidth B 0) C r
      B.lower 0 + (margin : ℤ) ≤ left ∧ left ≤ B.lower 0 + (margin : ℤ) + 2 * (C : ℤ) ∧
      B.upper 0 - (margin : ℤ) - 2 * (C : ℤ) ≤ right ∧ right + (margin : ℤ) ≤ B.upper 0 ∧
      (a : ℤ) ≤ right - left ∧
      ∀ q : Site 2, HasRegularEndpoints B C (SparseDetours.square a q) →
      (B.lower 0 + (margin : ℤ) ≤ q 0 ∧ q 0 + (a : ℤ) + margin ≤ B.upper 0) →
      left ≤ q 0 ∧ q 0 + (a : ℤ) ≤ right := by
  have hNonneg : 0 ≤ B.upper 0 - B.lower 0 := (Int.natCast_nonneg _).trans hRoom
  have hCast : (regularBoxWidth B 0 : ℤ) = B.upper 0 - B.lower 0 := Int.toNat_of_nonneg hNonneg
  have hWidth : 2 * margin + 4 * C + a ≤ regularBoxWidth B 0 := by
    exact_mod_cast (hRoom.trans_eq hCast.symm)
  obtain ⟨l, r, hl, hr, hLeft, hLeftHigh, hRightLow, hRight, hFat, hKeepLeft, hKeepRight⟩ :=
    exists_regularSpineEnds (B.lower 0) (regularBoxWidth B 0) C margin a hC hMargin hWidth
  refine ⟨l, r, hl, hr, hLeft, hLeftHigh, ?_, ?_, hFat, ?_⟩
  · simpa only [hCast, add_sub_cancel] using hRightLow
  · rw [hCast] at hRight
    omega
  · intro q hGrid hBounds
    obtain ⟨lo, hlo, hi, hhi, hLo, hHi⟩ := hGrid 0
    change q 0 = regularIntervalCut (B.lower 0) (regularBoxWidth B 0) C lo at hLo
    change q 0 + (a : ℤ) = regularIntervalCut (B.lower 0) (regularBoxWidth B 0) C hi at hHi
    refine ⟨?_, ?_⟩
    · rw [hLo]
      exact hKeepLeft lo hlo (hLo ▸ hBounds.1)
    · rw [hHi]
      apply hKeepRight hi hhi
      rw [← hHi, hCast]
      omega

end ContinuousRectangleTilings

end

/-! A selected collector is on the target's fine regular grid when its
mesh is a multiple of that grid scale and its actual source rooms are on
the fine grid. The actual upper remainder strip is kept in all readbacks. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_multiple_window (start x : ℤ) (N C a : ℕ)
    (hC : 0 < C) (hA : C ∣ a) (hPhase : x ≡ start [ZMOD (C : ℤ)])
    (hLower : start ≤ x) (hUpper : x + (a : ℤ) + C ≤ start + N) :
    (∃ k ≤ N / C, x = regularIntervalCut start N C k) ∧
      ∃ k ≤ N / C, x + (a : ℤ) = regularIntervalCut start N C k := by
  have hZero : (a : ℤ) ≡ 0 [ZMOD (C : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hA)
  refine ⟨regularIntervalCut_exists_of_phase start x N C hC hPhase hLower (by omega), ?_⟩
  exact regularIntervalCut_exists_of_phase start (x + a) N C hC
    (by simpa only [add_zero] using hPhase.add hZero) (by omega) hUpper

theorem PrivateWrapper.SelectedPlacement.collector_transverse_regularEndpoints {κ ι : Type} [Fintype κ]
    {C mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
      N K mesh width mesh gap margin length q y level spineY)
    (hC : 0 < C) (hMesh : C ∣ mesh) (hMarginPeriod : C ∣ margin) (hMargin : C ≤ margin)
    (hT : ∀ i, HasRegularEndpoints B C (T i))
    (hUpper : ∀ i, y i + 2 * (mesh : ℤ) ≤ B.upper 1)
    (left right : ℤ) (hLeft : RegularCutAt B C 0 left) (hRight : RegularCutAt B C 0 right) :
    ∀ v, HasRegularEndpoints B C (RodPrivateColumns.transverse
      (PrivateWrapper.cell mesh T q y start height level length left right spineY v)) := by
  have hCM : C ≤ mesh := Nat.le_of_dvd S.periodPositive hMesh
  have hDiv : (C : ℤ) ∣ (mesh : ℤ) := Int.natCast_dvd_natCast.mpr hMesh
  have hCMInt : (C : ℤ) ≤ mesh := Int.ofNat_le.mpr hCM
  have hMarginInt : (C : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  have hB (j : Fin 2) : (C : ℤ) ≤ B.upper j - B.lower j := by
    have hh := S.columnRoom j
    have hn : (0 : ℤ) ≤ PrivateColumnPlacement.lookupWidth N (N + K) mesh width mesh gap := Int.natCast_nonneg _
    omega
  have hSourcePhase (i : κ) (j : Fin 2) : (T i).lower j ≡ B.lower j [ZMOD (C : ℤ)] := by
    apply (hT i).lower_modEq hC
    intro k
    have hh := S.sourceFat i k
    have hm := Int.natCast_pos.mpr S.periodPositive
    omega
  have hQ (i : κ) (j : Fin 2) : RegularCutAt B C j (q i j) ∧
      RegularCutAt B C j (q i j + (mesh : ℤ)) := by
    have hb := S.native.columns i (Finset.mem_univ _) j
    apply regularIntervalCut_multiple_window (B.lower j) (q i j) (regularBoxWidth B j) C mesh hC hMesh
      ((hb.2.2.2.of_dvd hDiv).trans (hSourcePhase i j))
    · omega
    · rw [regularBoxWidth_cast B C hB j]
      omega
  have hY (i : κ) : RegularCutAt B C 1 (y i) ∧ RegularCutAt B C 1 (y i + (mesh : ℤ)) := by
    have hl := (S.native.escape.inside i (Finset.mem_univ _) 1 1).1
    have hu := hUpper i
    apply regularIntervalCut_multiple_window (B.lower 1) (y i) (regularBoxWidth B 1) C mesh hC hMesh
      (((S.native.escape.phase i (Finset.mem_univ _)).of_dvd hDiv).trans (hSourcePhase i 1)) hl
    rw [regularBoxWidth_cast B C hB 1]
    omega
  have hMarginZero : (margin : ℤ) ≡ 0 [ZMOD (C : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hMarginPeriod)
  have hSpinePhase : spineY ≡ B.lower 1 [ZMOD (C : ℤ)] :=
    (S.spinePhase.of_dvd hDiv).trans (by simpa only [add_zero] using (Int.ModEq.refl (B.lower 1)).add hMarginZero)
  have hSpine : RegularCutAt B C 1 spineY ∧ RegularCutAt B C 1 (spineY + (mesh : ℤ)) := by
    have hl := S.spineLower
    have hu := S.spineUpper
    apply regularIntervalCut_multiple_window (B.lower 1) spineY (regularBoxWidth B 1) C mesh hC hMesh hSpinePhase
    · omega
    · rw [regularBoxWidth_cast B C hB 1]
      omega
  exact PrivateWrapper.cell_transverse_regularEndpoints T q y start height level length left right spineY
    hT hQ hY hLeft hRight hSpine

end ContinuousRectangleTilings

end

/-! Select the actual second collector from original producer windows.
Both spine ends, every primitive's regular endpoints, and all real-ambient
slice paths are constructed simultaneously. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition PrivateColumnPlacement RodTerminalEscapes

theorem exists_selectedHeterogeneousProducerOuterGeometry
    {P : Finset (Box 3)} {M a : ℕ}
    {κ ι : Type} [Fintype κ] {producerK producerGap : κ → ℕ}
    (J I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ → ι)
    (X : ∀ i, ExteriorReceiver P M a (producerK i) (producerGap i) (R (own i)))
    (window : κ → HalfOpenLatticeBox 2)
    (mesh : ℕ+) (frameBound rodBound height N K gap margin length : ℕ)
    (A B : HalfOpenLatticeBox 2) (lower upper phase : ℤ)
    (hBase : B.IsNestedIn A) (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (hAxis : ∀ i, (X i).axis = 0)
    (hWindowPositive : ∀ (i : κ) (j : Fin 2), (window i).lower j < (window i).upper j)
    (hFrameBound : ∀ (i : κ) (j : Fin 2),
      (window i).upper j - (window i).lower j ≤ (frameBound : ℤ))
    (hN : Fintype.card κ ≤ N) (hK : J.card ≤ K)
    (hLength : (mesh : ℕ) ∣ length) (hMargin : (mesh : ℕ) ≤ margin)
    (hMarginPeriod : (mesh : ℕ) ∣ margin) (hGap : 1 ≤ gap)
    (hSourceNormal : ∀ i, lower ≤ (X i).sourceCollarStart height ∧
      (X i).sourceCollarStart height + (height : ℤ) ≤ upper)
    (hWindowInside : ∀ i, (window i).IsNestedIn B)
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (rodBound : ℤ))
    (hColumnRoom : ∀ j, 2 * (lookupWidth N (N + K) mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap : ℤ) + mesh + 2 * margin ≤ B.upper j - B.lower j)
    (hEscapeRoom : 2 * reach N mesh mesh mesh gap + mesh ≤ B.upper 1 - B.lower 1)
    (hSpineRoom : 2 * PrivateSpinePlacement.searchRadius N K mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap + mesh + 2 * margin ≤ B.upper 1 - B.lower 1)
    (hFrameCarrier : ∀ i r, r ∈ J → r ≠ own i →
      (producerWindowSeed (X i) (window i)).SeparatedBy (R r)
        (RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
          gap + ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)))
    (hFramePair : Pairwise fun i k => (producerWindowSeed (X i) (window i)).SeparatedBy (producerWindowSeed (X k) (window k))
      (2 * RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
        gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)))
    (hMovieRoom : (PrivateCommonInterval.budget N K mesh length (height + rodBound) gap : ℤ) + mesh + 2 * margin ≤ upper - lower)
    (hEndRoom : ((2 * margin + 5 * (mesh : ℕ) : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0)
    (hLateral : ∀ j, ((frameBound + 4 * (mesh : ℕ) + rodBound : ℕ) : ℤ) +
      2 * RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1
      (PrivateWrapper.selectedHullBound N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (hIJ : I ⊆ J)
    (hProducerInside : ∀ r ∈ I, (RodPrivateColumns.transverse (R r)).IsNestedIn A)
    (hProducerPositive : ∀ r ∈ I, ∀ j : Fin 2, (R r).lower j.succ < (R r).upper j.succ)
    (hProducerNonspan : ∀ r ∈ I, ∀ j : Fin 2,
      A.lower j < (R r).lower j.succ ∨ (R r).upper j.succ < A.upper j)
    (hProducerPair : (I : Set ι).Pairwise fun r s => (R r).SeparatedBy (R s) 1) :
    ∃ T : κ → HalfOpenLatticeBox 2,
      (∀ i, HasRegularEndpoints B mesh (T i)) ∧
      (∀ i, (window i).IsNestedIn (T i)) ∧
      let start := fun i => (X i).sourceCollarStart height
    ∃ (q : κ → Site 2) (y : κ → ℤ) (level spineY left right : ℤ),
      PrivateWrapper.SelectedPlacement J T R normal own start (fun _ => height) B lower upper phase
        N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin length q y level spineY ∧
      (∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
        (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j -
          (primitive mesh (T i) (q i) (y i) v).lower j) ∧
      RegularCutAt B mesh 0 left ∧ RegularCutAt B mesh 0 right ∧
      PrivateWrapper.leftEdge B margin ≤ left ∧ right ≤ PrivateWrapper.rightEdge B margin ∧
      (mesh : ℤ) ≤ right - left ∧
      (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) ∧
      (∀ v, HasRegularEndpoints B mesh (RodPrivateColumns.transverse
        (PrivateWrapper.cell mesh T q y start (fun _ => height) level length left right spineY v))) ∧
      (∀ u ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY,
        lower ≤ u 0 ∧ u 0 < upper) ∧
      Disjoint (PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY)
        (J.biUnion fun r => (R r).finsetCells) ∧
      ∀ z, RegionPathConnected LatticeUnitAdjacent
        (A.cells \ {p | liftSite z p ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY ∪
          I.biUnion (fun r => (R r).finsetCells)}) ∧
        (A.cells \ {p | liftSite z p ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY ∪
          I.biUnion (fun r => (R r).finsetCells)}).Nonempty := by
  classical
  obtain ⟨T, hRegular, hCovered, q, y, level, spineY, S, hLive, _, hRange, hAvoid, hYUpper⟩ :=
    exists_selectedHeterogeneousBoundaryProducerWindows J R normal own X window mesh frameBound rodBound height N K gap margin length
      B lower upper phase hAxis hWindowPositive hFrameBound hN hK hLength hMargin hSourceNormal hWindowInside
      hRodWidth hColumnRoom hEscapeRoom hSpineRoom hFrameCarrier hFramePair hMovieRoom
  have hMarginPos : 0 < margin := mesh.pos.trans_le hMargin
  obtain ⟨l, r, hl, hr, hLL, _, _, hRU, hSpan, hKeep⟩ :=
    exists_regularCollectorEndpoints B mesh margin mesh mesh.pos hMarginPos (by
      have hh := hEndRoom
      push_cast at hh ⊢
      omega)
  let left := regularIntervalCut (B.lower 0) (regularBoxWidth B 0) mesh l
  let right := regularIntervalCut (B.lower 0) (regularBoxWidth B 0) mesh r
  have hLeft : PrivateWrapper.leftEdge B margin ≤ left := hLL
  have hRight : right ≤ PrivateWrapper.rightEdge B margin := by change right ≤ B.upper 0 - margin; omega
  have hQ (i : κ) : left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right := by
    apply hKeep (q i) (HasRegularEndpoints.of_cutAt
      (fun j => (S.q_regular_cut_labels hRegular hMargin i j).1)
      (fun j => (S.q_regular_cut_labels hRegular hMargin i j).2))
    have hb := S.native.columns i (Finset.mem_univ _) 0
    exact ⟨hb.1, hb.2.1⟩
  have hLeftPos : B.lower 0 < left := by have hm := Int.natCast_pos.mpr hMarginPos; dsimp [PrivateWrapper.leftEdge] at hLeft; omega
  have hWidth : left < right := by have hm := Int.natCast_pos.mpr mesh.pos; omega
  have hOwn : ∀ i r, r ∈ I → r = own i →
      (R r).upper 0 ≤ (X i).sourceCollarStart height ∨
        (X i).sourceCollarStart height + (height : ℤ) ≤ (R r).lower 0 := by
    intro i r _ he
    subst r
    exact ((X i).sourceCollar_normal_geometry height).1
  refine ⟨T, hRegular, hCovered, q, y, level, spineY, left, right, S, hLive,
    ⟨l, hl, rfl⟩, ⟨r, hr, rfl⟩, hLeft, hRight, hSpan, hQ,
    S.collector_transverse_regularEndpoints mesh.pos (dvd_refl _) hMarginPeriod hMargin hRegular hYUpper
      left right ⟨l, hl, rfl⟩ ⟨r, hr, rfl⟩, ?_, ?_, ?_⟩
  · intro u hu
    exact hRange u (PrivateWrapper.arena_edges_mono mesh T q y _ _ level length spineY _ _ left right hLeft hRight hu)
  · exact hAvoid.mono_left (PrivateWrapper.arena_edges_mono mesh T q y _ _ level length spineY _ _ left right hLeft hRight)
  · exact S.all_slices_with_registered_producers_outer_base_edges A hBase hInset left right hLeft hRight hQ
      hLeftPos hWidth mesh.pos hMarginPos hGap hLateral hBackboneRoom hIJ hOwn
      hProducerInside hProducerPositive hProducerNonspan hProducerPair

end ContinuousRectangleTilings

end

/-! Coordinate reflections preserve the actual wall-turn collar,
including both literal wall contacts and every exposed neighbor. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings









theorem LatticeUnitAdjacent.cornerFlip {u v : Site 2} (h : LatticeUnitAdjacent u v)
    (s : Fin 2 → Bool) : LatticeUnitAdjacent (cornerFlipSite s u) (cornerFlipSite s v) := by
  obtain ⟨j, hStep, hEq⟩ := h
  refine ⟨j, ?_, ?_⟩
  · cases hs : s j <;> simp [cornerFlipSite, hs] <;> omega
  · intro k hk
    simp only [cornerFlipSite, hEq k hk]

theorem cornerFlipBox_clippedCollar (s : Fin 2 → Bool) (A W : HalfOpenLatticeBox 2) :
    cornerFlipBox s (clippedBoxCollarOuter A W) =
      clippedBoxCollarOuter (cornerFlipBox s A) (cornerFlipBox s W) := by
  apply HalfOpenLatticeBox.ext <;> funext j
  · cases h : s j
    · simp [cornerFlipBox, clippedBoxCollarOuter, h]
    · simp only [cornerFlipBox, clippedBoxCollarOuter, h, if_true]
      rw [min_def, max_def]
      split_ifs <;> omega
  · cases h : s j
    · simp [cornerFlipBox, clippedBoxCollarOuter, h]
    · simp only [cornerFlipBox, clippedBoxCollarOuter, h, if_true]
      rw [max_def, min_def]
      split_ifs <;> omega

theorem exists_orientedWallTurnCollar (A W T : HalfOpenLatticeBox 2)
    (s : Fin 2 → Bool) (xStart xEnd wallTop yEnd : ℤ)
    (hW : cornerFlipBox s W = lowerWallTurnWall (cornerFlipBox s A) xEnd wallTop)
    (hT : cornerFlipBox s T = lowerWallTurnStem xStart xEnd wallTop yEnd)
    (hx : (cornerFlipBox s A).lower 0 < xStart) (hxx : xStart < xEnd) (hX : xEnd < (cornerFlipBox s A).upper 0)
    (hy : (cornerFlipBox s A).lower 1 < wallTop) (hyy : wallTop < yEnd) (hY : yEnd < (cornerFlipBox s A).upper 1) :
    ∃ collar : Set (Site 2),
      RegionPathConnected LatticeUnitAdjacent collar ∧ collar.Nonempty ∧
      collar ⊆ A.cells \ (W.cells ∪ T.cells) ∧
      collar ⊆ (clippedBoxCollarOuter A W).cells ∪ (clippedBoxCollarOuter A T).cells ∧
      ∀ {u v}, u ∈ A.cells \ (W.cells ∪ T.cells) → v ∈ W.cells ∪ T.cells →
        LatticeUnitAdjacent u v → u ∈ collar := by
  obtain ⟨hConn, hNE, hSub, hLocal, hFront⟩ :=
    lowerWallTurnCollar_spec (cornerFlipBox s A) xStart xEnd wallTop yEnd hx hxx hX hy hyy hY
  rw [← hW, ← hT] at hSub hLocal hFront
  let K := lowerWallTurnCollar (cornerFlipBox s A) xStart xEnd wallTop yEnd
  let collar := {u | cornerFlipSite s u ∈ K}
  have hAmbient (u : Site 2) : cornerFlipSite s u ∈ (cornerFlipBox s A).cells ↔ u ∈ A.cells :=
    mem_cornerFlipBox _ _ _
  have hObstacle (u : Site 2) : cornerFlipSite s u ∈ (cornerFlipBox s W).cells ∪ (cornerFlipBox s T).cells ↔
      u ∈ W.cells ∪ T.cells := by simp only [Set.mem_union, mem_cornerFlipBox]
  have hPull (u : Site 2) : cornerFlipSite s u ∈
      (cornerFlipBox s A).cells \ ((cornerFlipBox s W).cells ∪ (cornerFlipBox s T).cells) ↔
      u ∈ A.cells \ (W.cells ∪ T.cells) := by
    simp only [Set.mem_diff, hAmbient, hObstacle]
  refine ⟨collar, ?_, ?_, fun u hu => (hPull u).mp (hSub hu), ?_, ?_⟩
  · intro u v hu hv
    have path : RegionPath LatticeUnitAdjacent K (cornerFlipSite s u) (cornerFlipSite s v) := hConn hu hv
    have hMap (x y : Site 2) (hh : x ∈ K ∧ y ∈ K ∧ LatticeUnitAdjacent x y) :
        cornerFlipSite s x ∈ collar ∧ cornerFlipSite s y ∈ collar ∧
          LatticeUnitAdjacent (cornerFlipSite s x) (cornerFlipSite s y) := by
      exact ⟨by simpa [collar] using hh.1, by simpa [collar] using hh.2.1, hh.2.2.cornerFlip s⟩
    have path' : RegionPath LatticeUnitAdjacent collar (cornerFlipSite s (cornerFlipSite s u))
        (cornerFlipSite s (cornerFlipSite s v)) :=
      Relation.ReflTransGen.lift (cornerFlipSite s) hMap path
    simpa only [cornerFlipSite_involutive] using path'
  · obtain ⟨x, hx⟩ := hNE
    exact ⟨cornerFlipSite s x, by simpa [collar] using hx⟩
  · intro u hu
    have h := hLocal hu
    rw [← cornerFlipBox_clippedCollar, ← cornerFlipBox_clippedCollar] at h
    simpa only [Set.mem_union, mem_cornerFlipBox] using h
  · intro u v hu hv he
    exact hFront ((hPull u).mpr hu) ((hObstacle v).mpr hv) (he.cornerFlip s)

end ContinuousRectangleTilings

end

/-! Actual rectangle and oriented wall-turn producer slices have derived
collars. Simultaneous removal treats a touching wall/turn as one shape,
while separation and locality are checked against its literal components. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes







theorem ProducerSliceShape.mem_region_iff {A : HalfOpenLatticeBox 2} (S : ProducerSliceShape A) (u : Site 2) :
    u ∈ S.region ↔ ∃ R ∈ S.components, u ∈ R.cells := by
  classical
  cases S <;> simp [ProducerSliceShape.region, ProducerSliceShape.components]

theorem clippedBoxCollar_avoids_separated {d : ℕ} (A R T : HalfOpenLatticeBox d)
    (h : R.SeparatedBy T 1) : Disjoint (clippedBoxCollarOuter A R).cells T.cells := by
  apply Set.disjoint_left.mpr
  intro u hu ht
  obtain ⟨j, h | h⟩ := h
  · have he := hu j
    have hm := min_le_right (A.upper j) (R.upper j + 1)
    have hr := ht j
    change _ ∧ u j < min (A.upper j) (R.upper j + 1) at he
    omega
  · have he := hu j
    have hm := le_max_right (A.lower j) (R.lower j - 1)
    have hr := ht j
    change max (A.lower j) (R.lower j - 1) ≤ u j ∧ _ at he
    omega

theorem ProducerSliceShape.exists_collar {A : HalfOpenLatticeBox 2} (S : ProducerSliceShape A) :
    ∃ K : Set (Site 2),
      RegionPathConnected LatticeUnitAdjacent K ∧ K.Nonempty ∧
      K ⊆ A.cells \ S.region ∧
      (∀ u ∈ K, ∃ R ∈ S.components, u ∈ (clippedBoxCollarOuter A R).cells) ∧
      ∀ {u v}, u ∈ A.cells \ S.region → v ∈ S.region → LatticeUnitAdjacent u v → u ∈ K := by
  classical
  cases S with
  | rectangle R hNest hPos hNonspan =>
    let K := (clippedBoxCollarOuter A R).cells \ R.cells
    refine ⟨K, clippedBoxCollar_connected A R hNest hPos hNonspan,
      clippedBoxCollar_nonempty A R hNest hPos hNonspan, ?_, ?_, ?_⟩
    · intro u hu
      have hn := (clippedBoxCollar_nested A R hNest).2
      exact ⟨fun j => ⟨(hn j).1.trans (hu.1 j).1, (hu.1 j).2.trans_le (hn j).2.2⟩, hu.2⟩
    · intro u hu
      exact ⟨R, Finset.mem_singleton_self _, hu.1⟩
    · intro u v hu hv huv
      refine ⟨?_, hu.2⟩
      obtain ⟨axis, hs, he⟩ := huv
      intro j
      have ha := hu.1 j
      have hr := hv j
      have hExpand : R.lower j - 1 ≤ u j ∧ u j < R.upper j + 1 := by
        by_cases hj : j = axis
        · subst j
          rcases hs with hs | hs <;> omega
        · rw [he j hj]
          omega
      exact ⟨max_le ha.1 hExpand.1, lt_min ha.2 hExpand.2⟩
  | wallTurn W T s xStart xEnd wallTop yEnd hW hT hx hxx hX hy hyy hY =>
    obtain ⟨K, hConn, hNE, hSub, hLocal, hFront⟩ :=
      exists_orientedWallTurnCollar A W T s xStart xEnd wallTop yEnd hW hT hx hxx hX hy hyy hY
    refine ⟨K, hConn, hNE, hSub, ?_, hFront⟩
    intro u hu
    rcases hLocal hu with hw | ht
    · exact ⟨W, Finset.mem_insert_self _ _, hw⟩
    · exact ⟨T, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ht⟩

theorem remove_producerSliceShapes_connected_nonempty {ι : Type}
    (A : HalfOpenLatticeBox 2) (removed : Set (Site 2)) (I : Finset ι)
    (shape : ι → ProducerSliceShape A)
    (hConn : RegionPathConnected LatticeUnitAdjacent (A.cells \ removed))
    (hNE : (A.cells \ removed).Nonempty)
    (hAvoid : ∀ i ∈ I, ∀ R ∈ (shape i).components, Disjoint (clippedBoxCollarOuter A R).cells removed)
    (hPair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ R ∈ (shape i).components,
      ∀ T ∈ (shape j).components, R.SeparatedBy T 1) :
    RegionPathConnected LatticeUnitAdjacent
      (A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (shape i).region})) ∧
      (A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (shape i).region})).Nonempty := by
  classical
  choose K hKConn hKNE hKSub hKLocal hKFront using fun i => (shape i).exists_collar
  let U := A.cells \ removed
  have hSafe (i : ι) (hi : i ∈ I) : K i ⊆ U \ {u | ∃ j ∈ I, u ∈ (shape j).region} := by
    intro u hu
    obtain ⟨R, hR, huR⟩ := hKLocal i u hu
    refine ⟨⟨(hKSub i hu).1, fun h => Set.disjoint_left.mp (hAvoid i hi R hR) huR h⟩, ?_⟩
    rintro ⟨j, hj, huj⟩
    by_cases he : i = j
    · exact (hKSub i hu).2 (he ▸ huj)
    obtain ⟨T, hT, huT⟩ := ((shape j).mem_region_iff u).mp huj
    exact Set.disjoint_left.mp (clippedBoxCollar_avoids_separated A R T (hPair i hi j hj he R hR T hT)) huR huT
  have hPath := regionPathConnected_remove_nodes_with_collars
    (fun _ _ ⟨j, hs, he⟩ => ⟨j, hs.symm, fun k hk => (he k hk).symm⟩)
    I (fun i => (shape i).region) K hConn (fun i _ => hKConn i) (fun i _ => hKNE i) hSafe
    (fun i _ u v hu _ hv he => hKFront i ⟨hu.1.1, hu.2⟩ hv he)
  have hEq : A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (shape i).region}) =
      U \ {u | ∃ i ∈ I, u ∈ (shape i).region} := by
    ext u
    simp only [U, Set.mem_diff, Set.mem_union]
    tauto
  rw [hEq]
  refine ⟨hPath, ?_⟩
  by_cases hI : I.Nonempty
  · obtain ⟨i, hi⟩ := hI
    obtain ⟨u, hu⟩ := hKNE i
    exact ⟨u, hSafe i hi hu⟩
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    simpa only [he, Finset.notMem_empty, false_and, exists_false, Set.setOf_false, Set.diff_empty] using hNE

end ContinuousRectangleTilings

end

/-! Literal native prisms and cap relays give a geometric producer
catalogue. Slice shapes, exact regions, and active registry readback are
proved from these literal constructors. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours
open scoped Classical











theorem LiteralProducer.sliceShape_read {A : HalfOpenLatticeBox 2} (P : LiteralProducer A) (t : ℤ) :
    {p | liftSite t p ∈ P.cells} = optionalProducerRegion (P.sliceShape t) :=
  (P.exists_sliceShape t).choose_spec.1

theorem LiteralProducer.sliceShape_components {A : HalfOpenLatticeBox 2} (P : LiteralProducer A) (t : ℤ) :
    ∀ Q ∈ optionalProducerComponents (P.sliceShape t), ∃ R ∈ P.registry,
      Q = RodPrivateColumns.transverse R ∧ R.lower 0 ≤ t ∧ t < R.upper 0 :=
  (P.exists_sliceShape t).choose_spec.2

end ContinuousRectangleTilings

end

/-! Simultaneous slice removal permits inactive producers. All local
collars are derived from the actual rectangle/wall-turn constructors. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical

theorem remove_optionalProducerSliceShapes_connected_nonempty {ι : Type}
    (A : HalfOpenLatticeBox 2) (removed : Set (Site 2)) (I : Finset ι)
    (shape : ι → Option (ProducerSliceShape A))
    (hConn : RegionPathConnected LatticeUnitAdjacent (A.cells \ removed))
    (hNE : (A.cells \ removed).Nonempty)
    (hAvoid : ∀ i ∈ I, ∀ R ∈ optionalProducerComponents (shape i),
      Disjoint (clippedBoxCollarOuter A R).cells removed)
    (hPair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ R ∈ optionalProducerComponents (shape i), ∀ T ∈ optionalProducerComponents (shape j),
        R.SeparatedBy T 1) :
    RegionPathConnected LatticeUnitAdjacent
      (A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ optionalProducerRegion (shape i)})) ∧
      (A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ optionalProducerRegion (shape i)})).Nonempty := by
  let active := I.filter fun i => (shape i).isSome
  let actual (i : ↥active) : ProducerSliceShape A :=
    (shape i.val).get (Finset.mem_filter.mp i.property).2
  have hGet (i : ↥active) : some (actual i) = shape i.val := Option.some_get _
  have hRegion (i : ↥active) : optionalProducerRegion (shape i.val) = (actual i).region := by
    rw [← hGet i]
    rfl
  have hComponents (i : ↥active) : optionalProducerComponents (shape i.val) = (actual i).components := by
    rw [← hGet i]
    rfl
  have hUnion : {u | ∃ i ∈ I, u ∈ optionalProducerRegion (shape i)} =
      {u | ∃ i ∈ (Finset.univ : Finset ↥active), u ∈ (actual i).region} := by
    ext u
    constructor
    · rintro ⟨i, hi, hu⟩
      have hs : (shape i).isSome := by
        cases h : shape i <;> simp [h, optionalProducerRegion] at hu ⊢
      let ii : ↥active := ⟨i, Finset.mem_filter.mpr ⟨hi, hs⟩⟩
      exact ⟨ii, Finset.mem_univ _, (hRegion ii) ▸ hu⟩
    · rintro ⟨i, _, hu⟩
      exact ⟨i.val, (Finset.mem_filter.mp i.property).1, (hRegion i).symm ▸ hu⟩
  rw [hUnion]
  refine remove_producerSliceShapes_connected_nonempty A removed Finset.univ actual hConn hNE ?_ ?_
  · intro i _ R hR
    exact hAvoid i.val (Finset.mem_filter.mp i.property).1 R ((hComponents i).symm ▸ hR)
  · intro i _ j _ hij R hR T hT
    exact hPair i.val (Finset.mem_filter.mp i.property).1 j.val (Finset.mem_filter.mp j.property).1
      (fun he => hij (Subtype.ext he)) R ((hComponents i).symm ▸ hR) T ((hComponents j).symm ▸ hT)

theorem remove_registeredOptionalProducerSlices_connected_nonempty {ι σ : Type}
    (A : HalfOpenLatticeBox 2) (removed : Set (Site 2)) (I : Finset ι)
    (registry : ι → Finset σ) (W : ι → σ → HalfOpenLatticeBox 3) (t : ℤ)
    (shape : ι → Option (ProducerSliceShape A))
    (hConn : RegionPathConnected LatticeUnitAdjacent (A.cells \ removed))
    (hNE : (A.cells \ removed).Nonempty)
    (hComponents : ∀ i ∈ I, ∀ R ∈ optionalProducerComponents (shape i),
      ∃ v ∈ registry i, R = RodPrivateColumns.transverse (W i v) ∧
        (W i v).lower 0 ≤ t ∧ t < (W i v).upper 0)
    (hAvoid : ∀ i ∈ I, ∀ v ∈ registry i, (W i v).lower 0 ≤ t ∧ t < (W i v).upper 0 →
      Disjoint (clippedBoxCollarOuter A (RodPrivateColumns.transverse (W i v))).cells removed)
    (hPair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ v ∈ registry i, ∀ w ∈ registry j,
      (W i v).SeparatedBy (W j w) 1) :
    RegionPathConnected LatticeUnitAdjacent
      (A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ optionalProducerRegion (shape i)})) ∧
      (A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ optionalProducerRegion (shape i)})).Nonempty := by
  refine remove_optionalProducerSliceShapes_connected_nonempty A removed I shape hConn hNE ?_ ?_
  · intro i hi R hR
    obtain ⟨v, hv, rfl, hActive⟩ := hComponents i hi R hR
    exact hAvoid i hi v hv hActive
  · intro i hi j hj hij R hR T hT
    obtain ⟨v, hv, rfl, hActive⟩ := hComponents i hi R hR
    obtain ⟨w, hw, rfl, hActive'⟩ := hComponents j hj T hT
    exact projected_separation_of_common_normal (W i v) (W j w) 1 t (by decide)
      hActive hActive' (hPair i hi j hj hij v hv w hw)

end ContinuousRectangleTilings

end

/-! The actual selected arena retains connected nonempty exteriors when
native rectangular prisms and cap wall-turn relays are registered together.
Only different producers need separation; touching cells within one relay
are handled by its derived wall-turn collar. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours
open scoped Classical

theorem SelectedPlacement.all_slices_with_mixed_producers_outer_base_edges
    {κ ι χ : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (A : HalfOpenLatticeBox 2) (hNest : B.IsNestedIn A)
    (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (left right : ℤ) (hInLeft : leftEdge B margin ≤ left) (hInRight : right ≤ rightEdge B margin)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * RodTerminalEscapes.radius N K M width a gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (I : Finset χ) (producer : χ → Finset (Site 3))
    (registry : χ → Finset ι) (hRegistry : ∀ i ∈ I, registry i ⊆ J)
    (shape : ℤ → χ → Option (ProducerSliceShape A))
    (hRead : ∀ z i, i ∈ I → {p | liftSite z p ∈ producer i} = optionalProducerRegion (shape z i))
    (hComponents : ∀ z i, i ∈ I → ∀ Q ∈ optionalProducerComponents (shape z i),
      ∃ r ∈ registry i, Q = RodPrivateColumns.transverse (R r) ∧ (R r).lower 0 ≤ z ∧ z < (R r).upper 0)
    (hOwn : ∀ i r, r ∈ J → r = own i →
      (R r).upper 0 ≤ start i ∨ start i + (height i : ℤ) ≤ (R r).lower 0)
    (hPair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ r ∈ registry i, ∀ s ∈ registry j,
      (R r).SeparatedBy (R s) 1) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion producer}) ∧
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion producer}).Nonempty := by
  have hGeometry := S.all_slices_connected_outer_base_edges A hNest hInset left right hInLeft hInRight
    hSpan hLeft hWidth ha hMargin hGap hLateral hBackboneRoom
  intro z
  let removed := {p | liftSite z p ∈ arena a T q y start height level length left right spineY}
  have hLiteral : {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion producer} =
      removed ∪ {p | ∃ i ∈ I, p ∈ optionalProducerRegion (shape z i)} := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact Or.inl hp
      · obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
        have hh : p ∈ {u | liftSite z u ∈ producer i} := hp
        rw [hRead z i hi] at hh
        exact Or.inr ⟨i, hi, hh⟩
    · rintro (hp | ⟨i, hi, hp⟩)
      · exact Finset.mem_union_left _ hp
      · rw [← hRead z i hi] at hp
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hp⟩)
  rw [hLiteral]
  refine remove_registeredOptionalProducerSlices_connected_nonempty A removed I registry (fun _ => R) z
    (shape z) (hGeometry z).1 (hGeometry z).2 (hComponents z) ?_ hPair
  intro i hi r hr hActive
  have hAvoid := S.registered_rib_collar_avoids_slice hGap (hRegistry i hi)
    (fun k v hv he => hOwn k v (hRegistry i hi hv) he) z r hr hActive
  apply hAvoid.mono
  · intro p hp j
    have hj := hp j
    change max (A.lower j) ((RodPrivateColumns.transverse (R r)).lower j - 1) ≤ p j ∧
      p j < min (A.upper j) ((RodPrivateColumns.transverse (R r)).upper j + 1) at hj
    exact ⟨(le_max_right _ _).trans hj.1, hj.2.trans_le (min_le_right _ _)⟩
  · intro p hp
    exact arena_edges_mono a T q y start height level length spineY (leftEdge B margin) (rightEdge B margin)
      left right hInLeft hInRight hp

end ContinuousRectangleTilings.PrivateWrapper

end

/-! All-slice exterior paths from actual native prisms and cap relay
parameters. No optional slice shapes or collar witnesses are supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours
open scoped Classical

theorem SelectedPlacement.all_slices_with_literal_producers_outer_base_edges
    {κ ι χ : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (A : HalfOpenLatticeBox 2) (hNest : B.IsNestedIn A)
    (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (left right : ℤ) (hInLeft : leftEdge B margin ≤ left) (hInRight : right ≤ rightEdge B margin)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * RodTerminalEscapes.radius N K M width a gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (I : Finset χ) (producer : χ → LiteralProducer A)
    (hRegistered : ∀ i ∈ I, ∀ Q ∈ (producer i).registry, ∃ r ∈ J, R r = Q)
    (hOwn : ∀ i r, r ∈ J → r = own i →
      (R r).upper 0 ≤ start i ∨ start i + (height i : ℤ) ≤ (R r).lower 0)
    (hPair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ Q ∈ (producer i).registry, ∀ U ∈ (producer j).registry,
      Q.SeparatedBy U 1) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪
        I.biUnion (fun i => (producer i).cells)}) ∧
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪
        I.biUnion (fun i => (producer i).cells)}).Nonempty := by
  let registry := fun i => J.filter fun r => R r ∈ (producer i).registry
  refine S.all_slices_with_mixed_producers_outer_base_edges A hNest hInset left right hInLeft hInRight
    hSpan hLeft hWidth ha hMargin hGap hLateral hBackboneRoom I (fun i => (producer i).cells) registry
    (fun _ _ => Finset.filter_subset _ _) (fun z i => (producer i).sliceShape z)
    (fun z i _ => (producer i).sliceShape_read z) ?_ hOwn ?_
  · intro z i hi Q hQ
    obtain ⟨U, hU, hEq, hActive⟩ := (producer i).sliceShape_components z Q hQ
    obtain ⟨r, hr, hR⟩ := hRegistered i hi U hU
    refine ⟨r, Finset.mem_filter.mpr ⟨hr, hR.symm ▸ hU⟩, ?_, ?_⟩
    · rw [hR]
      exact hEq
    · rw [hR]
      exact hActive
  · intro i hi j hj hij r hr s hs
    exact hPair i hi j hj hij (R r) (Finset.mem_filter.mp hr).2 (R s) (Finset.mem_filter.mp hs).2

end ContinuousRectangleTilings.PrivateWrapper

end

/-! Select the actual second collector from original producer windows.
Both spine ends, every primitive's regular endpoints, and all real-ambient
slice paths are constructed simultaneously. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition PrivateColumnPlacement RodTerminalEscapes

theorem exists_selectedLiteralProducerOuterGeometry
    {P : Finset (Box 3)} {M a : ℕ}
    {κ ι χ : Type} [Fintype κ] {producerK producerGap : κ → ℕ}
    (J : Finset ι) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ → ι)
    (X : ∀ i, ExteriorReceiver P M a (producerK i) (producerGap i) (R (own i)))
    (window : κ → HalfOpenLatticeBox 2)
    (mesh : ℕ+) (frameBound rodBound height N K gap margin length : ℕ)
    (A B : HalfOpenLatticeBox 2) (lower upper phase : ℤ)
    (hBase : B.IsNestedIn A) (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (hAxis : ∀ i, (X i).axis = 0)
    (hWindowPositive : ∀ (i : κ) (j : Fin 2), (window i).lower j < (window i).upper j)
    (hFrameBound : ∀ (i : κ) (j : Fin 2),
      (window i).upper j - (window i).lower j ≤ (frameBound : ℤ))
    (hN : Fintype.card κ ≤ N) (hK : J.card ≤ K)
    (hLength : (mesh : ℕ) ∣ length) (hMargin : (mesh : ℕ) ≤ margin)
    (hMarginPeriod : (mesh : ℕ) ∣ margin) (hGap : 1 ≤ gap)
    (hSourceNormal : ∀ i, lower ≤ (X i).sourceCollarStart height ∧
      (X i).sourceCollarStart height + (height : ℤ) ≤ upper)
    (hWindowInside : ∀ i, (window i).IsNestedIn B)
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (rodBound : ℤ))
    (hColumnRoom : ∀ j, 2 * (lookupWidth N (N + K) mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap : ℤ) + mesh + 2 * margin ≤ B.upper j - B.lower j)
    (hEscapeRoom : 2 * reach N mesh mesh mesh gap + mesh ≤ B.upper 1 - B.lower 1)
    (hSpineRoom : 2 * PrivateSpinePlacement.searchRadius N K mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap + mesh + 2 * margin ≤ B.upper 1 - B.lower 1)
    (hFrameCarrier : ∀ i r, r ∈ J → r ≠ own i →
      (producerWindowSeed (X i) (window i)).SeparatedBy (R r)
        (RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
          gap + ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)))
    (hFramePair : Pairwise fun i k => (producerWindowSeed (X i) (window i)).SeparatedBy (producerWindowSeed (X k) (window k))
      (2 * RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
        gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)))
    (hMovieRoom : (PrivateCommonInterval.budget N K mesh length (height + rodBound) gap : ℤ) + mesh + 2 * margin ≤ upper - lower)
    (hEndRoom : ((2 * margin + 5 * (mesh : ℕ) : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0)
    (hLateral : ∀ j, ((frameBound + 4 * (mesh : ℕ) + rodBound : ℕ) : ℤ) +
      2 * RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1
      (PrivateWrapper.selectedHullBound N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (I : Finset χ) (producer : χ → LiteralProducer A)
    (hRegistered : ∀ i ∈ I, ∀ Q ∈ (producer i).registry, ∃ r ∈ J, R r = Q)
    (hProducerPair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ Q ∈ (producer i).registry,
      ∀ U ∈ (producer j).registry, Q.SeparatedBy U 1) :
    ∃ T : κ → HalfOpenLatticeBox 2,
      (∀ i, HasRegularEndpoints B mesh (T i)) ∧
      (∀ i, (window i).IsNestedIn (T i)) ∧
      let start := fun i => (X i).sourceCollarStart height
    ∃ (q : κ → Site 2) (y : κ → ℤ) (level spineY left right : ℤ),
      PrivateWrapper.SelectedPlacement J T R normal own start (fun _ => height) B lower upper phase
        N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin length q y level spineY ∧
      (∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
        (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j -
          (primitive mesh (T i) (q i) (y i) v).lower j) ∧
      RegularCutAt B mesh 0 left ∧ RegularCutAt B mesh 0 right ∧
      PrivateWrapper.leftEdge B margin ≤ left ∧ right ≤ PrivateWrapper.rightEdge B margin ∧
      (mesh : ℤ) ≤ right - left ∧
      (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) ∧
      (∀ v, HasRegularEndpoints B mesh (RodPrivateColumns.transverse
        (PrivateWrapper.cell mesh T q y start (fun _ => height) level length left right spineY v))) ∧
      (∀ u ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY,
        lower ≤ u 0 ∧ u 0 < upper) ∧
      Disjoint (PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY)
        (J.biUnion fun r => (R r).finsetCells) ∧
      ∀ z, RegionPathConnected LatticeUnitAdjacent
        (A.cells \ {p | liftSite z p ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY ∪
          I.biUnion (fun i => (producer i).cells)}) ∧
        (A.cells \ {p | liftSite z p ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY ∪
          I.biUnion (fun i => (producer i).cells)}).Nonempty := by
  classical
  obtain ⟨T, hRegular, hCovered, q, y, level, spineY, left, right, S, hLive,
      hLeftReg, hRightReg, hLeft, hRight, hSpan, hQ, hCellsReg, hRange, hAvoid, _⟩ :=
    exists_selectedHeterogeneousProducerOuterGeometry J ∅ R normal own X window mesh frameBound rodBound
      height N K gap margin length A B lower upper phase hBase hInset hAxis hWindowPositive hFrameBound
      hN hK hLength hMargin hMarginPeriod hGap hSourceNormal hWindowInside hRodWidth hColumnRoom
      hEscapeRoom hSpineRoom hFrameCarrier hFramePair hMovieRoom hEndRoom hLateral hBackboneRoom
      (Finset.empty_subset _) (by simp) (by simp) (by simp) (by simp)
  have hMarginPos : 0 < margin := mesh.pos.trans_le hMargin
  have hLeftPos : B.lower 0 < left := by
    have hm : (0 : ℤ) < margin := Int.natCast_pos.mpr hMarginPos
    dsimp only [PrivateWrapper.leftEdge] at hLeft
    omega
  have hWidth : left < right := by
    have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
    omega
  have hOwn : ∀ i r, r ∈ J → r = own i →
      (R r).upper 0 ≤ (X i).sourceCollarStart height ∨
        (X i).sourceCollarStart height + (height : ℤ) ≤ (R r).lower 0 := by
    intro i r _ he
    subst r
    exact ((X i).sourceCollar_normal_geometry height).1
  exact ⟨T, hRegular, hCovered, q, y, level, spineY, left, right, S, hLive,
    hLeftReg, hRightReg, hLeft, hRight, hSpan, hQ, hCellsReg, hRange, hAvoid,
    S.all_slices_with_literal_producers_outer_base_edges A hBase hInset left right hLeft hRight hQ
      hLeftPos hWidth mesh.pos hMarginPos hGap hLateral hBackboneRoom I producer hRegistered hOwn hProducerPair⟩

end ContinuousRectangleTilings

end

/-! A cap band budget includes the entire normal extent of the two cap
families and the cost of separating their actual lateral envelopes. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours



namespace ProjectedCapBandScales

variable {M fine : ℕ+}
  {nativeCount rodCount rodBound capHeight wide capFat columnMin capDepth : ℕ}
  {out lead guard depth earlyGap collectorLateral collectorNormal : ℕ}

variable (S : ProjectedCapBandScales M fine nativeCount rodCount rodBound capHeight wide capFat columnMin capDepth
  out lead guard depth earlyGap collectorLateral collectorNormal)















theorem bandSpan_mono : Monotone S.bandSpan := by
  intro x y hxy
  unfold bandSpan allowanceFor
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hxy)) _)

theorem nativeRim_spec :
    3 * (fine : ℕ) ≤ S.nativeRim ∧ S.sideReach + (guard : ℤ) ≤ (S.nativeRim : ℤ) := by
  unfold nativeRim
  constructor
  · omega
  · have h : S.sideReach + (guard : ℤ) ≤ ((S.sideReach + (guard : ℤ)).toNat : ℤ) := by omega
    push_cast
    omega

theorem normalSize_spec (rods : ℕ) (hRods : rods ≤ rodCount) :
    2 * S.bandSpan rods + S.middleGap ≤ S.normalSize ∧ collectorNormal ≤ S.normalSize := by
  have hm := S.bandSpan_mono hRods
  unfold normalSize
  omega

theorem exists_core (A : HalfOpenLatticeBox 3) (phase : Site 2)
    (hWide : ∀ j : Fin 2, (S.transverseSize : ℤ) ≤ A.upper j.succ - A.lower j.succ) :
    ∃ B : HalfOpenLatticeBox 2, B.IsNestedIn (tailLatticeBox A) ∧
      (∀ j, (collectorLateral : ℤ) ≤ B.upper j - B.lower j) ∧
      (∀ j, ((2 * (fine : ℕ) : ℕ) : ℤ) ≤ B.upper j - B.lower j) ∧
      (∀ j : Fin 2, (fine : ℤ) ≤ B.lower j - A.lower j.succ ∧
        (fine : ℤ) ≤ A.upper j.succ - B.upper j) ∧
      (∀ j : Fin 2, B.lower j - A.lower j.succ < ((2 * (fine : ℕ) : ℕ) : ℤ) ∧
        A.upper j.succ - B.upper j < ((2 * (fine : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, B.lower j ≡ phase j [ZMOD (fine : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (fine : ℤ)]) ∧
      (∀ j, 2 * reach rodCount fine rodBound wide S.geometryGap + (wide : ℤ) +
        2 * (S.margin : ℤ) ≤ B.upper j - B.lower j) ∧
      ∀ j : Fin 2, 2 * S.sideReach + (guard : ℤ) ≤ A.upper j.succ - A.lower j.succ := by
  let need := 2 * reach rodCount fine rodBound wide S.geometryGap + (wide : ℤ) + 2 * (S.margin : ℤ)
  let need' := 2 * S.sideReach + (guard : ℤ)
  let room := collectorLateral + 2 * (fine : ℕ) + need.toNat + need'.toNat
  have hw (j : Fin 2) : ((room + 4 * (fine : ℕ) : ℕ) : ℤ) ≤
      (tailLatticeBox A).upper j - (tailLatticeBox A).lower j := hWide j
  obtain ⟨B, hB, hbRoom, hInset, hPhase, hNear⟩ :=
    exists_wallTrimmedAlignedCore (tailLatticeBox A) phase fine room fine.pos hw
  have hs : need ≤ (need.toNat : ℤ) := by omega
  have ht : need' ≤ (need'.toNat : ℤ) := by omega
  refine ⟨B, hB, ?_, ?_, hInset, hNear, hPhase, ?_, ?_⟩
  · intro j
    have hb := hbRoom j
    dsimp only [room] at hb
    push_cast at hb
    omega
  · intro j
    have hb := hbRoom j
    dsimp only [room] at hb
    push_cast at hb ⊢
    omega
  · intro j
    change need ≤ B.upper j - B.lower j
    have hb := hbRoom j
    dsimp only [room] at hb
    push_cast at hb
    omega
  · intro j
    change need' ≤ A.upper j.succ - A.lower j.succ
    have hb := hw j
    change ((room + 4 * (fine : ℕ) : ℕ) : ℤ) ≤ A.upper j.succ - A.lower j.succ at hb
    dsimp only [room] at hb
    push_cast at hb
    omega

end ProjectedCapBandScales



end ContinuousRectangleTilings

end

/-! Registry membership is a geometric readback of the literal producer.
It lets the selected spine reuse its actual sparse clearance proofs. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes TerminalEscapePartition SparseDetours
open scoped Classical

theorem LiteralProducer.cells_subset_registry {A : HalfOpenLatticeBox 2} (L : LiteralProducer A) :
    L.cells ⊆ L.registry.biUnion (fun R => R.finsetCells) := by
  intro u hu
  let p : Site 2 := fun k => u k.succ
  have he : liftSite (u 0) p = u := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  have hh : p ∈ optionalProducerRegion (L.sliceShape (u 0)) := by
    rw [← L.sliceShape_read]
    exact he.symm ▸ hu
  have hQ : ∃ Q ∈ optionalProducerComponents (L.sliceShape (u 0)), p ∈ Q.cells := by
    cases hs : L.sliceShape (u 0) with
    | none => simp [hs, optionalProducerRegion] at hh
    | some S =>
      exact (S.mem_region_iff p).mp (by simpa only [hs, optionalProducerRegion] using hh)
  obtain ⟨Q, hQ, hp⟩ := hQ
  obtain ⟨R, hR, rfl, hl, hr⟩ := L.sliceShape_components (u 0) Q hQ
  have hMem := (mem_liftSite_box R (u 0) p).mpr ⟨hl, hr, hp⟩
  exact Finset.mem_biUnion.mpr ⟨R, hR, he ▸ hMem⟩



end ContinuousRectangleTilings

end

/-! Enumerate the literal central wrapper. A full native producer is
clipped only for the central slices, and its entire region still
belongs to the union with the two phase caps. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem wholeNativeSpineCatalogue_readback {ζ κ σ : Type} [Fintype ζ] [Fintype κ] [Fintype σ]
    (A : HalfOpenLatticeBox 3) (lo hi : ℤ) (hLo : A.lower 0 ≤ lo) (hSpan : lo ≤ hi) (hHi : hi ≤ A.upper 0)
    (spine : ζ → HalfOpenLatticeBox 3) (native : κ → HalfOpenLatticeBox 3)
    (relay : σ → Fin 4 → HalfOpenLatticeBox 3) (M : ℕ)
    (hCore : ∀ i, (spine i).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (spine i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (spine i).upper 0 ≡ lo [ZMOD (M : ℤ)])
    (hNative : ∀ i, (native i).IsNestedIn A ∧
      max lo ((native i).lower 0) ≤ min hi ((native i).upper 0) ∧
      max lo ((native i).lower 0) ≡ lo [ZMOD (M : ℤ)] ∧ min hi ((native i).upper 0) ≡ lo [ZMOD (M : ℤ)])
    (hRelay : ∀ i v, (relay i v).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (relay i v).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (relay i v).upper 0 ≡ lo [ZMOD (M : ℤ)]) :
    let W := wholeNativeSpineCell spine native relay lo hi
    let arena := Finset.univ.biUnion (fun i => (spine i).finsetCells)
    let full := Finset.univ.biUnion (fun i => (native i).finsetCells)
    let tails := Finset.univ.biUnion (fun i => Finset.univ.biUnion fun v => (relay i v).finsetCells)
    let middle := Finset.univ.biUnion (fun i => (W i).finsetCells)
    let caps := phaseCapCells A 0 lo hi
    (∀ i, (W i).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (W i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (W i).upper 0 ≡ lo [ZMOD (M : ℤ)]) ∧
    middle = arena ∪ (full.filter (fun z => lo ≤ z 0 ∧ z 0 < hi) ∪ tails) ∧
    caps ∪ middle = caps ∪ (arena ∪ (full ∪ tails)) := by
  intro W arena full tails middle caps
  have hShape (i : κ) : (phaseNormalClip (native i) 0 lo hi).IsNestedIn (A.axisSlab 0 lo hi) := by
    intro j
    by_cases hj : j = 0
    · subst j
      simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro (le_max_left lo ((native i).lower 0)) (And.intro (hNative i).2.1 (min_le_left hi ((native i).upper 0)))
    · simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using (hNative i).1 j
  have hW (i : ζ ⊕ (κ ⊕ (σ × Fin 4))) : (W i).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (W i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (W i).upper 0 ≡ lo [ZMOD (M : ℤ)] := by
    rcases i with i | (i | ⟨i, v⟩)
    · exact hCore i
    · exact ⟨hShape i, (hNative i).2.2⟩
    · exact hRelay i v
  have hMid : middle = arena ∪ (full.filter (fun z => lo ≤ z 0 ∧ z 0 < hi) ∪ tails) := by
    ext z
    simp only [middle, arena, full, tails, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨i | (i | ⟨i, v⟩), hz⟩
      · exact Or.inl ⟨i, hz⟩
      · obtain ⟨hF, hLo, hHi⟩ := (mem_phaseNormalClip _ _ _ _ _).mp hz
        exact Or.inr (Or.inl ⟨⟨i, hF⟩, hLo, hHi⟩)
      · exact Or.inr (Or.inr ⟨i, v, hz⟩)
    · rintro (⟨i, hz⟩ | ⟨⟨i, hz⟩, ha, hb⟩ | ⟨i, v, hz⟩)
      · exact ⟨.inl i, hz⟩
      · exact ⟨.inr (.inl i), (mem_phaseNormalClip _ _ _ _ _).mpr ⟨hz, ha, hb⟩⟩
      · exact ⟨.inr (.inr (i, v)), hz⟩
  refine ⟨hW, hMid, ?_⟩
  rw [hMid]
  obtain ⟨_, hCap⟩ := phaseCaps_partition A 0 lo hi hLo hSpan hHi
  ext z
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (hc | ha | ⟨hf, _⟩ | ht)
    · exact Or.inl hc
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl hf))
    · exact Or.inr (Or.inr (Or.inr ht))
  · rintro (hc | ha | hf | ht)
    · exact Or.inl hc
    · exact Or.inr (Or.inl ha)
    · obtain ⟨i, _, hz⟩ := Finset.mem_biUnion.mp hf
      have hzA := (hNative i).1.finsetCells_subset hz
      rw [← hCap] at hzA
      rcases Finset.mem_union.mp hzA with hC | hS
      · exact Or.inl hC
      · obtain ⟨ha, hb, _⟩ := (A.mem_axisSlab_finsetCells 0 lo hi z).mp hS
        exact Or.inr (Or.inr (Or.inl ⟨hf, ha, hb⟩))
    · exact Or.inr (Or.inr (Or.inr ht))

end ContinuousRectangleTilings

end

/-! Every endpoint of the selected coarse spine is a cut in the original
fine lateral grid. The two rim endpoints use their actual phases. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

theorem RegularCutAt.mem_insetFineGrid {d coarse fine : ℕ} {A B : HalfOpenLatticeBox d}
    {j : Fin d} {x phase : ℤ} (hx : RegularCutAt B coarse j x)
    (hB : B.lower j ≤ B.upper j)
    (hWalls : (fine : ℤ) ≤ B.lower j - A.lower j ∧ (fine : ℤ) ≤ A.upper j - B.upper j)
    (hPhase : B.lower j ≡ phase [ZMOD (fine : ℤ)] ∧ B.upper j ≡ phase [ZMOD (fine : ℤ)])
    (hDiv : fine ∣ coarse) :
    x ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase fine := by
  obtain ⟨k, hk, rfl⟩ := hx
  let n := regularBoxWidth B j
  have hn : (n : ℤ) = B.upper j - B.lower j := Int.toNat_of_nonneg (sub_nonneg.mpr hB)
  by_cases hl : k < n / coarse
  · have hkc : k * coarse ≤ n := (Nat.mul_le_mul_right _ hk).trans (Nat.div_mul_le_self _ _)
    have hle : ((k * coarse : ℕ) : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hkc
    have hnonneg : (0 : ℤ) ≤ ((k * coarse : ℕ) : ℤ) := Int.natCast_nonneg _
    have hd : fine ∣ k * coarse := hDiv.trans (dvd_mul_left coarse k)
    have hZero : ((k * coarse : ℕ) : ℤ) ≡ 0 [ZMOD (fine : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hd)
    rw [regularIntervalCut, if_pos hl]
    exact wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ (by simpa only [add_zero] using hPhase.1.add hZero)
      (by omega) (by omega)
  · have he : k = n / coarse := le_antisymm hk (Nat.le_of_not_gt hl)
    rw [show k = regularBoxWidth B j / coarse from he, regularIntervalCut_end]
    change B.lower j + (n : ℤ) ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase fine
    rw [hn, add_sub_cancel]
    exact wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hPhase.2 (by omega) (by omega)

theorem wholeNativeSpineCatalogue_fineGrid {ζ κ σ : Type}
    (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2) (lo hi : ℤ) (phase : Site 3)
    (spine : ζ → HalfOpenLatticeBox 3) (native : κ → HalfOpenLatticeBox 3)
    (relay : σ → Fin 4 → HalfOpenLatticeBox 3) (coarse fine : ℕ)
    (hB : ∀ j, B.lower j ≤ B.upper j)
    (hWalls : ∀ j : Fin 2, (fine : ℤ) ≤ B.lower j - A.lower j.succ ∧ (fine : ℤ) ≤ A.upper j.succ - B.upper j)
    (hPhase : ∀ j : Fin 2, B.lower j ≡ phase j.succ [ZMOD (fine : ℤ)] ∧
      B.upper j ≡ phase j.succ [ZMOD (fine : ℤ)])
    (hDiv : fine ∣ coarse)
    (hCore : ∀ i, HasRegularEndpoints B coarse (tailLatticeBox (spine i))) :
    let cuts := fun j => wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine
    (∀ i, ∀ j ≠ (0 : Fin 3), (native i).lower j ∈ cuts j ∧ (native i).upper j ∈ cuts j) →
    (∀ i v, ∀ j ≠ (0 : Fin 3), (relay i v).lower j ∈ cuts j ∧ (relay i v).upper j ∈ cuts j) →
    ∀ (i : ζ ⊕ (κ ⊕ (σ × Fin 4))), ∀ j ≠ (0 : Fin 3),
      (wholeNativeSpineCell spine native relay lo hi i).lower j ∈ cuts j ∧
      (wholeNativeSpineCell spine native relay lo hi i).upper j ∈ cuts j := by
  intro cuts hNative hRelay i j hj
  rcases i with i | (i | ⟨i, v⟩)
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    obtain ⟨l, hl, u, hu, hLo, hHi⟩ := hCore i k
    have hCutL : RegularCutAt B coarse k ((tailLatticeBox (spine i)).lower k) := ⟨l, hl, hLo⟩
    have hCutU : RegularCutAt B coarse k ((tailLatticeBox (spine i)).upper k) := ⟨u, hu, hHi⟩
    exact ⟨hCutL.mem_insetFineGrid (A := tailLatticeBox A) (phase := phase k.succ)
      (hB k) (hWalls k) (hPhase k) hDiv,
      hCutU.mem_insetFineGrid (A := tailLatticeBox A) (phase := phase k.succ)
        (hB k) (hWalls k) (hPhase k) hDiv⟩
  · simpa only [wholeNativeSpineCell, Sum.elim_inr, Sum.elim_inl, phaseNormalClip,
      HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hNative i j hj
  · exact hRelay i v j hj

end ContinuousRectangleTilings

end

/-! The actual spine primitives are phased inside the central slab. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes TerminalEscapePartition

theorem SelectedPlacement.selectedSpineCells_normal_phases {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K mesh width mesh gap margin length q y level spineY)
    (A : HalfOpenLatticeBox 3) (M : ℕ) (hM : M ∣ (mesh : ℕ)) (hPhase : phase ≡ lower [ZMOD (M : ℤ)])
    (left right : ℤ) (hL : B.lower 0 ≤ left) (hR : right ≤ B.upper 0)
    (hB : B.IsNestedIn (tailLatticeBox A)) (hSpan : (mesh : ℤ) ≤ right - left)
    (hHeight : ∀ i, (mesh : ℕ) ≤ height i) (hLength : (mesh : ℕ) ≤ length) (hGap : (mesh : ℕ) ≤ gap)
    (hSource : ∀ i, lower ≤ start i ∧ start i + (height i : ℤ) ≤ upper)
    (hSourcePhase : ∀ i, start i ≡ phase [ZMOD (M : ℤ)] ∧ start i + (height i : ℤ) ≡ phase [ZMOD (M : ℤ)])
    (hLive : ∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
      (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j - (primitive mesh (T i) (q i) (y i) v).lower j)
    (hRange : ∀ u ∈ arena mesh T q y start height level length left right spineY, lower ≤ u 0 ∧ u 0 < upper) :
    let C := cell mesh T q y start height level length left right spineY
    ∀ v, (C v).IsNestedIn (A.axisSlab 0 lower upper) ∧
      (C v).lower 0 ≡ lower [ZMOD (M : ℤ)] ∧ (C v).upper 0 ≡ lower [ZMOD (M : ℤ)] := by
  intro C v
  have hh : (mesh : ℤ) ≤ gap := Int.ofNat_le.mpr hGap
  have hY (i : κ) : q i 1 + (mesh : ℤ) + mesh ≤ spineY ∨
      spineY + (mesh : ℤ) + mesh ≤ q i 1 := (S.spineColumns i).imp (by intro h; omega) (by intro h; omega)
  have hFat (j : Fin 3) : (mesh : ℤ) ≤ (C v).upper j - (C v).lower j := by
    cases v with
    | inl p =>
      refine Fin.cases ?_ (fun k => ?_) j
      · change (mesh : ℤ) ≤ start p.1 + (height p.1 : ℤ) - start p.1
        simpa only [add_sub_cancel_left] using Int.ofNat_le.mpr (hHeight p.1)
      · exact hLive p.1 p.2.val (Finset.mem_erase.mp p.2.property).2 k
    | inr p =>
      exact PrivateColumnComb.cells_fat mesh q (columnStart start level) (columnHeight start height level length)
        level length left right spineY hLength (column_contains_common start height level length) hSpan hY p j
  have hNested : (C v).IsNestedIn (A.axisSlab 0 lower upper) := by
    apply HalfOpenLatticeBox.isNestedIn_of_nonempty_box_subset
      (fun j => sub_pos.mp ((Int.natCast_pos.mpr mesh.pos).trans_le (hFat j)))
    intro u hu
    have hA : u ∈ arena mesh T q y start height level length left right spineY :=
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hu⟩
    obtain ⟨hlo, hhi⟩ := hRange u hA
    let p : Site 2 := fun j => u j.succ
    have he : liftSite (u 0) p = u := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    have hp : p ∈ B.cells := S.arena_slice_inside_base left right hL hR (u 0) (he.symm ▸ hA)
    have hTail := hB.finsetCells_subset ((B.mem_finsetCells_iff p).mpr hp)
    have huTail := ((tailLatticeBox A).mem_finsetCells_iff p).mp hTail
    refine (A.mem_axisSlab_finsetCells 0 lower upper u).mpr ⟨hlo, hhi, ?_⟩
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact huTail k
  have hPh := cell_clipped_normal_phases M mesh T q y start height level length left right spineY
    lower upper phase
    (fun i => by simpa only [max_eq_right (hSource i).1, min_eq_right (hSource i).2] using hSourcePhase i)
    (by have h := S.commonLower; omega) (by have h := S.commonUpper; omega)
    (S.commonPhase.of_dvd (Int.natCast_dvd_natCast.mpr hM))
    (S.commonEndPhase.of_dvd (Int.natCast_dvd_natCast.mpr hM)) v
  have hn := hNested 0
  change lower ≤ (C v).lower 0 ∧ (C v).lower 0 ≤ (C v).upper 0 ∧ (C v).upper 0 ≤ upper at hn
  rw [max_eq_right hn.1, min_eq_right hn.2.2] at hPh
  exact ⟨hNested, hPh.1.trans hPhase, hPh.2.trans hPhase⟩

end ContinuousRectangleTilings.PrivateWrapper

end

/-! The actual spine cells retain the selected positive clearance from
its whole foreign catalogue, including both shortened spine ends. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes TerminalEscapePartition SparseDetours

theorem SelectedPlacement.cells_separated_from_foreign {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K mesh width mesh gap margin length q y level spineY)
    (left right : ℤ) (hLeft : leftEdge B margin ≤ left) (hRight : right ≤ rightEdge B margin)
    (r : ι) (hr : r ∈ J) (hOther : ∀ i, r ≠ own i) :
    ∀ v, (cell mesh T q y start height level length left right spineY v).SeparatedBy (R r) (gap : ℤ) := by
  intro v
  cases v with
  | inl p =>
    obtain ⟨k, hk⟩ := TerminalEscapePartition.primitive_coarse_bounds mesh (T p.1) (q p.1) (y p.1)
      (fun j => (S.sourceInside p.1 j).2.1) p.2.val
    refine (S.native.localProtected p.1 (Finset.mem_univ _) r hr (hOther p.1) k).mono_endpoints ?_
    intro j
    exact Fin.cases ⟨le_rfl, le_rfl⟩ hk j
  | inr v =>
    rcases v with i | i | u
    · exact S.native.columnRod i (Finset.mem_univ _) r hr (columnStart start level i)
        (columnHeight start height level length i)
    · exact S.stemsProtected i r hr
    · apply (S.spineProtected r hr).mono_endpoints
      intro j
      refine Fin.cases ⟨le_rfl, le_rfl⟩ (fun k => ?_) j
      fin_cases k
      · exact ⟨hLeft, hRight⟩
      · exact ⟨le_rfl, le_rfl⟩

end ContinuousRectangleTilings.PrivateWrapper

end

/-! A continuing rod keeps its transverse period in each actual phase cap. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.phaseNormalClip_charge_zero_of_transverse {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (E : HalfOpenLatticeBox 3) (axis helper : Fin 3) (hNe : helper ≠ axis)
    (hE : ∀ j, E.lower j ≤ E.upper j) (hPeriod : (M : ℤ) ∣ E.upper helper - E.lower helper)
    (start finish : ℤ) :
    finiteRegionCharge P (phaseNormalClip E axis start finish).finsetCells = 0 := by
  let R := phaseNormalClip E axis start finish
  by_cases he : R.lower axis ≤ R.upper axis
  · have hShape (j : Fin 3) : R.lower j ≤ R.upper j := by
      by_cases hj : j = axis
      · subst j
        exact he
      · simpa [R, phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hE j
    exact hP.finiteRegionCharge_periodicSide_three M hM R hShape helper
      (by simpa [R, phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hNe] using hPeriod)
  · have hEmpty : R.finsetCells = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h := (R.mem_finsetCells_iff u).mp hu axis
      exact he (h.1.trans h.2.le)
    change finiteRegionCharge P R.finsetCells = 0
    simp [hEmpty, finiteRegionCharge]

theorem TwoAxisCondition.phaseCaps_inter_continuing_charge_zero {P : Finset (Box 3)} {ι : Type}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (A : HalfOpenLatticeBox 3) (axis : Fin 3) (lo hi : ℤ)
    (hSpan : lo ≤ hi)
    (I : Finset ι) (E : ι → HalfOpenLatticeBox 3) (helper : ι → Fin 3)
    (hE : ∀ i ∈ I, (E i).IsNestedIn A)
    (hPeriod : ∀ i ∈ I, helper i ≠ axis ∧ (M : ℤ) ∣ (E i).upper (helper i) - (E i).lower (helper i))
    (hPair : (I : Set ι).PairwiseDisjoint fun i => (E i).finsetCells)
    (middle : Finset (Site 3))
    (hMiddle : Disjoint middle (I.biUnion fun i => (E i).finsetCells)) :
    finiteRegionCharge P ((phaseCapCells A axis lo hi ∪ middle) ∩ I.biUnion fun i => (E i).finsetCells) = 0 := by
  let F := I.biUnion fun i => (E i).finsetCells
  let cap := fun s t => (A.axisSlab axis s t).finsetCells
  have hRead (s t : ℤ) : cap s t ∩ F = I.biUnion (fun i => (phaseNormalClip (E i) axis s t).finsetCells) := by
    ext u
    simp only [cap, F, Finset.mem_inter, Finset.mem_biUnion, mem_phaseNormalClip, A.mem_axisSlab_finsetCells]
    constructor
    · rintro ⟨⟨hl, ht, _⟩, i, hi, hu⟩
      exact ⟨i, hi, hu, hl, ht⟩
    · rintro ⟨i, hi, hu, hl, ht⟩
      have h := (A.mem_finsetCells_iff u).mp ((hE i hi).finsetCells_subset hu)
      exact ⟨⟨hl, ht, fun j _ => h j⟩, i, hi, hu⟩
  have hSide (s t : ℤ) : finiteRegionCharge P (cap s t ∩ F) = 0 := by
    rw [hRead, finiteRegionCharge_biUnion_disjoint]
    · apply Finset.sum_eq_zero
      intro i hi
      exact hP.phaseNormalClip_charge_zero_of_transverse M hM (E i) axis (helper i) (hPeriod i hi).1
        (fun j => (hE i hi j).2.1) (hPeriod i hi).2 s t
    · intro i hi j hj hne
      apply (hPair hi hj hne).mono
      · exact fun u hu => ((mem_phaseNormalClip _ _ _ _ _).mp hu).1
      · exact fun u hu => ((mem_phaseNormalClip _ _ _ _ _).mp hu).1
  have hSep : Disjoint (cap (A.lower axis) lo ∩ F) (cap hi (A.upper axis) ∩ F) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h := (A.mem_axisSlab_finsetCells axis (A.lower axis) lo u).mp (Finset.mem_inter.mp hu).1
    have h' := (A.mem_axisSlab_finsetCells axis hi (A.upper axis) u).mp (Finset.mem_inter.mp hv).1
    omega
  have hEq : (phaseCapCells A axis lo hi ∪ middle) ∩ F = (cap (A.lower axis) lo ∩ F) ∪ (cap hi (A.upper axis) ∩ F) := by
    ext u
    simp only [phaseCapCells, cap, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(hl | hh) | hm, hF⟩
      · exact Or.inl ⟨hl, hF⟩
      · exact Or.inr ⟨hh, hF⟩
      · exact (Finset.disjoint_left.mp hMiddle hm hF).elim
    · rintro (⟨hl, hF⟩ | ⟨hh, hF⟩)
      · exact ⟨Or.inl (Or.inl hl), hF⟩
      · exact ⟨Or.inl (Or.inr hh), hF⟩
  change finiteRegionCharge P ((phaseCapCells A axis lo hi ∪ middle) ∩ F) = 0
  rw [hEq, finiteRegionCharge_union _ _ _ hSep, hSide, hSide, add_zero]

end ContinuousRectangleTilings

end

/-! Read the filled literal spine as the projected wrapper and as its
exact all-slice exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical
open TerminalEscapes

theorem TwoAxisCondition.complete_wholeNativeSpine_three {P : Finset (Box 3)}
    {ζ κ σ ι : Type} [Fintype ζ] [Fintype κ] [Fintype σ]
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (A : HalfOpenLatticeBox 3) (lo hi : ℤ) (hA : ∀ j, A.lower j ≤ A.upper j)
    (hLo : A.lower 0 ≤ lo) (hSpan : lo ≤ hi) (hHi : hi ≤ A.upper 0) (hPhase : hi ≡ lo [ZMOD (M : ℤ)])
    (spine : ζ → HalfOpenLatticeBox 3) (native : κ → HalfOpenLatticeBox 3)
    (relay : σ → Fin 4 → HalfOpenLatticeBox 3)
    (hCore : ∀ i, (spine i).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (spine i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (spine i).upper 0 ≡ lo [ZMOD (M : ℤ)])
    (hNative : ∀ i, (native i).IsNestedIn A ∧
      max lo ((native i).lower 0) ≤ min hi ((native i).upper 0) ∧
      max lo ((native i).lower 0) ≡ lo [ZMOD (M : ℤ)] ∧ min hi ((native i).upper 0) ≡ lo [ZMOD (M : ℤ)])
    (hRelay : ∀ i v, (relay i v).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (relay i v).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (relay i v).upper 0 ≡ lo [ZMOD (M : ℤ)])
    (I : Finset ι) (E : ι → HalfOpenLatticeBox 3) (helper : ι → Fin 3)
    (hE : ∀ i ∈ I, (E i).IsNestedIn A)
    (hEPeriod : ∀ i ∈ I, helper i ≠ 0 ∧ (M : ℤ) ∣ (E i).upper (helper i) - (E i).lower (helper i))
    (hEPair : (I : Set ι).PairwiseDisjoint fun i => (E i).finsetCells)
    (ordinary : Finset (Site 3)) (old nativeOutput : κ → Finset (Site 3))
    (corner capOutput : σ → Finset (Site 3)) :
    let W := wholeNativeSpineCell spine native relay lo hi
    let arena := Finset.univ.biUnion (fun i => (spine i).finsetCells)
    let nativeCells := fun i => (native i).finsetCells
    let natives := Finset.univ.biUnion nativeCells
    let relayCells := fun i => Finset.univ.biUnion (fun v => (relay i v).finsetCells)
    let tails := Finset.univ.biUnion relayCells
    let middle := Finset.univ.biUnion (fun i => (W i).finsetCells)
    let outside := I.biUnion (fun i => (E i).finsetCells)
    let caps := phaseCapCells A 0 lo hi
    let wrapper := caps ∪ middle
    let physical := Finset.univ.biUnion old
    let output := Sum.elim nativeOutput capOutput
    let view (z : ℤ) (U : Finset (Site 3)) := (tailLatticeBox A).cells \ {p | liftSite z p ∈ U}
    Disjoint arena (natives ∪ tails) → Disjoint (arena ∪ (natives ∪ tails)) outside →
    finiteRegionCharge P (A.finsetCells \ physical) = 0 →
    ordinary ∪ Finset.univ.biUnion corner = caps \ (outside ∪ natives) →
    Disjoint ordinary (Finset.univ.biUnion corner) →
    FiniteRegionTiling P ordinary →
    (Pairwise fun i j : κ ⊕ σ => Disjoint (Sum.elim nativeCells relayCells i) (Sum.elim nativeCells relayCells j)) →
    (Pairwise fun i j => Disjoint (corner i) (corner j)) →
    (∀ i, old i ⊆ nativeCells i) →
    (∀ i, FiniteRegionTiling P ((nativeCells i \ old i) ∪ nativeOutput i)) →
    (∀ i, FiniteRegionTiling P ((corner i ∪ relayCells i) ∪ capOutput i)) →
    (∀ i, output i ⊆ arena) → (Pairwise fun i j => Disjoint (output i) (output j)) →
    (finiteRegionCharge P (arena \ Finset.univ.biUnion output) = 0 →
      FiniteRegionTiling P (arena \ Finset.univ.biUnion output)) →
    (∀ z, RegionPathConnected LatticeUnitAdjacent (view z (arena ∪ (natives ∪ tails))) ∧
      (view z (arena ∪ (natives ∪ tails))).Nonempty) →
    (∀ i, (W i).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (W i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (W i).upper 0 ≡ lo [ZMOD (M : ℤ)]) ∧
    physical ⊆ wrapper ∧ physical ⊆ A.finsetCells ∧
    FiniteRegionTiling P ((wrapper \ physical) \ outside) ∧
    ∀ z, lo ≤ z → z < hi → RegionPathConnected LatticeUnitAdjacent (view z middle) ∧ (view z middle).Nonempty := by
  intro W arena nativeCells natives relayCells tails middle outside caps wrapper physical output view
    hApart hAvoid hZero hCover hOrdDis hOrd hPair hCornerPair hOld hLocal hCap hOut hOutPair hFill hPath
  obtain ⟨hW, hMid, hWrap⟩ := wholeNativeSpineCatalogue_readback A lo hi hLo hSpan hHi
    spine native relay M hCore hNative hRelay
  change middle = arena ∪ (natives.filter (fun z => lo ≤ z 0 ∧ z 0 < hi) ∪ tails) at hMid
  change wrapper = caps ∪ (arena ∪ (natives ∪ tails)) at hWrap
  have hArena : arena ⊆ middle := by
    rw [hMid]
    exact Finset.subset_union_left
  have hTails : tails ⊆ middle := by
    rw [hMid]
    exact Finset.subset_union_right.trans Finset.subset_union_right
  have hMiddle : middle ⊆ arena ∪ (natives ∪ tails) := by
    rw [hMid]
    exact Finset.union_subset_union Finset.Subset.rfl
      (Finset.union_subset_union (Finset.filter_subset _ _) Finset.Subset.rfl)
  have hForeign := hP.phaseCaps_inter_continuing_charge_zero M hM A 0 lo hi hSpan I E helper hE hEPeriod
    hEPair middle (hAvoid.mono_left hMiddle)
  have hPhysNative : physical ⊆ natives := by
    intro u hu
    obtain ⟨i, _, ho⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hOld i ho⟩
  have hPhys : physical ⊆ wrapper := by
    rw [hWrap]
    exact hPhysNative.trans (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have hPhysA : physical ⊆ A.finsetCells := by
    intro u hu
    obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp (hPhysNative hu)
    exact (hNative i).1.finsetCells_subset he
  have hPositive := hP.close_wholeNativePhaseCapSpine_three M hM A lo hi hA hLo hSpan hHi hPhase
    Finset.univ W (fun i _ => (hW i).1) (fun i _ => (hW i).2) arena outside ordinary
    nativeCells old nativeOutput corner relayCells capOutput hWrap hArena hTails hApart hAvoid hZero hForeign
    hCover hOrdDis hOrd hPair hCornerPair hOld hLocal hCap hOut hOutPair hFill
  refine ⟨hW, hPhys, hPhysA, hPositive, ?_⟩
  intro z hlo hhi
  have he : view z middle = view z (arena ∪ (natives ∪ tails)) := by
    rw [hMid]
    ext p
    have hL : liftSite z p 0 = z := rfl
    change (p ∈ (tailLatticeBox A).cells ∧ liftSite z p ∉ arena ∪ (natives.filter _ ∪ tails)) ↔
      (p ∈ (tailLatticeBox A).cells ∧ liftSite z p ∉ arena ∪ (natives ∪ tails))
    simp only [Finset.mem_union, Finset.mem_filter, hL, hlo, hhi, and_self, and_true]
  exact he.symm ▸ hPath z

end ContinuousRectangleTilings

end

/-! Fill the chosen spine, then read the same finite catalogue for the
two phase cuts, the original fine lateral cuts, and continuing rods. -/

set_option autoImplicit false
set_option maxHeartbeats 7800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes TerminalEscapePartition SparseDetours
open scoped Classical



theorem TwoAxisCondition.positivePhaseSpine_of_selectedMixedCollector
    {P : Finset (Box 3)} {κ σ ι ν : Type} [Fintype κ] [Fintype σ]
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2) (lo hi phase0 : ℤ) (phase : Site 3)
    (hA : ∀ j, A.lower j ≤ A.upper j) (hLo : A.lower 0 ≤ lo) (hSpan : lo ≤ hi) (hHi : hi ≤ A.upper 0)
    (hPhase : hi ≡ lo [ZMOD (M : ℤ)]) (hPhase0 : phase0 ≡ lo [ZMOD (M : ℤ)])
    (mesh : ℕ+) (fine : ℕ) (hMesh : (M : ℕ) ∣ (mesh : ℕ)) (hFine : fine ∣ (mesh : ℕ))
    (hB : B.IsNestedIn (tailLatticeBox A))
    (hWalls : ∀ j : Fin 2, (fine : ℤ) ≤ B.lower j - A.lower j.succ ∧
      (fine : ℤ) ≤ A.upper j.succ - B.upper j)
    (hBPhase : ∀ j : Fin 2, B.lower j ≡ phase j.succ [ZMOD (fine : ℤ)] ∧
      B.upper j ≡ phase j.succ [ZMOD (fine : ℤ)])
    (J : Finset ι) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ ⊕ σ → ι)
    (T : κ ⊕ σ → HalfOpenLatticeBox 2) (q : κ ⊕ σ → Site 2) (y start : κ ⊕ σ → ℤ)
    (height : κ ⊕ σ → ℕ) (N K width gap margin length : ℕ) (level left right spineY : ℤ)
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lo hi phase0
      N K mesh width mesh gap margin length q y level spineY)
    (hLeft : B.lower 0 ≤ left) (hRight : right ≤ B.upper 0) (hSpine : (mesh : ℤ) ≤ right - left)
    (hHeight : ∀ i, (mesh : ℕ) ≤ height i) (hLength : (mesh : ℕ) ≤ length) (hGap : (mesh : ℕ) ≤ gap)
    (hSource : ∀ i, lo ≤ start i ∧ start i + (height i : ℤ) ≤ hi)
    (hSourcePhase : ∀ i, start i ≡ phase0 [ZMOD (M : ℤ)] ∧
      start i + (height i : ℤ) ≡ phase0 [ZMOD (M : ℤ)])
    (hLive : ∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
      (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j -
        (primitive mesh (T i) (q i) (y i) v).lower j)
    (native : κ → HalfOpenLatticeBox 3) (relay : σ → Fin 4 → HalfOpenLatticeBox 3)
    (nativeProducer : κ → LiteralProducer (tailLatticeBox A))
    (capProducer : σ → LiteralProducer (tailLatticeBox A))
    (I : Finset ν) (E : ν → HalfOpenLatticeBox 3) (helper : ν → Fin 3)
    (hE : ∀ i ∈ I, (E i).IsNestedIn A)
    (hEPeriod : ∀ i ∈ I, helper i ≠ 0 ∧ (M : ℤ) ∣ (E i).upper (helper i) - (E i).lower (helper i))
    (hEPair : (I : Set ν).PairwiseDisjoint fun i => (E i).finsetCells)
    (ordinary : Finset (Site 3)) (old nativeOutput : κ → Finset (Site 3))
    (corner capOutput : σ → Finset (Site 3)) :
    let spine := PrivateWrapper.cell mesh T q y start height level length left right spineY
    let arena := PrivateWrapper.arena mesh T q y start height level length left right spineY
    let producer := Sum.elim nativeProducer capProducer
    let family := Sum.elim (fun i => (native i).finsetCells)
      (fun i => Finset.univ.biUnion fun v => (relay i v).finsetCells)
    let others := I.biUnion (fun r => (E r).finsetCells)
    let output := Sum.elim nativeOutput capOutput
    let physical := Finset.univ.biUnion old
    let W := wholeNativeSpineCell spine native relay lo hi
    (∀ v, HasRegularEndpoints B mesh (tailLatticeBox (spine v))) →
    (∀ u ∈ arena, lo ≤ u 0 ∧ u 0 < hi) →
    Disjoint arena (J.biUnion fun r => (R r).finsetCells) →
    others ⊆ J.biUnion (fun r => (R r).finsetCells) →
    (∀ i r, r ∈ I → Disjoint (producer i).cells (E r).finsetCells) →
    (∀ i, (producer i).cells = family i) →
    (∀ i Q, Q ∈ (producer i).registry → ∃ r ∈ J, R r = Q) →
    (∀ i j, i ≠ j → ∀ Q ∈ (producer i).registry, ∀ U ∈ (producer j).registry, Q.SeparatedBy U 1) →
    (∀ z, RegionPathConnected LatticeUnitAdjacent
      ((tailLatticeBox A).cells \ {p | liftSite z p ∈ arena ∪ Finset.univ.biUnion (fun i => (producer i).cells)}) ∧
      ((tailLatticeBox A).cells \ {p | liftSite z p ∈ arena ∪ Finset.univ.biUnion (fun i => (producer i).cells)}).Nonempty) →
    (∀ i, (native i).IsNestedIn A ∧
      max lo ((native i).lower 0) ≤ min hi ((native i).upper 0) ∧
      max lo ((native i).lower 0) ≡ lo [ZMOD (M : ℤ)] ∧ min hi ((native i).upper 0) ≡ lo [ZMOD (M : ℤ)]) →
    (∀ i v, (relay i v).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (relay i v).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (relay i v).upper 0 ≡ lo [ZMOD (M : ℤ)]) →
    (∀ i j, j ≠ 0 →
      (native i).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine ∧
      (native i).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine) →
    (∀ i v j, j ≠ 0 →
      (relay i v).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine ∧
      (relay i v).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine) →
    finiteRegionCharge P (A.finsetCells \ physical) = 0 →
    ordinary ∪ Finset.univ.biUnion corner = phaseCapCells A 0 lo hi \
      (others ∪ Finset.univ.biUnion (fun i => (native i).finsetCells)) →
    Disjoint ordinary (Finset.univ.biUnion corner) → FiniteRegionTiling P ordinary →
    (Pairwise fun i j => Disjoint (corner i) (corner j)) →
    (∀ i, old i ⊆ (native i).finsetCells) →
    (∀ i, FiniteRegionTiling P (((native i).finsetCells \ old i) ∪ nativeOutput i)) →
    (∀ i, FiniteRegionTiling P ((corner i ∪ Finset.univ.biUnion (fun v => (relay i v).finsetCells)) ∪ capOutput i)) →
    (∀ i, output i ⊆ arena) → (Pairwise fun i j => Disjoint (output i) (output j)) →
    (finiteRegionCharge P (arena \ Finset.univ.biUnion output) = 0 →
      FiniteRegionTiling P (arena \ Finset.univ.biUnion output)) →
    PositivePhaseSpine P A lo hi M fine phase physical others W := by
  intro spine arena producer family others output physical W hGrid hRange hApart hOthers hSep hCells hRegistry hPair
    hPath hNative hRelay hNativeGrid hRelayGrid hZero hCover hOrdDis hOrd hCornerPair hOld hLocal hCap hOut hOutPair hFill
  have hF : Finset.univ.biUnion (fun i => (producer i).cells) =
      (Finset.univ.biUnion fun i => (native i).finsetCells) ∪
        Finset.univ.biUnion (fun i => Finset.univ.biUnion fun v => (relay i v).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, hCells]
    constructor
    · rintro ⟨i | i, h⟩
      · exact Or.inl ⟨i, h⟩
      · obtain ⟨v, hv⟩ := Finset.mem_biUnion.mp h |>.imp (fun v hv => hv.2)
        exact Or.inr ⟨i, v, hv⟩
    · rintro (⟨i, h⟩ | ⟨i, v, h⟩)
      · exact ⟨.inl i, h⟩
      · exact ⟨.inr i, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, h⟩⟩
  have hFA : Disjoint arena (Finset.univ.biUnion fun i => (producer i).cells) := by
    apply hApart.mono_right
    intro u hu
    obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨Q, hQ, hu⟩ := Finset.mem_biUnion.mp ((producer i).cells_subset_registry hu)
    obtain ⟨r, hr, he⟩ := hRegistry i Q hQ
    exact Finset.mem_biUnion.mpr ⟨r, hr, he.symm ▸ hu⟩
  have hFO : Disjoint (Finset.univ.biUnion fun i => (producer i).cells) others := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨r, hr, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hSep i r hr) hu hv
  have hFP : Pairwise fun i j => Disjoint (family i) (family j) := by
    intro i j hij
    rw [← hCells i, ← hCells j]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨Q, hQ, hu⟩ := Finset.mem_biUnion.mp ((producer i).cells_subset_registry hu)
    obtain ⟨U, hU, hv⟩ := Finset.mem_biUnion.mp ((producer j).cells_subset_registry hv)
    exact Finset.disjoint_left.mp ((hPair i j hij Q hQ U hU).disjoint_finsetCells (by decide)) hu hv
  rw [hF] at hFA hFO hPath
  have hClear := Finset.disjoint_union_left.mpr ⟨hApart.mono_right hOthers, hFO⟩
  have hCore := S.selectedSpineCells_normal_phases A M hMesh hPhase0 left right hLeft hRight hB hSpine
    hHeight hLength hGap hSource hSourcePhase hLive hRange
  obtain ⟨hNormal, hPhys, hPhysA, hPositive, hSlice⟩ :=
    hP.complete_wholeNativeSpine_three M hM A lo hi hA hLo hSpan hHi hPhase spine native relay
      hCore hNative hRelay I E helper hE hEPeriod hEPair ordinary old nativeOutput corner capOutput
      hFA hClear hZero hCover hOrdDis hOrd hFP hCornerPair hOld hLocal hCap hOut hOutPair hFill hPath
  exact ⟨hNormal, wholeNativeSpineCatalogue_fineGrid A B lo hi phase spine native relay mesh fine
    (fun j => (hB j).2.1) hWalls hBPhase hFine hGrid hNativeGrid hRelayGrid,
    hPhys, hPhysA, hPositive, hSlice⟩

end ContinuousRectangleTilings

end

/-! Restore the positive space inside grouped held rooms and retain the
actual clearance of each member of the selected phase spine. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem PrivateWrapper.SelectedPlacement.wholeNativeSpine_separated_foreign
    {κ σ ι υ : Type} [Fintype κ] {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2}
    {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {start : κ → ℤ} {height : κ → ℕ} {B : HalfOpenLatticeBox 2}
    {lo hi phase : ℤ} {N K width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lo hi phase
      N K mesh width mesh gap margin length q y level spineY)
    (left right : ℤ) (hLeft : PrivateWrapper.leftEdge B margin ≤ left)
    (hRight : right ≤ PrivateWrapper.rightEdge B margin)
    (native : υ → HalfOpenLatticeBox 3) (relay : σ → Fin 4 → HalfOpenLatticeBox 3)
    (r : ι) (hr : r ∈ J) (hOther : ∀ i, r ≠ own i) (g : ℤ) (hg : g ≤ (gap : ℤ))
    (hNative : ∀ i, (native i).SeparatedBy (R r) g)
    (hRelay : ∀ i v, (relay i v).SeparatedBy (R r) g) :
    let spine := PrivateWrapper.cell mesh T q y start height level length left right spineY
    ∀ v, (wholeNativeSpineCell spine native relay lo hi v).SeparatedBy (R r) g := by
  intro spine v
  rcases v with v | (i | ⟨i, v⟩)
  · exact (S.cells_separated_from_foreign left right hLeft hRight r hr hOther v).weaken_gap hg
  · change (phaseNormalClip (native i) 0 lo hi).SeparatedBy (R r) g
    apply (hNative i).mono_endpoints
    intro j
    by_cases hj : j = 0
    · subst j
      simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro (le_max_right lo ((native i).lower 0)) (min_le_right hi ((native i).upper 0))
    · simp only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, le_refl, and_self]
  · exact hRelay i v

end ContinuousRectangleTilings

end

/-! Actual native and continuing reservations retain the coalesced
near-wall cuts of the cap grid. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem fullNative_mem_insetCapCuts {A B R : HalfOpenLatticeBox 2} (phase : Site 2) (mesh : ℕ)
    (hR : R.IsNestedIn A)
    (hNear : ∀ j, B.lower j - A.lower j < ((2 * mesh : ℕ) : ℤ) ∧ A.upper j - B.upper j < ((2 * mesh : ℕ) : ℤ))
    (hWidth : ∀ j, ((3 * mesh : ℕ) : ℤ) ≤ R.upper j - R.lower j)
    (hWall : ∀ j, (R.lower j = A.lower j ∨ ((3 * mesh : ℕ) : ℤ) ≤ R.lower j - A.lower j) ∧
      (R.upper j = A.upper j ∨ ((3 * mesh : ℕ) : ℤ) ≤ A.upper j - R.upper j))
    (hGrid : ∀ j, R.lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh ∧
      R.upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh) :
    ∀ j, R.lower j ∈ insetPhaseCapCuts A B phase mesh j ∧ R.upper j ∈ insetPhaseCapCuts A B phase mesh j := by
  intro j
  have hw := hWidth j
  have hIn := hR j
  constructor
  · apply mem_insetPhaseCapCuts_of_wall_or_margin A B phase mesh j _ (hNear j).1 (hNear j).2 (hGrid j).1
    exact (hWall j).1.imp_right (fun hl => Or.inr ⟨by omega, by omega⟩)
  · apply mem_insetPhaseCapCuts_of_wall_or_margin A B phase mesh j _ (hNear j).1 (hNear j).2 (hGrid j).2
    exact Or.inr ((hWall j).2.imp_right (fun hu => ⟨by omega, by omega⟩))

theorem activeContinuing_mem_insetCapCuts (A R : HalfOpenLatticeBox 3)
    (B : HalfOpenLatticeBox 2) (phase : Site 2) (mesh : ℕ) (hMesh : 0 < mesh) (own : Fin 3)
    (hActive : R.lower 0 ≤ A.lower 0 ∨ A.upper 0 ≤ R.upper 0)
    (hGuard : ∀ j ≠ own,
      A.lower j + ((3 * mesh : ℕ) : ℤ) ≤ R.lower j ∧ R.upper j + ((3 * mesh : ℕ) : ℤ) ≤ A.upper j)
    (hOrder : ∀ j, R.lower j ≤ R.upper j)
    (hNear : ∀ j : Fin 2, B.lower j - A.lower j.succ < ((2 * mesh : ℕ) : ℤ) ∧
      A.upper j.succ - B.upper j < ((2 * mesh : ℕ) : ℤ))
    (hGrid : ∀ j : Fin 2, R.lower j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (phase j) mesh ∧
      R.upper j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (phase j) mesh) :
    ∀ j : Fin 2, (tailLatticeBox R).lower j ∈ insetPhaseCapCuts (tailLatticeBox A) B phase mesh j ∧
      (tailLatticeBox R).upper j ∈ insetPhaseCapCuts (tailLatticeBox A) B phase mesh j := by
  have hOwn : own = 0 := by
    by_contra hn
    have ht := hGuard 0 (Ne.symm hn)
    have hc : (0 : ℤ) < ((3 * mesh : ℕ) : ℤ) := Int.natCast_pos.mpr (by omega)
    rcases hActive with h | h <;> omega
  subst own
  intro j
  have hh := hGuard j.succ j.succ_ne_zero
  have hw := hOrder j.succ
  constructor
  · apply mem_insetPhaseCapCuts_of_wall_or_margin (tailLatticeBox A) B phase mesh j _
      (hNear j).1 (hNear j).2 (hGrid j).1
    exact Or.inr (Or.inr ⟨hh.1, by
      change R.lower j.succ + ((3 * mesh : ℕ) : ℤ) ≤ A.upper j.succ
      omega⟩)
  · apply mem_insetPhaseCapCuts_of_wall_or_margin (tailLatticeBox A) B phase mesh j _
      (hNear j).1 (hNear j).2 (hGrid j).2
    exact Or.inr (Or.inr ⟨hh.1.trans hw, hh.2⟩)

end ContinuousRectangleTilings

/-! The two actual phase caps see precisely the full native and continuing
reservations. The registry uses disjoint tags for the two sources. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem mixedPhaseCapReserve_readback {κ ι : Type} [Fintype κ]
    (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2) (lo hi : ℤ)
    (hLo : A.lower 0 ≤ lo) (hHi : hi ≤ A.upper 0)
    (phase : Site 2) (mesh : ℕ) (hMesh : 0 < mesh)
    (native : κ → HalfOpenLatticeBox 3) (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3) (own : ι → Fin 3)
    (hNative : ∀ i, (native i).IsNestedIn A)
    (hForeign : ∀ i ∈ J, (foreign i).IsNestedIn A)
    (hNear : ∀ j : Fin 2, B.lower j - A.lower j.succ < ((2 * mesh : ℕ) : ℤ) ∧
      A.upper j.succ - B.upper j < ((2 * mesh : ℕ) : ℤ))
    (hWidth : ∀ i (j : Fin 2), ((3 * mesh : ℕ) : ℤ) ≤ (native i).upper j.succ - (native i).lower j.succ)
    (hWall : ∀ i (j : Fin 2),
      ((native i).lower j.succ = A.lower j.succ ∨ ((3 * mesh : ℕ) : ℤ) ≤ (native i).lower j.succ - A.lower j.succ) ∧
      ((native i).upper j.succ = A.upper j.succ ∨ ((3 * mesh : ℕ) : ℤ) ≤ A.upper j.succ - (native i).upper j.succ))
    (hGuard : ∀ i ∈ J, ∀ j ≠ own i,
      A.lower j + ((3 * mesh : ℕ) : ℤ) ≤ (foreign i).lower j ∧ (foreign i).upper j + ((3 * mesh : ℕ) : ℤ) ≤ A.upper j) :
    let I := (Finset.univ : Finset κ).disjSum J
    let R := Sum.elim native foreign
    let U := tailLatticeBox A
    let cap := fun b => inwardCapPrism (phaseCapSideCut lo hi b) (phaseCapSideDepth A lo hi b) (!b) U
    (∀ i ∈ I, ∀ j : Fin 2,
      (R i).lower j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (phase j) mesh ∧
      (R i).upper j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (phase j) mesh) →
    (∀ i ∈ I, (((R i).upper 0 ≤ A.lower 0 ∨ lo ≤ (R i).lower 0) ∨
        (R i).lower 0 ≤ A.lower 0 ∧ lo ≤ (R i).upper 0) ∧
      (((R i).upper 0 ≤ hi ∨ A.upper 0 ≤ (R i).lower 0) ∨
        (R i).lower 0 ≤ hi ∧ A.upper 0 ≤ (R i).upper 0)) →
    (∀ b : Bool, ∀ i ∈ I, ((R i).upper 0 ≤ (cap b).lower 0 ∨ (cap b).upper 0 ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ (cap b).lower 0 ∧ (cap b).upper 0 ≤ (R i).upper 0) ∧
    (∀ b : Bool, ∀ i ∈ I, (R i).lower 0 ≤ (cap b).lower 0 → (cap b).upper 0 ≤ (R i).upper 0 →
      ∀ j, (tailLatticeBox (R i)).lower j ∈ insetPhaseCapCuts U B phase mesh j ∧
        (tailLatticeBox (R i)).upper j ∈ insetPhaseCapCuts U B phase mesh j) ∧
    I.biUnion (fun i => (R i).finsetCells) =
      (J.biUnion fun i => (foreign i).finsetCells) ∪ Finset.univ.biUnion (fun i => (native i).finsetCells) := by
  intro I R U cap hGrid hShape
  have hCap (b : Bool) : cap b = if b then A.axisSlab 0 hi (A.upper 0) else A.axisSlab 0 (A.lower 0) lo :=
    phaseCapSide_box_eq_slab A lo hi hLo hHi b
  constructor
  · intro b i hiI
    rw [hCap]
    cases b
    · exact (hShape i hiI).1
    · exact (hShape i hiI).2
  constructor
  · intro b i hiI hL hU
    cases i with
    | inl i =>
      exact fullNative_mem_insetCapCuts phase mesh (fun j => hNative i j.succ) hNear (hWidth i) (hWall i)
        (hGrid (.inl i) hiI)
    | inr i =>
      have hiJ : i ∈ J := Finset.inr_mem_disjSum.mp hiI
      have hActive : (foreign i).lower 0 ≤ A.lower 0 ∨ A.upper 0 ≤ (foreign i).upper 0 := by
        rw [hCap] at hL hU
        cases b
        · exact Or.inl hL
        · exact Or.inr hU
      exact activeContinuing_mem_insetCapCuts A (foreign i) B phase mesh hMesh (own i) hActive
        (hGuard i hiJ) (fun j => (hForeign i hiJ j).2.1) hNear (hGrid (.inr i) hiI)
  · ext u
    simp only [I, R, Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i | i, hi, hu⟩
      · exact Or.inr ⟨i, hu⟩
      · exact Or.inl ⟨i, Finset.inr_mem_disjSum.mp hi, hu⟩
    · rintro (⟨i, hi, hu⟩ | ⟨i, hu⟩)
      · exact ⟨.inr i, Finset.inr_mem_disjSum.mpr hi, hu⟩
      · exact ⟨.inl i, Finset.inl_mem_disjSum.mpr (Finset.mem_univ i), hu⟩

end ContinuousRectangleTilings

end

/-! The raw projected inputs to a literal phase slot. The marked
continuing subfamily stays fixed while native and cap cells are selected. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

variable {κ ι : Type} [Fintype κ]



namespace ProjectedPhaseInputs

variable {A : HalfOpenLatticeBox 3} {raw : κ → HalfOpenLatticeBox 3}
  {J I : Finset ι} {foreign : ι → HalfOpenLatticeBox 3} {normal helper : ι → Fin 3}
  {lo hi : ℤ} {grid : Site 3} {M fine minimum physicalBound rodBound earlyGap : ℕ}
  {g transverseSize normalSize : ℤ}

theorem registered_raw_width
    (X : ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap
      g transverseSize normalSize) :
    let K := J.disjSum (Finset.univ : Finset κ)
    let R := Sum.elim foreign raw
    let axis : ι ⊕ κ → Fin 3 := Sum.elim normal (fun _ => 0)
    ∀ k ∈ K, ∀ j, j ≠ axis k → (R k).upper j - (R k).lower j ≤ ((max physicalBound rodBound : ℕ) : ℤ) := by
  intro K R axis k hk j hj
  cases k with
  | inl k =>
    exact (X.foreignWidth k (Finset.inl_mem_disjSum.mp hk) j hj).trans
      (Int.ofNat_le.mpr (le_max_right _ _))
  | inr k =>
    exact (X.rawSize k j).2.trans (Int.ofNat_le.mpr (le_max_left _ _))

theorem registered_raw_separated
    (X : ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap
      g transverseSize normalSize) :
    let K := J.disjSum (Finset.univ : Finset κ)
    let R := Sum.elim foreign raw
    ∀ i k, k ∈ K → k ≠ Sum.inr i → (raw i).SeparatedBy (R k) g := by
  intro K R i k hk hne
  cases k with
  | inl k => exact X.rawForeign i k (Finset.inl_mem_disjSum.mp hk)
  | inr k => exact X.rawPair (fun h => hne (congrArg Sum.inr h.symm))

theorem reserve_for_native {native : κ → HalfOpenLatticeBox 3} (B : HalfOpenLatticeBox 2) (hFine : 0 < fine)
    (X : ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap
      g transverseSize normalSize)
    (hNear : ∀ j : Fin 2, B.lower j - A.lower j.succ < ((2 * fine : ℕ) : ℤ) ∧
      A.upper j.succ - B.upper j < ((2 * fine : ℕ) : ℤ))
    (hNest : ∀ i, (native i).IsNestedIn A)
    (hWidth : ∀ i (j : Fin 2), ((3 * fine : ℕ) : ℤ) ≤ (native i).upper j.succ - (native i).lower j.succ)
    (hWall : ∀ i (j : Fin 2),
      ((native i).lower j.succ = A.lower j.succ ∨ ((3 * fine : ℕ) : ℤ) ≤ (native i).lower j.succ - A.lower j.succ) ∧
      ((native i).upper j.succ = A.upper j.succ ∨ ((3 * fine : ℕ) : ℤ) ≤ A.upper j.succ - (native i).upper j.succ))
    (hGrid : ∀ i (j : Fin 2),
      (native i).lower j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (grid j.succ) fine ∧
      (native i).upper j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (grid j.succ) fine)
    (hCap : ∀ i,
      (((native i).upper 0 ≤ A.lower 0 ∨ lo ≤ (native i).lower 0) ∨
        (native i).lower 0 ≤ A.lower 0 ∧ lo ≤ (native i).upper 0) ∧
      (((native i).upper 0 ≤ hi ∨ A.upper 0 ≤ (native i).lower 0) ∨
        (native i).lower 0 ≤ hi ∧ A.upper 0 ≤ (native i).upper 0)) :
    let H := (Finset.univ : Finset κ).disjSum I
    let R := Sum.elim native foreign
    let cap := fun b => inwardCapPrism (phaseCapSideCut lo hi b) (phaseCapSideDepth A lo hi b) (!b) (tailLatticeBox A)
    (∀ b : Bool, ∀ i ∈ H, ((R i).upper 0 ≤ (cap b).lower 0 ∨ (cap b).upper 0 ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ (cap b).lower 0 ∧ (cap b).upper 0 ≤ (R i).upper 0) ∧
    (∀ b : Bool, ∀ i ∈ H, (R i).lower 0 ≤ (cap b).lower 0 → (cap b).upper 0 ≤ (R i).upper 0 →
      ∀ j, (tailLatticeBox (R i)).lower j ∈ insetPhaseCapCuts (tailLatticeBox A) B (fun j => grid j.succ) fine j ∧
        (tailLatticeBox (R i)).upper j ∈ insetPhaseCapCuts (tailLatticeBox A) B (fun j => grid j.succ) fine j) ∧
    H.biUnion (fun i => (R i).finsetCells) =
      (I.biUnion fun i => (foreign i).finsetCells) ∪ Finset.univ.biUnion (fun i => (native i).finsetCells) := by
  have hG (r : ι) (hr : r ∈ I) (j : Fin 3) (hj : j ≠ normal r) :
      A.lower j + ((3 * fine : ℕ) : ℤ) ≤ (foreign r).lower j ∧
        (foreign r).upper j + ((3 * fine : ℕ) : ℤ) ≤ A.upper j := by
    have hh := X.foreignWalls r (X.continuingSub hr) j hj
    push_cast at hh ⊢
    omega
  apply mixedPhaseCapReserve_readback A B lo hi X.lower X.upper (fun j => grid j.succ) fine hFine
    native I foreign normal hNest (fun r hr => X.foreignNest r (X.continuingSub hr)) hNear hWidth hWall hG
  · intro i hi j
    cases i with
    | inl i => exact hGrid i j
    | inr i => exact X.continuingCuts i (Finset.inr_mem_disjSum.mp hi) j
  · intro i hi
    cases i with
    | inl i => exact hCap i
    | inr i => exact X.continuingCap i (Finset.inr_mem_disjSum.mp hi)

end ProjectedPhaseInputs

end ContinuousRectangleTilings

end

/-! Absorb actual cap and native producer packets on their selected common
collector. The early producer gaps and packet counts can vary by type. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

theorem TwoAxisCondition.exists_alignedHeterogeneousProducerPacketFill_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount : ℕ, ∃ oldClear : ℕ, 0 < oldClear ∧
    ∀ N : ℕ, ∀ alignment : ℕ+, ∃ mesh : ℕ+, (M : ℕ) ∣ (mesh : ℕ) ∧ (alignment : ℕ) ∣ (mesh : ℕ) ∧
    ∀ {κ ι : Type} [Fintype κ] {J : Finset ι}
      {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
      {normal : ι → Fin 3} {own : κ → ι}
      {producerBox : κ → HalfOpenLatticeBox 3} {producerK producerGap : κ → ℕ}
      (X : ∀ i, ExteriorReceiver P M a (producerK i) (producerGap i) (producerBox i))
      {height : κ → ℕ}
      {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ}
      {rodCount width gap margin length : ℕ}
      {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
      (_S : PrivateWrapper.SelectedPlacement J T R normal own
        (fun i => (X i).sourceCollarStart (height i)) height B lower upper phase
        N rodCount mesh width mesh gap margin length q y level spineY),
    ∀ left right : ℤ, (mesh : ℤ) ≤ right - left →
    (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) →
    (∀ i, (mesh : ℕ) ≤ height i) → (mesh : ℕ) ≤ length → (mesh : ℕ) ≤ gap →
    (∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
      (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j - (primitive mesh (T i) (q i) (y i) v).lower j) →
    (∀ i, (X i).packet.count ≤ oldCount) →
    (∀ i, (X i).axis = 0) →
    (∀ i, a * (M : ℕ) + producerGap i ≤ (X i).height) →
    (∀ i, (X i).height ≤ height i) → (∀ i, oldClear ≤ producerGap i) →
    (∀ i j, (T i).lower j ≤ (X i).frame.frame.box.lower j.succ ∧
      (X i).frame.frame.box.upper j.succ ≤ (T i).upper j) →
    let start := fun i => (X i).sourceCollarStart (height i)
    let arena := PrivateWrapper.arena mesh T q y start height level length left right spineY
    let ports := Finset.univ.biUnion (fun i => (X i).output)
    (∀ i, (X i).output ⊆ arena) ∧
    (Pairwise fun i j => Disjoint (X i).output (X j).output) ∧
    (finiteRegionCharge P (arena \ ports) = 0 → FiniteRegionTiling P (arena \ ports)) := by
  classical
  obtain ⟨D, hD, init⟩ := hP.exists_alignedPrivateCollector_edges_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hDM
  refine ⟨minimum, hMinimum, fun a ha haM oldCount => ?_⟩
  obtain ⟨_, _, oldClear, _, hClear, init⟩ := init a ha haM oldCount (2 * (a * (M : ℕ)))
  refine ⟨oldClear, hClear, fun N alignment => ?_⟩
  obtain ⟨mesh, hMesh, hAlignment, fill⟩ := init N alignment
  refine ⟨mesh, hMesh, hAlignment, ?_⟩
  intro κ ι _ J T R normal own producerBox producerK producerGap X height B lower upper phase
    rodCount width gap margin length q y level spineY S left right hSpineWidth hColumnRange hHeight hLength hGap hLive hCount
    hAxis hDepth hOutputHeight hOutputGap hFrame start arena ports
  choose H hH using fun i => (X i).exists_sourceCollarInventory (hMinimum.trans_le ha) (hAxis i) (hDepth i)
    (height i) oldClear (hOutputHeight i) (hOutputGap i) (T i) (hFrame i)
  have hPacket (i : κ) : (X i).output ⊆ (tailPrismBox (start i) (height i) (T i)).finsetCells := by
    intro u hu
    rw [← (hH i).1] at hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    exact ((hH i).2.1 p).finsetCells_subset hp
  have hLocal (i : κ) : (tailPrismBox (start i) (height i) (T i)).finsetCells ⊆ arena := by
    exact (PrivateWrapper.nativeRoom_subset_localArena mesh T q y start height i).trans
      (PrivateWrapper.local_subset_arena mesh T q y start height level length left right spineY
        (fun it j => (S.sourceInside it j).2.1) S.sourceX i)
  refine ⟨fun i => (hPacket i).trans (hLocal i), S.port_families_pairwise_disjoint _ hPacket, ?_⟩
  have hHoleExact : (Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => (H i p).finsetCells) = ports :=
    Finset.biUnion_congr rfl (fun i _ => (hH i).1)
  have result := fill S left right hSpineWidth hColumnRange hHeight hLength hGap hLive (fun i => (X i).packet.count) H hCount
    (fun i => (hH i).2.1)
    (fun i p j => ⟨(Int.ofNat_le.mpr ha).trans ((hH i).2.2.1 p j).1,
      by simpa only [Nat.cast_mul, Nat.cast_ofNat] using ((hH i).2.2.1 p j).2⟩)
    (fun i => (hH i).2.2.2.1)
    (fun i => (hH i).2.2.2.2.1)
    (fun i => (hH i).2.2.2.2.2.1)
    (fun i => (hH i).2.2.2.2.2.2)
  rw [hHoleExact] at result
  exact result

end ContinuousRectangleTilings

end

/-! The common late collector scale and guard inequalities. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours PrivateColumnPlacement RodTerminalEscapes



theorem exists_projectedSpineLateScales (mesh : ℕ+) (frameBound rodBound N K depth earlyGap nativeBound : ℕ) :
    Nonempty (ProjectedSpineLateScales mesh frameBound rodBound N K depth earlyGap nativeBound) := by
  obtain ⟨h, g, margin, len, lat, norm, guard, lead, hMin, hDepth, hAlign, gMin, gDepth, _,
    mMin, _, mAlign, lenMin, _, lenAlign, gPos, leadFloor, leadAlign, seed, pair, col, esc, sp,
    finish, radiusRoom, back, movieRoom, nativeRoom⟩ :=
    exists_selectedProducerScalarBudget mesh frameBound rodBound N K depth earlyGap mesh mesh depth nativeBound
  exact ⟨⟨h, g, margin, len, lat, norm, guard, lead, hMin, hDepth, hAlign, gMin, gDepth, mMin, mAlign,
    lenMin, lenAlign, gPos, leadFloor, leadAlign, seed, pair, col, esc, sp, finish, radiusRoom, back, movieRoom,
    nativeRoom⟩⟩

end ContinuousRectangleTilings

end

/-! A literal cap corner and the actual selected q margin determine its
orientation and all strict wall-turn inequalities. No reflection flag is
chosen by the caller. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours
open scoped Classical











theorem literalCapCornerProducer_cells (A B C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (mesh height wide lead margin : ℕ) (upper : Bool)
    (hMesh : 0 < mesh) (hWide : 0 < wide) (hB : B.IsNestedIn A)
    (hC : ∀ j, C.lower j < C.upper j) (hNestC : C.IsNestedIn A)
    (hCorner : ∀ j, C.lower j = A.lower j ∨ C.upper j = A.upper j)
    (hWidth : ∀ j, C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hMargin : 3 * mesh ≤ margin)
    (hQ : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    (literalCapCornerProducer A B C q cut z mesh height wide lead margin upper hMesh hWide hB hC hNestC
      hCorner hWidth hMargin hQ).cells =
      Finset.univ.biUnion (fun v => (capEscapeLeadCell C q cut z height wide lead upper
        (decide (C.lower 1 = A.lower 1)) v).finsetCells) := by
  change (Finset.univ.biUnion fun v => (capEscapeLeadCell C q cut z height wide lead upper
    (!(capCornerFlip A C 1)) v).finsetCells) = _
  rw [capCornerFlip_lowerWall]

end ContinuousRectangleTilings

end

/-! Read the literal cap partition's corner geometry and active-clear
field directly into the native/cap guard package, including empty caps. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours
open scoped Classical

variable {ι : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ}
  {cut : ℤ} {capHeight : ℕ} {upper : Bool}



theorem InsetLiteralCapPartition.cornerProducer_cells
    (S : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh cut capHeight upper)
    (C : ↥S.corners) (q : Site 2) (z : ℤ) (height wide lead margin : ℕ)
    (hMesh : 0 < mesh) (hWide : 0 < wide) (hB : B.IsNestedIn (tailLatticeBox A))
    (hMargin : 3 * mesh ≤ margin)
    (hQ : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    (S.cornerProducer C q z height wide lead margin hMesh hWide hB hMargin hQ).cells =
      Finset.univ.biUnion (fun v => (capEscapeLeadCell C.val q cut z height wide lead upper
        (decide (C.val.lower 1 = A.lower 2)) v).finsetCells) := by
  exact literalCapCornerProducer_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ

theorem InsetLiteralCapPartition.cornerProducer_registry
    (S : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh cut capHeight upper)
    (C : ↥S.corners) (q : Site 2) (z : ℤ) (height wide lead margin : ℕ)
    (hMesh : 0 < mesh) (hWide : 0 < wide) (hB : B.IsNestedIn (tailLatticeBox A))
    (hMargin : 3 * mesh ≤ margin)
    (hQ : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    (S.cornerProducer C q z height wide lead margin hMesh hWide hB hMargin hQ).registry =
      Finset.univ.image (capEscapeTopologyCell C.val q cut z height wide lead upper
        (decide (C.val.lower 1 = A.lower 2))) := by
  change Finset.univ.image (capEscapeTopologyCell C.val q cut z height wide lead upper
    (!(capCornerFlip (tailLatticeBox A) C.val 1))) = _
  rw [capCornerFlip_lowerWall]
  rfl



end ContinuousRectangleTilings

end

/-! The complete cap producer, its normal lead, and its actual source
seed fit the reserved band. Opposite cap families can consequently be
separated by literal ordered bands, even at the same lateral corner. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours





theorem capEscapeTopologyCell_reserved_normal (C : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z band : ℤ) (height wide lead outputHeight : ℕ) (upper lowerWall : Bool)
    (hStart : z = if upper then band + (lead : ℤ) + outputHeight else band)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    ∀ v, capReservedLower cut band upper ≤
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).lower 0 ∧
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).upper 0 ≤
        capReservedUpper cut band height lead outputHeight upper := by
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
  have ho : (0 : ℤ) ≤ outputHeight := Int.natCast_nonneg _
  intro v
  fin_cases v <;> cases upper <;>
    simp [capReservedLower, capReservedUpper, capEscapeTopologyCell, capEscapeInitialColumn,
      capEscapeLeadTail, tailPrismBox, Nat.cast_add] at hStart hDirection ⊢ <;> omega

theorem capEscapeLeadTail_seed_reserved_normal
    {P : Finset (Box 3)} {M a K gap : ℕ}
    (q : Site 2) (W : HalfOpenLatticeBox 2) (cut z band : ℤ)
    (height wide lead outputHeight : ℕ) (upper : Bool)
    (hStart : z = if upper then band + (lead : ℤ) + outputHeight else band)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z)
    (hLead : a * M + gap ≤ lead) (hOutput : a * M + gap ≤ outputHeight)
    (X : ExteriorReceiver P M a K gap (capEscapeLeadTail q z height wide lead upper))
    (hRef : X.reflected = upper) :
    capReservedLower cut band upper ≤ (producerWindowSeed X W).lower 0 ∧
      (producerWindowSeed X W).upper 0 ≤ capReservedUpper cut band height lead outputHeight upper := by
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hd : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
  have hl : ((a * M + gap : ℕ) : ℤ) ≤ lead := Int.ofNat_le.mpr hLead
  have ho : ((a * M + gap : ℕ) : ℤ) ≤ outputHeight := Int.ofNat_le.mpr hOutput
  cases upper <;>
    simp [capReservedLower, capReservedUpper, producerWindowSeed, hRef, capEscapeLeadTail,
      tailPrismBox, Nat.cast_add, Nat.cast_mul] at hStart hDirection ⊢ <;>
    push_cast at hd hl ho <;> omega

theorem separatedBy_of_ordered_normal_bounds (R S : HalfOpenLatticeBox 3)
    (lower₁ upper₁ lower₂ upper₂ gap : ℤ)
    (hR : lower₁ ≤ R.lower 0 ∧ R.upper 0 ≤ upper₁)
    (hS : lower₂ ≤ S.lower 0 ∧ S.upper 0 ≤ upper₂)
    (hGap : upper₁ + gap ≤ lower₂) : R.SeparatedBy S gap :=
  ⟨0, Or.inl (by omega)⟩

end ContinuousRectangleTilings

end

/-! Registering the whole cap stem preserves the late normal lead guard.
The extra topology entry has the same normal endpoints as the old turn. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capEscapeTopologyCell_earlier_normal_endpoints
    (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ) (height wide lead : ℕ)
    (upper lowerWall : Bool) (v : Fin 4) (hv : v ≠ 3) :
    (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).lower 0 =
      (capEscapeChainCell C q cut z height wide upper lowerWall v).lower 0 ∧
    (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).upper 0 =
      (capEscapeChainCell C q cut z height wide upper lowerWall v).upper 0 := by
  fin_cases v
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact (hv rfl).elim

theorem capEscapeLeadTail_seed_separated_from_topology_earlier
    {P : Finset (Box 3)} {M a K gap : ℕ}
    (C W : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ) (height wide lead guard : ℕ)
    (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z)
    (hLead : guard + (a * M + gap) ≤ lead)
    (X : ExteriorReceiver P M a K gap (capEscapeLeadTail q z height wide lead upper))
    (hRef : X.reflected = upper) (v : Fin 4) (hv : v ≠ 3) :
    (producerWindowSeed X W).SeparatedBy
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v) (guard : ℤ) := by
  have hb := capEscapeChainCell_normal_bounds C q cut z height wide upper lowerWall hDirection v
  rcases capEscapeTopologyCell_earlier_normal_endpoints C q cut z height wide lead upper lowerWall v hv with ⟨hl, hu⟩
  rw [← hl, ← hu] at hb
  have hg : (guard : ℤ) + ((a * M + gap : ℕ) : ℤ) ≤ lead := by exact_mod_cast hLead
  refine ⟨0, ?_⟩
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hb
  all_goals simp [producerWindowSeed, hRef, capEscapeLeadTail, tailPrismBox, Nat.cast_add, Nat.cast_mul]
  all_goals push_cast at hg
  all_goals omega

end ContinuousRectangleTilings

end

/-! The whole-stem registry keeps the actual near-corner envelope of
the positive relay. Literal envelope separation therefore protects all
derived wall-turn collars without bounding either long direction. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capEscapeTopologyCell_transverse_nested (C E : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z : ℤ) (height wide lead : ℕ) (upper lowerWall : Bool)
    (hOriginal : ∀ v, (RodPrivateColumns.transverse
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v)).IsNestedIn E) :
    ∀ v, (RodPrivateColumns.transverse
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v)).IsNestedIn E := by
  intro v
  fin_cases v
  · exact hOriginal 0
  · exact hOriginal 1
  · intro j
    fin_cases j
    · exact hOriginal 2 0
    · have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
      cases lowerWall
      · have h2 := hOriginal 2 1
        have h3 := hOriginal 3 1
        change E.lower 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ C.lower 1 ∧ C.lower 1 ≤ E.upper 1 at h2
        change E.lower 1 ≤ q 1 ∧ q 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ E.upper 1 at h3
        change E.lower 1 ≤ q 1 ∧ q 1 ≤ C.lower 1 ∧ C.lower 1 ≤ E.upper 1
        exact ⟨h3.1, by omega, h2.2.2⟩
      · have h2 := hOriginal 2 1
        have h3 := hOriginal 3 1
        change E.lower 1 ≤ C.upper 1 ∧ C.upper 1 ≤ q 1 ∧ q 1 ≤ E.upper 1 at h2
        change E.lower 1 ≤ q 1 ∧ q 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ E.upper 1 at h3
        change E.lower 1 ≤ C.upper 1 ∧ C.upper 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ E.upper 1
        exact ⟨h2.1, by omega, h3.2.2⟩
  · exact hOriginal 3

theorem separatedBy_of_transverse_envelopes (R S : HalfOpenLatticeBox 3)
    (E F : HalfOpenLatticeBox 2) (gap : ℤ)
    (hR : (RodPrivateColumns.transverse R).IsNestedIn E)
    (hS : (RodPrivateColumns.transverse S).IsNestedIn F) (hSep : E.SeparatedBy F gap) :
    R.SeparatedBy S gap := by
  obtain ⟨j, h⟩ := hSep
  have hr := hR j
  have hs := hS j
  refine ⟨j.succ, ?_⟩
  change E.lower j ≤ R.lower j.succ ∧ R.lower j.succ ≤ R.upper j.succ ∧ R.upper j.succ ≤ E.upper j at hr
  change F.lower j ≤ S.lower j.succ ∧ S.lower j.succ ≤ S.upper j.succ ∧ S.upper j.succ ≤ F.upper j at hs
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end ContinuousRectangleTilings

end

/-! Actual cap producers have complete simultaneous seed/registry
guards. Different corners use their literal transverse envelopes; the
same corner on opposite caps uses the entire ordered reserved bands. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capProducer_family_guards {ι : Type} {P : Finset (Box 3)} {M a : ℕ}
    (C W E : ι → HalfOpenLatticeBox 2) (q : ι → Site 2) (cut z band : ι → ℤ)
    (height wide lead outputHeight K gap : ι → ℕ) (upper lowerWall : ι → Bool) (guard : ℕ)
    (X : ∀ i, ExteriorReceiver P M a (K i) (gap i)
      (capEscapeLeadTail (q i) (z i) (height i) (wide i) (lead i) (upper i)))
    (hRef : ∀ i, (X i).reflected = upper i)
    (hWindow : ∀ i, (W i).IsNestedIn (E i))
    (hEnvelope : ∀ i v, (RodPrivateColumns.transverse
      (capEscapeLeadCell (C i) (q i) (cut i) (z i) (height i) (wide i) (lead i) (upper i) (lowerWall i) v)).IsNestedIn (E i))
    (hStart : ∀ i, z i = if upper i then band i + (lead i : ℤ) + outputHeight i else band i)
    (hDirection : ∀ i, if upper i then z i + (height i : ℤ) ≤ cut i else cut i ≤ z i)
    (hLead : ∀ i, guard + (a * M + gap i) ≤ lead i)
    (hOutput : ∀ i, a * M + gap i ≤ outputHeight i)
    (hDifferent : ∀ i j, i ≠ j →
      (E i).SeparatedBy (E j) (guard : ℤ) ∨
      capReservedUpper (cut i) (band i) (height i) (lead i) (outputHeight i) (upper i) + (guard : ℤ) ≤
        capReservedLower (cut j) (band j) (upper j) ∨
      capReservedUpper (cut j) (band j) (height j) (lead j) (outputHeight j) (upper j) + (guard : ℤ) ≤
        capReservedLower (cut i) (band i) (upper i)) :
    let cell := fun i => capEscapeTopologyCell (C i) (q i) (cut i) (z i) (height i) (wide i) (lead i) (upper i) (lowerWall i)
    let seed := fun i => producerWindowSeed (X i) (W i)
    (Pairwise fun i j => (seed i).SeparatedBy (seed j) (guard : ℤ)) ∧
    (∀ i j, i ≠ j → ∀ v w, (cell i v).SeparatedBy (cell j w) (guard : ℤ)) ∧
    (∀ i j, i ≠ j → ∀ v, (seed i).SeparatedBy (cell j v) (guard : ℤ)) ∧
    (∀ i v, v ≠ 3 → (seed i).SeparatedBy (cell i v) (guard : ℤ)) := by
  intro cell seed
  have hCellEnvelope (i : ι) (v : Fin 4) : (RodPrivateColumns.transverse (cell i v)).IsNestedIn (E i) :=
    capEscapeTopologyCell_transverse_nested (C i) (E i) (q i) (cut i) (z i)
      (height i) (wide i) (lead i) (upper i) (lowerWall i) (hEnvelope i) v
  have hSeedEnvelope (i : ι) : (RodPrivateColumns.transverse (seed i)).IsNestedIn (E i) := hWindow i
  have hCellNormal (i : ι) (v : Fin 4) := capEscapeTopologyCell_reserved_normal (C i) (q i)
    (cut i) (z i) (band i) (height i) (wide i) (lead i) (outputHeight i) (upper i) (lowerWall i)
    (hStart i) (hDirection i) v
  have hSeedNormal (i : ι) := capEscapeLeadTail_seed_reserved_normal (q i) (W i) (cut i) (z i)
    (band i) (height i) (wide i) (lead i) (outputHeight i) (upper i) (hStart i) (hDirection i)
    (Nat.le_add_left _ _ |>.trans (hLead i)) (hOutput i) (X i) (hRef i)
  have hGuarded (i j : ι) (hij : i ≠ j) (U V : HalfOpenLatticeBox 3)
      (hU : (RodPrivateColumns.transverse U).IsNestedIn (E i))
      (hV : (RodPrivateColumns.transverse V).IsNestedIn (E j))
      (hUN : capReservedLower (cut i) (band i) (upper i) ≤ U.lower 0 ∧ U.upper 0 ≤
        capReservedUpper (cut i) (band i) (height i) (lead i) (outputHeight i) (upper i))
      (hVN : capReservedLower (cut j) (band j) (upper j) ≤ V.lower 0 ∧ V.upper 0 ≤
        capReservedUpper (cut j) (band j) (height j) (lead j) (outputHeight j) (upper j)) :
      U.SeparatedBy V (guard : ℤ) := by
    rcases hDifferent i j hij with hE | hN | hN
    · exact separatedBy_of_transverse_envelopes U V (E i) (E j) (guard : ℤ) hU hV hE
    · exact separatedBy_of_ordered_normal_bounds U V _ _ _ _ (guard : ℤ) hUN hVN hN
    · exact (separatedBy_of_ordered_normal_bounds V U _ _ _ _ (guard : ℤ) hVN hUN hN).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact hGuarded i j hij (seed i) (seed j) (hSeedEnvelope i) (hSeedEnvelope j) (hSeedNormal i) (hSeedNormal j)
  · intro i j hij v w
    exact hGuarded i j hij (cell i v) (cell j w) (hCellEnvelope i v) (hCellEnvelope j w) (hCellNormal i v) (hCellNormal j w)
  · intro i j hij v
    exact hGuarded i j hij (seed i) (cell j v) (hSeedEnvelope i) (hCellEnvelope j v) (hSeedNormal i) (hCellNormal j v)
  · intro i v hv
    exact capEscapeLeadTail_seed_separated_from_topology_earlier (C i) (W i) (q i) (cut i) (z i)
      (height i) (wide i) (lead i) guard (upper i) (lowerWall i) (hDirection i) (hLead i) (X i) (hRef i) v hv

end ContinuousRectangleTilings

end

/-! Actual same-cap corner disjointness and two ordered end bands give
the complete same/different-corner alternatives used by cap producers. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem capProducer_corner_guard_alternative {ι : Type}
    (A : HalfOpenLatticeBox 2) (C E : ι → HalfOpenLatticeBox 2)
    (lower upperBound : ι → ℤ) (upper : ι → Bool) (reach guard : ℤ)
    (hCorner : ∀ i j, (C i).lower j = A.lower j ∨ (C i).upper j = A.upper j)
    (hPositive : ∀ i j, (C i).lower j < (C i).upper j)
    (hNear : ∀ i, NearSameCapCorner A (C i) (E i) reach)
    (hWide : ∀ j, 2 * reach + guard ≤ A.upper j - A.lower j)
    (hSameCap : ∀ i j, i ≠ j → upper i = upper j → Disjoint (C i).finsetCells (C j).finsetCells)
    (hEndBands : ∀ i j, upper i = false → upper j = true → upperBound i + guard ≤ lower j) :
    ∀ i j, i ≠ j → (E i).SeparatedBy (E j) guard ∨
      upperBound i + guard ≤ lower j ∨ upperBound j + guard ≤ lower i := by
  intro i j hij
  by_cases hFlags : ∀ k, ((C i).lower k = A.lower k ↔ (C j).lower k = A.lower k)
  · have hDifferent : upper i ≠ upper j := by
      intro he
      have hNo := hSameCap i j hij he
      let x : Site 2 := fun k => if (C i).lower k = A.lower k then A.lower k else A.upper k - 1
      have hIn (k : Fin 2) :
          ((C i).lower k ≤ x k ∧ x k < (C i).upper k) ∧
          ((C j).lower k ≤ x k ∧ x k < (C j).upper k) := by
        have hi := hPositive i k
        have hj := hPositive j k
        by_cases hc : (C i).lower k = A.lower k
        · have hd := (hFlags k).mp hc
          simp only [x, if_pos hc]
          exact ⟨⟨hc.le, hc ▸ hi⟩, hd.le, hd ▸ hj⟩
        · have hd : (C j).lower k ≠ A.lower k := fun h => hc ((hFlags k).mpr h)
          have hiU := (hCorner i k).resolve_left hc
          have hjU := (hCorner j k).resolve_left hd
          simp only [x, if_neg hc]
          exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      exact Finset.disjoint_left.mp hNo ((C i).mem_finsetCells_iff x |>.mpr fun k => (hIn k).1)
        ((C j).mem_finsetCells_iff x |>.mpr fun k => (hIn k).2)
    cases hi : upper i <;> cases hj : upper j
    · exact (hDifferent (hi.trans hj.symm)).elim
    · exact Or.inr (Or.inl (hEndBands i j hi hj))
    · exact Or.inr (Or.inr (hEndBands j i hj hi))
    · exact (hDifferent (hi.trans hj.symm)).elim
  · obtain ⟨k, hk⟩ := not_forall.mp hFlags
    have hi := hNear i k
    have hj := hNear j k
    have hw := hWide k
    apply Or.inl
    refine ⟨k, ?_⟩
    by_cases hc : (C i).lower k = A.lower k
    · have hd : (C j).lower k ≠ A.lower k := fun h => hk ⟨fun _ => h, fun _ => hc⟩
      rw [if_pos hc] at hi
      rw [if_neg hd] at hj
      exact Or.inl (by omega)
    · have hd : (C j).lower k = A.lower k := by
        by_contra hd
        exact hk ⟨fun h => (hc h).elim, fun h => (hd h).elim⟩
      rw [if_neg hc] at hi
      rw [if_pos hd] at hj
      exact Or.inr (by omega)

end ContinuousRectangleTilings

end

/-! The two actual cap partitions supply a finite source registry with
at most eight entries. Their own pairwise corner facts and literal end
band bounds yield all cap-family second-collector guards. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes
open scoped Classical

variable {ι : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ} {lo hi : ℤ}
  (L : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh lo (phaseCapSideDepth A lo hi false) false)
  (U : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh hi (phaseCapSideDepth A lo hi true) true)











theorem insetCapProducer_same_cap_clear (i j : InsetCapProducerIndex L U) (hij : i ≠ j)
    (hSide : insetCapProducerUpper L U i = insetCapProducerUpper L U j) :
    Disjoint (insetCapProducerCorner L U i).finsetCells (insetCapProducerCorner L U j).finsetCells := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact L.corner_pair i.property j.property (fun h => hij (congrArg Sum.inl (Subtype.ext h)))
    | inr j => exact (Bool.false_ne_true hSide).elim
  | inr i =>
    cases j with
    | inl j => exact (Bool.false_ne_true hSide.symm).elim
    | inr j => exact U.corner_pair i.property j.property (fun h => hij (congrArg Sum.inr (Subtype.ext h)))

theorem insetCapProducer_corner_data (hMesh : 0 < mesh) (i : InsetCapProducerIndex L U) :
    (∀ j, (insetCapProducerCorner L U i).lower j = A.lower j.succ ∨
      (insetCapProducerCorner L U i).upper j = A.upper j.succ) ∧
    (∀ j, (insetCapProducerCorner L U i).lower j < (insetCapProducerCorner L U i).upper j) := by
  cases i with
  | inl i =>
    have h := L.corner_data i.val i.property
    exact ⟨fun j => (h.2.1 j).1, fun j => sub_pos.mp ((Int.natCast_pos.mpr hMesh).trans_le (h.2.1 j).2.1)⟩
  | inr i =>
    have h := U.corner_data i.val i.property
    exact ⟨fun j => (h.2.1 j).1, fun j => sub_pos.mp ((Int.natCast_pos.mpr hMesh).trans_le (h.2.1 j).2.1)⟩

theorem insetCapProducer_guard_alternative
    (hMesh : 0 < mesh) (band : InsetCapProducerIndex L U → ℤ)
    (envelope : InsetCapProducerIndex L U → HalfOpenLatticeBox 2)
    (height lead outputHeight : ℕ) (lowerBand upperBand : EventInterval) (reach guard : ℤ)
    (hBand : ∀ i, if insetCapProducerUpper L U i then
      upperBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ upperBand.upper
      else lowerBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ lowerBand.upper)
    (hGap : lowerBand.upper + guard ≤ upperBand.lower)
    (hNear : ∀ i, NearSameCapCorner (tailLatticeBox A) (insetCapProducerCorner L U i) (envelope i) reach)
    (hWide : ∀ j : Fin 2, 2 * reach + guard ≤ A.upper j.succ - A.lower j.succ) :
    ∀ i j, i ≠ j → (envelope i).SeparatedBy (envelope j) guard ∨
      capReservedUpper (insetCapProducerCut L U i) (band i) height lead outputHeight (insetCapProducerUpper L U i) + guard ≤
        capReservedLower (insetCapProducerCut L U j) (band j) (insetCapProducerUpper L U j) ∨
      capReservedUpper (insetCapProducerCut L U j) (band j) height lead outputHeight (insetCapProducerUpper L U j) + guard ≤
        capReservedLower (insetCapProducerCut L U i) (band i) (insetCapProducerUpper L U i) := by
  apply capProducer_corner_guard_alternative (tailLatticeBox A) (insetCapProducerCorner L U) envelope
    (fun i => capReservedLower (insetCapProducerCut L U i) (band i) (insetCapProducerUpper L U i))
    (fun i => capReservedUpper (insetCapProducerCut L U i) (band i) height lead outputHeight (insetCapProducerUpper L U i))
    (insetCapProducerUpper L U) reach guard
    (fun i => (insetCapProducer_corner_data L U hMesh i).1)
    (fun i => (insetCapProducer_corner_data L U hMesh i).2) hNear hWide
    (fun i j hij he => insetCapProducer_same_cap_clear L U i j hij he)
  intro i j hi hj
  have hbI := hBand i
  have hbJ := hBand j
  rw [hi] at hbI
  rw [hj] at hbJ
  simp only [Bool.false_eq_true, if_false, if_true] at hbI hbJ
  simp only [capReservedUpper, capReservedLower, hi, hj, Bool.false_eq_true, if_false, if_true]
  push_cast at hbI
  omega

end ContinuousRectangleTilings

end

/-! A source seed straddles the actual outlet face. Positive clearance
of both its host and outgoing layer gives one exact seed clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ContinuousRectangleTilings

theorem producerWindowSeed_separated_of_host_and_farLayer
    {P : Finset (Box 3)} {M a K gap : ℕ} (D R : HalfOpenLatticeBox 3)
    (W : HalfOpenLatticeBox 2) (outputHeight : ℕ) (guard : ℤ)
    (X : ExteriorReceiver P M a K gap D)
    (hW : W.IsNestedIn (RodPrivateColumns.transverse D))
    (hDepth : ((a * M + gap : ℕ) : ℤ) ≤ D.upper 0 - D.lower 0)
    (hOutput : a * M + gap ≤ outputHeight) (hGuard : 0 < guard)
    (hR : R.lower 0 ≤ R.upper 0)
    (hHost : D.SeparatedBy R guard)
    (hFar : (D.farLayerBox 0 X.reflected outputHeight).SeparatedBy R guard) :
    (producerWindowSeed X W).SeparatedBy R guard := by
  have hLateral (j : Fin 3) (hj : j ≠ 0) :
      D.lower j ≤ (producerWindowSeed X W).lower j ∧
        (producerWindowSeed X W).upper j ≤ D.upper j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact ⟨(hW k).1, (hW k).2.2⟩
  obtain ⟨j, hHost⟩ := hHost
  by_cases hj : j = 0
  · subst j
    obtain ⟨k, hFar⟩ := hFar
    by_cases hk : k = 0
    · subst k
      refine ⟨0, ?_⟩
      have hOut : ((a * M + gap : ℕ) : ℤ) ≤ outputHeight := Int.ofNat_le.mpr hOutput
      have hDep : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
      cases hRef : X.reflected <;>
        simp [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, producerWindowSeed,
          hRef, tailPrismBox, Nat.cast_add, Nat.cast_mul] at hFar ⊢ <;>
        rcases hHost with hHost | hHost <;> rcases hFar with hFar | hFar <;> omega
    · have hB := hLateral k hk
      simp only [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hk] at hFar
      refine ⟨k, ?_⟩
      rcases hFar with hFar | hFar
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  · have hB := hLateral j hj
    refine ⟨j, ?_⟩
    rcases hHost with hHost | hHost
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end ContinuousRectangleTilings

end

/-! The real bilateral cap witnesses give all five cap guard fields
of the selected mixed collector. Corner indexing and normal direction
are derived from the original partitions and their actual band bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes
open scoped Classical

variable {ι : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ} {lo hi : ℤ}
  (L : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh lo (phaseCapSideDepth A lo hi false) false)
  (U : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh hi (phaseCapSideDepth A lo hi true) true)

local notation "CapIndex" => InsetCapProducerIndex L U
local notation "corner" => insetCapProducerCorner L U
local notation "upperAt" => insetCapProducerUpper L U
local notation "cutAt" => insetCapProducerCut L U

theorem realizedBilateralCap_guard_package {ν : Type} {M a K packetGap : ℕ}
    (q : CapIndex → Site 2) (band : CapIndex → ℤ) (envelope : CapIndex → HalfOpenLatticeBox 2)
    (height wide lead outputHeight guard : ℕ) (lowerBand upperBand : EventInterval) (reach : ℤ)
    (X : ∀ i, ExteriorReceiver P M a K packetGap
      (capEscapeLeadTail (q i) (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)))
    (hMesh : 0 < mesh) (hGuard : 0 < guard) (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (hBand : ∀ i, if upperAt i then
      upperBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ upperBand.upper
      else lowerBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ lowerBand.upper)
    (hGap : lowerBand.upper + (guard : ℤ) ≤ upperBand.lower)
    (hNear : ∀ i, NearSameCapCorner (tailLatticeBox A) (corner i) (envelope i) reach)
    (hWide : ∀ j : Fin 2, 2 * reach + (guard : ℤ) ≤ A.upper j.succ - A.lower j.succ)
    (hRef : ∀ i, (X i).reflected = upperAt i)
    (hEnvelope : ∀ i v, (tailLatticeBox (capEscapeLeadCell (corner i) (q i) (cutAt i)
      (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)
      (decide ((corner i).lower 1 = A.lower 2)) v)).IsNestedIn (envelope i))
    (hLead : guard + (a * M + packetGap) ≤ lead) (hOutput : a * M + packetGap ≤ outputHeight)
    (J : Finset ν) (foreign : ν → HalfOpenLatticeBox 3)
    (hForeignOrder : ∀ r ∈ J, (foreign r).lower 0 ≤ (foreign r).upper 0)
    (hForeign : ∀ i r, r ∈ J →
      (capEscapeLeadTail (q i) (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)).SeparatedBy
        (foreign r) (guard : ℤ) ∧
      ((capEscapeLeadTail (q i) (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)).farLayerBox
        0 (upperAt i) outputHeight).SeparatedBy (foreign r) (guard : ℤ)) :
    let z := fun i => capEscapeTurnStart (band i) lead outputHeight (upperAt i)
    let cell := fun i => capEscapeTopologyCell (corner i) (q i) (cutAt i) (z i) height wide lead (upperAt i)
      (decide ((corner i).lower 1 = A.lower 2))
    let seed := fun i => producerWindowSeed (X i) (square wide (q i))
    (Pairwise fun i j => (seed i).SeparatedBy (seed j) (guard : ℤ)) ∧
    (∀ i j, i ≠ j → ∀ v w, (cell i v).SeparatedBy (cell j w) (guard : ℤ)) ∧
    (∀ i j, i ≠ j → ∀ v, (seed i).SeparatedBy (cell j v) (guard : ℤ)) ∧
    (∀ i v, v ≠ 3 → (seed i).SeparatedBy (cell i v) (guard : ℤ)) ∧
    (∀ i r, r ∈ J → (seed i).SeparatedBy (foreign r) (guard : ℤ)) := by
  intro z cell seed
  have hDirection (i : CapIndex) : if upperAt i then z i + (height : ℤ) ≤ cutAt i else cutAt i ≤ z i := by
    cases i with
    | inl i =>
      have hb := hBand (.inl i)
      change lowerBand.lower ≤ band (.inl i) ∧ _ at hb
      change lo ≤ band (.inl i)
      omega
    | inr i =>
      have hb := hBand (.inr i)
      change upperBand.lower ≤ band (.inr i) ∧ _ at hb
      change band (.inr i) + (lead : ℤ) + outputHeight + height ≤ hi
      push_cast at hb
      omega
  have hWindow (i : CapIndex) : (square wide (q i)).IsNestedIn (envelope i) := hEnvelope i 3
  obtain ⟨hPair, hCells, hOther, hOwn⟩ := capProducer_family_guards corner (fun i => square wide (q i)) envelope q cutAt z band
    (fun _ => height) (fun _ => wide) (fun _ => lead) (fun _ => outputHeight) (fun _ => K) (fun _ => packetGap)
    upperAt (fun i => decide ((corner i).lower 1 = A.lower 2)) guard X hRef hWindow hEnvelope
    (fun _ => rfl) hDirection (fun _ => hLead) (fun _ => hOutput)
    (insetCapProducer_guard_alternative L U hMesh band envelope height lead outputHeight lowerBand upperBand reach (guard : ℤ)
      hBand hGap hNear hWide)
  refine ⟨hPair, hCells, hOther, hOwn, ?_⟩
  intro i r hr
  have hW : (square wide (q i)).IsNestedIn (RodPrivateColumns.transverse
      (capEscapeLeadTail (q i) (z i) height wide lead (upperAt i))) := by
    have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
    intro j
    exact ⟨le_rfl, by change q i j ≤ q i j + (wide : ℤ); omega, le_rfl⟩
  have hDepth : ((a * M + packetGap : ℕ) : ℤ) ≤
      (capEscapeLeadTail (q i) (z i) height wide lead (upperAt i)).upper 0 -
        (capEscapeLeadTail (q i) (z i) height wide lead (upperAt i)).lower 0 := by
    have hd : ((a * M + packetGap : ℕ) : ℤ) ≤ lead := Int.ofNat_le.mpr ((Nat.le_add_left _ _).trans hLead)
    have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
    cases upperAt i <;> simp [capEscapeLeadTail, tailPrismBox, Nat.cast_add] <;> omega
  apply producerWindowSeed_separated_of_host_and_farLayer _ (foreign r) (square wide (q i)) outputHeight
    (guard : ℤ) (X i) hW hDepth hOutput (Int.natCast_pos.mpr hGuard) (hForeignOrder r hr) (hForeign i r hr).1
  rw [hRef]
  exact (hForeign i r hr).2

end ContinuousRectangleTilings

end

/-! The complete mixed source/registry guard ledger. Native producers,
cap relays, and foreign carriers have distinct literal indices; the
excluded own entry is precisely the true native or final cap host. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical









theorem mixedProducerRegistrySet_card {ι κ τ : Type} [Fintype κ] [Fintype τ] (J : Finset ι) :
    (mixedProducerRegistrySet (κ := κ) (τ := τ) J).card = J.card + Fintype.card κ + 4 * Fintype.card τ := by
  simp [mixedProducerRegistrySet, Fintype.card_sum, Fintype.card_prod]
  omega





end ContinuousRectangleTilings

end

/-! Full native host growth bounds imply source-seed growth bounds.
Actual original physical separation then supplies every native guard
needed by the second selected collector. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ContinuousRectangleTilings

theorem producerWindowSeed_endpoint_expansion
    {P : Finset (Box 3)} {M a K gap : ℕ} (physical E : HalfOpenLatticeBox 3)
    (W : HalfOpenLatticeBox 2) (expansion : ℤ)
    (X : ExteriorReceiver P M a K gap E) (hE : E.lower 0 ≤ E.upper 0)
    (hW : W.IsNestedIn (RodPrivateColumns.transverse E))
    (hGrow : ∀ j, physical.lower j - E.lower j ≤ expansion ∧ E.upper j - physical.upper j ≤ expansion) :
    ∀ j, physical.lower j - (producerWindowSeed X W).lower j ≤ expansion + ((a * M + gap : ℕ) : ℤ) ∧
      (producerWindowSeed X W).upper j - physical.upper j ≤ expansion + ((a * M + gap : ℕ) : ℤ) := by
  have hd : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hg := hGrow 0
    cases hr : X.reflected <;>
      simp [producerWindowSeed, hr, tailPrismBox, Nat.cast_add, Nat.cast_mul] <;>
      push_cast at hd <;> omega
  · have hg := hGrow k.succ
    have hw := hW k
    change E.lower k.succ ≤ W.lower k ∧ W.lower k ≤ W.upper k ∧ W.upper k ≤ E.upper k.succ at hw
    change _ - W.lower k ≤ _ ∧ W.upper k - _ ≤ _
    omega

theorem nativeProducer_seed_guards {κ ι : Type} {P : Finset (Box 3)} {M a : ℕ}
    (physical E : κ → HalfOpenLatticeBox 3) (W : κ → HalfOpenLatticeBox 2)
    (K gap : κ → ℕ) (X : ∀ i, ExteriorReceiver P M a (K i) (gap i) (E i))
    (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3) (expansion seedDepth : ℕ) (guard : ℤ)
    (hE : ∀ i, (E i).lower 0 ≤ (E i).upper 0)
    (hW : ∀ i, (W i).IsNestedIn (RodPrivateColumns.transverse (E i)))
    (hGrow : ∀ i j, (physical i).lower j - (E i).lower j ≤ (expansion : ℤ) ∧
      (E i).upper j - (physical i).upper j ≤ (expansion : ℤ))
    (hDepth : ∀ i, a * M + gap i ≤ seedDepth)
    (hPhysicalPair : Pairwise fun i j => (physical i).SeparatedBy (physical j)
      (guard + 2 * ((expansion + seedDepth : ℕ) : ℤ)))
    (hPhysicalForeign : ∀ i r, r ∈ J → (physical i).SeparatedBy (foreign r)
      (guard + ((expansion + seedDepth : ℕ) : ℤ))) :
    let seed := fun i => producerWindowSeed (X i) (W i)
    (Pairwise fun i j => (seed i).SeparatedBy (seed j) guard) ∧
    (Pairwise fun i j => (E i).SeparatedBy (E j) guard) ∧
    (∀ i j, j ≠ i → (seed i).SeparatedBy (E j) guard) ∧
    (∀ i r, r ∈ J → (seed i).SeparatedBy (foreign r) guard) := by
  intro seed
  let δ : ℤ := ((expansion + seedDepth : ℕ) : ℤ)
  have hSeed (i : κ) (j : Fin 3) : (physical i).lower j - (seed i).lower j ≤ δ ∧
      (seed i).upper j - (physical i).upper j ≤ δ := by
    dsimp only [seed]
    have he := producerWindowSeed_endpoint_expansion (physical i) (E i) (W i) (expansion : ℤ)
      (X i) (hE i) (hW i) (hGrow i) j
    have hd : ((a * M + gap i : ℕ) : ℤ) ≤ seedDepth := Int.ofNat_le.mpr (hDepth i)
    dsimp only [δ]
    push_cast
    constructor <;> omega
  have hHost (i : κ) (j : Fin 3) : (physical i).lower j - (E i).lower j ≤ δ ∧
      (E i).upper j - (physical i).upper j ≤ δ := by
    have hg := hGrow i j
    have hd : (0 : ℤ) ≤ seedDepth := Int.natCast_nonneg _
    dsimp only [δ]
    push_cast
    constructor <;> omega
  have hOld (i j : κ) (hij : i ≠ j) : (physical i).SeparatedBy (physical j) (guard + δ + δ) := by
    simpa only [δ, two_mul, ← add_assoc] using hPhysicalPair hij
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hOld i j hij).of_bounded_expansions (hSeed i) (hSeed j)
  · intro i j hij
    exact (hOld i j hij).of_bounded_expansions (hHost i) (hHost j)
  · intro i j hji
    exact (hOld i j (Ne.symm hji)).of_bounded_expansions (hSeed i) (hHost j)
  · intro i r hr
    have hF : (physical i).SeparatedBy (foreign r) (guard + δ + 0) := by
      simpa only [δ, add_zero] using hPhysicalForeign i r hr
    exact hF.of_bounded_expansions (hSeed i) (fun _ => ⟨by simp, by simp⟩)

end ContinuousRectangleTilings

end

/-! Choose the actual bilateral cap relay witnesses once, retaining
their literal positive regions, placements, grid and phase readbacks. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes
open scoped Classical

















namespace RealizedBilateralCapRelayData

variable {ι ν : Type} {P : Finset (Box 3)} {p : InsetCapRelayParameters}
  {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2} {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {lo hi : ℤ}
  {L : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine lo (phaseCapSideDepth A lo hi false) false}
  {U : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine hi (phaseCapSideDepth A lo hi true) true}
  {J : Finset ν} {foreign : ν → HalfOpenLatticeBox 3} {lowerBand upperBand : EventInterval}
  (D : RealizedBilateralCapRelayData p A B lo hi L U J foreign lowerBand upperBand)

















theorem positive (i : InsetCapProducerIndex L U) :
    FiniteRegionTiling P ((D.cornerRegion i ∪ D.body i) ∪ D.output i) := by
  cases i with
  | inl i => exact (D.left i).positive
  | inr i => exact (D.right i).positive



theorem inventory (hLo : A.lower 0 ≤ lo) (hSpan : lo ≤ hi) (hHi : hi ≤ A.upper 0) :
    Fintype.card (InsetCapProducerIndex L U) ≤ 8 ∧
    (L.ordinary ∪ U.ordinary) ∪ Finset.univ.biUnion D.cornerRegion =
      phaseCapCells A 0 lo hi \ I.biUnion (fun i => (R i).finsetCells) ∧
    Disjoint (L.ordinary ∪ U.ordinary) (Finset.univ.biUnion D.cornerRegion) ∧
    (Pairwise fun i j => Disjoint (D.cornerRegion i) (D.cornerRegion j)) ∧
    FiniteRegionTiling P (L.ordinary ∪ U.ordinary) :=
  InsetLiteralCapPartition.combine_originalCaps A B I R p.phase p.fine lo hi hLo hSpan hHi L U

theorem sourceCollar_phases (collarHeight : ℕ) (hHeight : p.M ∣ collarHeight)
    (hHi : hi ≡ lo [ZMOD (p.M : ℤ)]) (i : InsetCapProducerIndex L U) :
    (D.receiver i).sourceCollarStart collarHeight ≡ lo [ZMOD (p.M : ℤ)] ∧
      (D.receiver i).sourceCollarStart collarHeight + (collarHeight : ℤ) ≡ lo [ZMOD (p.M : ℤ)] := by
  have hCut : insetCapProducerCut L U i ≡ lo [ZMOD (p.M : ℤ)] := by
    cases i with
    | inl i => exact Int.ModEq.refl lo
    | inr i => exact hHi
  have hPh := (D.witness i).normal_phase 3
  apply (D.receiver i).sourceCollar_normal_phases collarHeight p.M lo hHeight
  cases h : (D.receiver i).reflected <;> simp only [h, Bool.false_eq_true, if_false, if_true]
  · exact hPh.2.trans hCut
  · exact hPh.1.trans hCut

end RealizedBilateralCapRelayData

end ContinuousRectangleTilings

end

/-! The actual cap source collars fit the true phase interval when the
two reserved end bands leave one collector-collar height between them. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

variable {ι : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ} {lo hi : ℤ}
  (L : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh lo (phaseCapSideDepth A lo hi false) false)
  (U : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh hi (phaseCapSideDepth A lo hi true) true)

theorem bilateralCapProducer_sourceCollar_range {M a K packetGap : ℕ}
    (q : InsetCapProducerIndex L U → Site 2) (band : InsetCapProducerIndex L U → ℤ)
    (height wide lead outputHeight collarHeight : ℕ) (lowerBand upperBand : EventInterval)
    (X : ∀ i, ExteriorReceiver P M a K packetGap
      (capEscapeLeadTail (q i) (capEscapeTurnStart (band i) lead outputHeight (insetCapProducerUpper L U i))
        height wide lead (insetCapProducerUpper L U i)))
    (hRef : ∀ i, (X i).reflected = insetCapProducerUpper L U i)
    (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (hBand : ∀ i, if insetCapProducerUpper L U i then
      upperBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ upperBand.upper
      else lowerBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ lowerBand.upper)
    (hGap : lowerBand.upper + (collarHeight : ℤ) ≤ upperBand.lower) :
    ∀ i, lo ≤ (X i).sourceCollarStart collarHeight ∧ (X i).sourceCollarStart collarHeight + (collarHeight : ℤ) ≤ hi := by
  have hL := lowerBand.ordered
  have hU := upperBand.ordered
  intro i
  have hb := hBand i
  cases i with
  | inl i =>
    change lowerBand.lower ≤ band (.inl i) ∧ _ at hb
    simp only [ExteriorReceiver.sourceCollarStart, hRef, insetCapProducerUpper, Sum.elim_inl,
      Bool.false_eq_true, if_false, capEscapeTurnStart, capEscapeLeadTail, tailPrismBox,
      Fin.cons_zero, Nat.cast_add]
    push_cast at hb
    constructor <;> omega
  | inr i =>
    change upperBand.lower ≤ band (.inr i) ∧ _ at hb
    simp only [ExteriorReceiver.sourceCollarStart, hRef, insetCapProducerUpper, Sum.elim_inr,
      if_true, capEscapeTurnStart, capEscapeLeadTail, tailPrismBox, Fin.cons_zero, Nat.cast_add]
    push_cast at hb
    constructor <;> omega

end ContinuousRectangleTilings

end

/-! Every unchanged literal positive relay cell lies in its matching
topology registry cell. Only the turn is enlarged to the whole stem. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capEscapeLeadCell_nested_topologyCell (C : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z : ℤ) (height wide lead : ℕ) (upper lowerWall : Bool)
    (hOrder : ∀ v j, (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).lower j ≤
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).upper j) :
    ∀ v, (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).IsNestedIn
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v) := by
  intro v j
  fin_cases v
  · exact ⟨le_rfl, hOrder 0 j, le_rfl⟩
  · exact ⟨le_rfl, hOrder 1 j, le_rfl⟩
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨le_rfl, hOrder 2 0, le_rfl⟩
    · fin_cases k
      · exact ⟨le_rfl, hOrder 2 1, le_rfl⟩
      · have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
        cases lowerWall
        · have ho := hOrder 2 2
          change q 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ C.lower 1 ∧ C.lower 1 ≤ C.lower 1
          exact ⟨by omega, ho, le_rfl⟩
        · have ho := hOrder 2 2
          change C.upper 1 ≤ C.upper 1 ∧ C.upper 1 ≤ q 1 ∧ q 1 ≤ q 1 + (wide : ℤ)
          exact ⟨le_rfl, ho, by omega⟩
  · exact ⟨le_rfl, hOrder 3 j, le_rfl⟩

theorem capEscapeLeadCell_nested_topologyCell_of_geometry (C : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z : ℤ) (height wide lead : ℕ) (upper lowerWall : Bool)
    (hC : ∀ j, C.lower j ≤ C.upper j)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z)
    (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    ∀ v, (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).IsNestedIn
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v) := by
  have hFat := capEscapeLeadCell_fat C q cut z height wide lead 0 upper lowerWall
    (Nat.zero_le _) (Nat.zero_le _) (fun j => by have h := hC j; simpa using sub_nonneg.mpr h)
    (by simpa using hDirection) (by simpa using hTurn)
  exact capEscapeLeadCell_nested_topologyCell C q cut z height wide lead upper lowerWall
    (fun v j => by have h := hFat v j; omega)

end ContinuousRectangleTilings

end

/-! The actual selected bilateral relay cells stay inside the central
phase slab. The original cap cells themselves remain outside that slab. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings.RealizedBilateralCapRelayData

open SparseDetours TerminalEscapes
open scoped Classical

variable {ι ν : Type} {P : Finset (Box 3)} {p : InsetCapRelayParameters}
  {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2} {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {lo hi : ℤ}
  {L : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine lo (phaseCapSideDepth A lo hi false) false}
  {U : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine hi (phaseCapSideDepth A lo hi true) true}
  {J : Finset ν} {foreign : ν → HalfOpenLatticeBox 3} {lowerBand upperBand : EventInterval}
  (D : RealizedBilateralCapRelayData p A B lo hi L U J foreign lowerBand upperBand)

theorem normal_direction (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (i : InsetCapProducerIndex L U) :
    if insetCapProducerUpper L U i then
      capEscapeTurnStart (D.band i) p.lead p.outputHeight (insetCapProducerUpper L U i) + (p.height : ℤ) ≤ insetCapProducerCut L U i
    else insetCapProducerCut L U i ≤ capEscapeTurnStart (D.band i) p.lead p.outputHeight (insetCapProducerUpper L U i) := by
  cases i with
  | inl i =>
    have hb := (D.left i).band_bounds
    change lowerBand.lower ≤ D.band (.inl i) ∧ _ at hb
    change lo ≤ D.band (.inl i)
    omega
  | inr i =>
    have hb := (D.right i).band_bounds
    change upperBand.lower ≤ D.band (.inr i) ∧ D.band (.inr i) + _ ≤ upperBand.upper at hb
    change D.band (.inr i) + (p.lead : ℤ) + p.outputHeight + p.height ≤ hi
    push_cast at hb
    omega

theorem literal_topology_nested (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (i : InsetCapProducerIndex L U) :
    ∀ v, (D.cell i v).IsNestedIn (capEscapeTopologyCell (insetCapProducerCorner L U i) (D.q i) (insetCapProducerCut L U i)
      (capEscapeTurnStart (D.band i) p.lead p.outputHeight (insetCapProducerUpper L U i)) p.height p.wide p.lead
      (insetCapProducerUpper L U i) (decide ((insetCapProducerCorner L U i).lower 1 = A.lower 2)) v) := by
  apply capEscapeLeadCell_nested_topologyCell_of_geometry
  · intro j
    cases i with
    | inl i => exact ((L.corner_data i.val i.property).2.2 j).2.1
    | inr i => exact ((U.corner_data i.val i.property).2.2 j).2.1
  · exact D.normal_direction hLower hUpper i
  · have ht := (D.witness i).turn_gap
    change (if decide ((insetCapProducerCorner L U i).lower 1 = A.lower 2) then
      (insetCapProducerCorner L U i).upper 1 + (p.fat : ℤ) ≤ D.q i 1
      else D.q i 1 + (p.wide : ℤ) + p.fat ≤ (insetCapProducerCorner L U i).lower 1) at ht
    have hf : (0 : ℤ) ≤ p.fat := Int.natCast_nonneg _
    cases h : decide ((insetCapProducerCorner L U i).lower 1 = A.lower 2) <;>
      simp only [h, Bool.false_eq_true, if_false, if_true] at ht ⊢ <;> omega

theorem relay_nested (hB : B.IsNestedIn (tailLatticeBox A))
    (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (hGap : lowerBand.upper ≤ upperBand.lower) :
    ∀ i v, (D.cell i v).IsNestedIn (A.axisSlab 0 lo hi) := by
  have hL := lowerBand.ordered
  have hU := upperBand.ordered
  have hReserved (i : InsetCapProducerIndex L U) :
      lo ≤ capReservedLower (insetCapProducerCut L U i) (D.band i) (insetCapProducerUpper L U i) ∧
      capReservedUpper (insetCapProducerCut L U i) (D.band i) p.height p.lead p.outputHeight (insetCapProducerUpper L U i) ≤ hi := by
    cases i with
    | inl i =>
      have hb := (D.left i).band_bounds
      change lowerBand.lower ≤ D.band (.inl i) ∧ D.band (.inl i) + _ ≤ lowerBand.upper at hb
      change lo ≤ lo ∧ D.band (.inl i) + (p.height : ℤ) + p.lead + p.outputHeight ≤ hi
      push_cast at hb
      exact ⟨le_rfl, by omega⟩
    | inr i =>
      have hb := (D.right i).band_bounds
      change upperBand.lower ≤ D.band (.inr i) ∧ _ at hb
      change lo ≤ D.band (.inr i) ∧ hi ≤ hi
      exact ⟨by omega, le_rfl⟩
  intro i v
  have hC : (insetCapProducerCorner L U i).IsNestedIn (tailLatticeBox A) := by
    cases i with
    | inl i => exact (L.corner_data i.val i.property).2.2
    | inr i => exact (U.corner_data i.val i.property).2.2
  have hSquare : (square p.wide (D.q i)).IsNestedIn (tailLatticeBox A) := by
    intro j
    have hs := (D.witness i).square_inside j
    exact ⟨(hB j).1.trans hs.1, hs.2.1, hs.2.2.trans (hB j).2.2⟩
  have hEnvelope : (capEscapeEnvelope (insetCapProducerCorner L U i) (D.q i) p.wide).IsNestedIn (tailLatticeBox A) := by
    intro j
    exact ⟨le_min (hC j).1 (hSquare j).1,
      (min_le_left _ _).trans ((hC j).2.1.trans (le_max_left _ _)), max_le (hC j).2.2 (hSquare j).2.2⟩
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · have ht := capEscapeTopologyCell_reserved_normal (insetCapProducerCorner L U i) (D.q i) (insetCapProducerCut L U i)
      (capEscapeTurnStart (D.band i) p.lead p.outputHeight (insetCapProducerUpper L U i)) (D.band i)
      p.height p.wide p.lead p.outputHeight (insetCapProducerUpper L U i)
      (decide ((insetCapProducerCorner L U i).lower 1 = A.lower 2)) rfl (D.normal_direction hLower hUpper i) v
    have hn := D.literal_topology_nested hLower hUpper i v 0
    exact ⟨(hReserved i).1.trans (ht.1.trans hn.1), hn.2.1, hn.2.2.trans (ht.2.trans (hReserved i).2)⟩
  · have hc := (D.witness i).envelope v k
    exact ⟨(hEnvelope k).1.trans hc.1, hc.2.1, hc.2.2.trans (hEnvelope k).2.2⟩



end ContinuousRectangleTilings.RealizedBilateralCapRelayData

end

/-! The extra whole-stem registry is still a rod catalogue: its long
lateral axis is exempt and the late normal lead creates no width cost. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours



attribute [local simp] topology_cons_one topology_cons_two



theorem capEscapeTopologyCell_rod_width (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead cornerBound : ℕ) (upper lowerWall : Bool)
    (hC : ∀ j, C.upper j - C.lower j ≤ (cornerBound : ℤ)) :
    ∀ v j, j ≠ capEscapeTopologyNormal v →
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).upper j -
        (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).lower j ≤
          (max height (max wide cornerBound) : ℕ) := by
  have hC0 := hC 0
  have hC1 := hC 1
  have hh : (height : ℤ) ≤ (max height (max wide cornerBound) : ℕ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hw : (wide : ℤ) ≤ (max height (max wide cornerBound) : ℕ) :=
    Int.ofNat_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have hc : (cornerBound : ℤ) ≤ (max height (max wide cornerBound) : ℕ) :=
    Int.ofNat_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  intro v j hj
  fin_cases v <;> fin_cases j
  all_goals first | exact (hj rfl).elim | skip
  all_goals simp [capEscapeTopologyCell, capEscapeInitialColumn,
    capEscapeLeadTail, tailPrismBox, capEscapeWallStrip, capEscapeWholeStem, square] <;> omega



end ContinuousRectangleTilings

end

/-! The selected cap data directly supplies literal producer objects,
topology registry, and every cap-side collector guard. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.RealizedBilateralCapRelayData

open SparseDetours TerminalEscapes
open scoped Classical

variable {ι ν : Type} {P : Finset (Box 3)} {p : InsetCapRelayParameters}
  {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2} {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {lo hi : ℤ}
  {L : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine lo (phaseCapSideDepth A lo hi false) false}
  {U : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine hi (phaseCapSideDepth A lo hi true) true}
  {J : Finset ν} {foreign : ν → HalfOpenLatticeBox 3} {lowerBand upperBand : EventInterval}
  (D : RealizedBilateralCapRelayData p A B lo hi L U J foreign lowerBand upperBand)







theorem producer_cells (hFine : 0 < p.fine) (hWide : 0 < p.wide) (hB : B.IsNestedIn (tailLatticeBox A))
    (hMargin : 3 * p.fine ≤ p.margin) (i : InsetCapProducerIndex L U) :
    (D.producer hFine hWide hB hMargin i).cells = D.body i := by
  cases i with
  | inl i => exact L.cornerProducer_cells i _ _ _ _ _ _ hFine hWide hB hMargin (D.left i).q_margin
  | inr i => exact U.cornerProducer_cells i _ _ _ _ _ _ hFine hWide hB hMargin (D.right i).q_margin

theorem producer_registry (hFine : 0 < p.fine) (hWide : 0 < p.wide) (hB : B.IsNestedIn (tailLatticeBox A))
    (hMargin : 3 * p.fine ≤ p.margin) (i : InsetCapProducerIndex L U) :
    (D.producer hFine hWide hB hMargin i).registry = Finset.univ.image (D.topologyCell i) := by
  cases i with
  | inl i => exact L.cornerProducer_registry i _ _ _ _ _ _ hFine hWide hB hMargin (D.left i).q_margin
  | inr i => exact U.cornerProducer_registry i _ _ _ _ _ _ hFine hWide hB hMargin (D.right i).q_margin

theorem guard_package (guard : ℕ) (hFine : 0 < p.fine) (hGuard : 0 < guard)
    (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (hGap : lowerBand.upper + (guard : ℤ) ≤ upperBand.lower)
    (hWide : ∀ j : Fin 2, 2 * p.reach + (guard : ℤ) ≤ A.upper j.succ - A.lower j.succ)
    (hLead : guard + (p.a * p.M + p.packetGap) ≤ p.lead)
    (hOutput : p.a * p.M + p.packetGap ≤ p.outputHeight) (hGeometry : guard ≤ p.geometryGap)
    (hForeignOrder : ∀ r ∈ J, (foreign r).lower 0 ≤ (foreign r).upper 0) :
    (Pairwise fun i j => (D.seed i).SeparatedBy (D.seed j) (guard : ℤ)) ∧
    (∀ i j, i ≠ j → ∀ v w, (D.topologyCell i v).SeparatedBy (D.topologyCell j w) (guard : ℤ)) ∧
    (∀ i j, i ≠ j → ∀ v, (D.seed i).SeparatedBy (D.topologyCell j v) (guard : ℤ)) ∧
    (∀ i v, v ≠ 3 → (D.seed i).SeparatedBy (D.topologyCell i v) (guard : ℤ)) ∧
    (∀ i r, r ∈ J → (D.seed i).SeparatedBy (foreign r) (guard : ℤ)) := by
  apply realizedBilateralCap_guard_package L U D.q D.band
    (fun i => capEscapeEnvelope (insetCapProducerCorner L U i) (D.q i) p.wide)
    p.height p.wide p.lead p.outputHeight guard lowerBand upperBand p.reach D.receiver hFine hGuard hLower hUpper
  · intro i
    cases i with
    | inl i => exact (D.left i).band_bounds
    | inr i => exact (D.right i).band_bounds
  · exact hGap
  · exact fun i => (D.witness i).near_corner
  · exact hWide
  · exact fun i => (D.witness i).reflected_eq
  · exact fun i => (D.witness i).envelope
  · exact hLead
  · exact hOutput
  · exact hForeignOrder
  · intro i r hr
    have hf := (D.witness i).foreign_clear r hr
    exact ⟨hf.2.2.2.1.weaken_gap (Int.ofNat_le.mpr hGeometry), hf.2.2.2.2.weaken_gap (Int.ofNat_le.mpr hGeometry)⟩

theorem rod_width (i : InsetCapProducerIndex L U) :
    ∀ v j, j ≠ capEscapeTopologyNormal v →
      (D.topologyCell i v).upper j - (D.topologyCell i v).lower j ≤
        ((max p.height (max p.wide (3 * p.fine)) : ℕ) : ℤ) := by
  apply capEscapeTopologyCell_rod_width
  intro j
  cases i with
  | inl i => exact ((L.corner_data i.val i.property).2.1 j).2.2.le
  | inr i => exact ((U.corner_data i.val i.property).2.1 j).2.2.le

end ContinuousRectangleTilings.RealizedBilateralCapRelayData

end

/-! Exact mixed registry membership and one-long-axis width bounds.
The cap lead affects neither its exceptional axis nor its short widths. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem mixedProducerBoxRegistry_registered {ι κ τ : Type} [Fintype κ] [Fintype τ]
    (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
    (native : κ → HalfOpenLatticeBox 3) (cap : τ → Fin 4 → HalfOpenLatticeBox 3) :
    ∀ i Q, Q ∈ mixedProducerBoxRegistry native cap i →
      ∃ r ∈ mixedProducerRegistrySet (κ := κ) (τ := τ) J, mixedProducerCarrier foreign native cap r = Q := by
  intro i Q hQ
  cases i with
  | inl i =>
    have h : Q = native i := by simpa [mixedProducerBoxRegistry] using hQ
    exact ⟨.inr (.inl i), by simp [mixedProducerRegistrySet], h.symm⟩
  | inr i =>
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨.inr (.inr (i, v)), by simp [mixedProducerRegistrySet], rfl⟩

theorem mixedProducerRegistry_rod_width {ι κ τ : Type} [Fintype κ] [Fintype τ]
    (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3) (foreignNormal : ι → Fin 3)
    (native : κ → HalfOpenLatticeBox 3) (cap : τ → Fin 4 → HalfOpenLatticeBox 3)
    (foreignBound nativeBound capBound : ℕ)
    (hForeign : ∀ r ∈ J, ∀ j, j ≠ foreignNormal r →
      (foreign r).upper j - (foreign r).lower j ≤ (foreignBound : ℤ))
    (hNative : ∀ i j, j ≠ (0 : Fin 3) → (native i).upper j - (native i).lower j ≤ (nativeBound : ℤ))
    (hCap : ∀ i v j, j ≠ capEscapeTopologyNormal v →
      (cap i v).upper j - (cap i v).lower j ≤ (capBound : ℤ)) :
    ∀ r ∈ mixedProducerRegistrySet (κ := κ) (τ := τ) J, ∀ j,
      j ≠ mixedProducerNormal (κ := κ) (τ := τ) foreignNormal r →
      (mixedProducerCarrier foreign native cap r).upper j - (mixedProducerCarrier foreign native cap r).lower j ≤
        ((foreignBound + nativeBound + capBound : ℕ) : ℤ) := by
  have hF : (0 : ℤ) ≤ foreignBound := Int.natCast_nonneg _
  have hN : (0 : ℤ) ≤ nativeBound := Int.natCast_nonneg _
  have hC : (0 : ℤ) ≤ capBound := Int.natCast_nonneg _
  intro r hr j hj
  cases r with
  | inl r =>
    have h := hForeign r (by simpa [mixedProducerRegistrySet] using hr) j hj
    change (foreign r).upper j - (foreign r).lower j ≤ _
    push_cast
    omega
  | inr r =>
    cases r with
    | inl i =>
      have h := hNative i j hj
      change (native i).upper j - (native i).lower j ≤ _
      push_cast
      omega
    | inr p =>
      have h := hCap p.1 p.2 j hj
      change (cap p.1 p.2).upper j - (cap p.1 p.2).lower j ≤ _
      push_cast
      omega

end ContinuousRectangleTilings

end

/-! Construct the second collector on the actual mixed native/cap
registry. Every foreign carrier and every literal cap topology entry is
registered, and only the actual host is excluded from each seed guard. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition PrivateColumnPlacement RodTerminalEscapes
open scoped Classical



section

variable {ι κ τ : Type} [Fintype κ] [Fintype τ]
  {P : Finset (Box 3)} {M a : ℕ}
  (foreignIndex : Finset ι) (foreign : ι → HalfOpenLatticeBox 3) (foreignNormal : ι → Fin 3)
  (native : κ → HalfOpenLatticeBox 3) (cap : τ → Fin 4 → HalfOpenLatticeBox 3)
  (nativeK nativeGap : κ → ℕ) (capK capGap : τ → ℕ)
  (nativeX : ∀ i, ExteriorReceiver P M a (nativeK i) (nativeGap i) (native i))
  (capX : ∀ i, ExteriorReceiver P M a (capK i) (capGap i) (cap i 3))
  (nativeWindow : κ → HalfOpenLatticeBox 2) (capWindow : τ → HalfOpenLatticeBox 2)

local notation "Jmix" => mixedProducerRegistrySet (κ := κ) (τ := τ) foreignIndex
local notation "Rmix" => mixedProducerCarrier foreign native cap
local notation "normalMix" => mixedProducerNormal (κ := κ) (τ := τ) foreignNormal
local notation "ownMix" => mixedProducerOwn (ι := ι) (κ := κ) (τ := τ)
local notation "Xmix" => mixedProducerReceiver foreign native cap nativeK nativeGap capK capGap nativeX capX
local notation "windowMix" => Sum.elim nativeWindow capWindow
local notation "nativeSeed" => fun i => producerWindowSeed (nativeX i) (nativeWindow i)
local notation "capSeed" => fun i => producerWindowSeed (capX i) (capWindow i)

theorem exists_selectedMixedNativeCapProducerGeometry
    (mesh : ℕ+) (frameBound rodBound height N K gap margin length guard : ℕ)
    (A B : HalfOpenLatticeBox 2) (lower upper phase : ℤ)
    (hBase : B.IsNestedIn A) (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (hAxis : ∀ i, (Xmix i).axis = 0)
    (hWindowPositive : ∀ i j, (windowMix i).lower j < (windowMix i).upper j)
    (hFrameBound : ∀ i j, (windowMix i).upper j - (windowMix i).lower j ≤ (frameBound : ℤ))
    (hN : Fintype.card (κ ⊕ τ) ≤ N) (hK : (Jmix).card ≤ K)
    (hLength : (mesh : ℕ) ∣ length) (hMargin : (mesh : ℕ) ≤ margin)
    (hMarginPeriod : (mesh : ℕ) ∣ margin) (hGap : 1 ≤ gap) (hGuard : 0 < guard)
    (hSourceNormal : ∀ i, lower ≤ (Xmix i).sourceCollarStart height ∧
      (Xmix i).sourceCollarStart height + (height : ℤ) ≤ upper)
    (hWindowInside : ∀ i, (windowMix i).IsNestedIn B)
    (hRodWidth : ∀ r ∈ Jmix, ∀ j, j ≠ normalMix r → (Rmix r).upper j - (Rmix r).lower j ≤ (rodBound : ℤ))
    (hColumnRoom : ∀ j, 2 * (lookupWidth N (N + K) mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap : ℤ) + mesh + 2 * margin ≤ B.upper j - B.lower j)
    (hEscapeRoom : 2 * reach N mesh mesh mesh gap + mesh ≤ B.upper 1 - B.lower 1)
    (hSpineRoom : 2 * PrivateSpinePlacement.searchRadius N K mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap + mesh + 2 * margin ≤ B.upper 1 - B.lower 1)
    (hGuardSeed : radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
      gap + ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ))
    (hGuardPair : 2 * radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
      gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ))
    (hMovieRoom : (PrivateCommonInterval.budget N K mesh length (height + rodBound) gap : ℤ) + mesh + 2 * margin ≤ upper - lower)
    (hEndRoom : ((2 * margin + 5 * (mesh : ℕ) : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0)
    (hLateral : ∀ j, ((frameBound + 4 * (mesh : ℕ) + rodBound : ℕ) : ℤ) +
      2 * radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1
      (PrivateWrapper.selectedHullBound N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (nativeProducer : κ → LiteralProducer A) (capProducer : τ → LiteralProducer A)
    (hNativeRegistry : ∀ i, (nativeProducer i).registry = {native i})
    (hCapRegistry : ∀ i, (capProducer i).registry = Finset.univ.image (cap i))
    (hNativeSeedPair : Pairwise fun i j => (nativeSeed i).SeparatedBy (nativeSeed j) (guard : ℤ))
    (hNativePair : Pairwise fun i j => (native i).SeparatedBy (native j) (guard : ℤ))
    (hNativeOwn : ∀ i j, j ≠ i → (nativeSeed i).SeparatedBy (native j) (guard : ℤ))
    (hNativeForeign : ∀ i r, r ∈ foreignIndex → (nativeSeed i).SeparatedBy (foreign r) (guard : ℤ))
    (hCapSeedPair : Pairwise fun i j => (capSeed i).SeparatedBy (capSeed j) (guard : ℤ))
    (hCapPair : ∀ i j, i ≠ j → ∀ v w, (cap i v).SeparatedBy (cap j w) (guard : ℤ))
    (hCapOther : ∀ i j, i ≠ j → ∀ v, (capSeed i).SeparatedBy (cap j v) (guard : ℤ))
    (hCapOwn : ∀ i v, v ≠ 3 → (capSeed i).SeparatedBy (cap i v) (guard : ℤ))
    (hCapForeign : ∀ i r, r ∈ foreignIndex → (capSeed i).SeparatedBy (foreign r) (guard : ℤ))
    (hMixed : ∀ i j,
      (nativeSeed i).SeparatedBy (capSeed j) (guard : ℤ) ∧
      (∀ v, (nativeSeed i).SeparatedBy (cap j v) (guard : ℤ)) ∧
      (capSeed j).SeparatedBy (native i) (guard : ℤ) ∧
      (∀ v, (native i).SeparatedBy (cap j v) (guard : ℤ))) :
    ∃ T : κ ⊕ τ → HalfOpenLatticeBox 2,
      (∀ i, HasRegularEndpoints B mesh (T i)) ∧ (∀ i, (windowMix i).IsNestedIn (T i)) ∧
      let start := fun i => (Xmix i).sourceCollarStart height
      let producer := Sum.elim nativeProducer capProducer
    ∃ (q : κ ⊕ τ → Site 2) (y : κ ⊕ τ → ℤ) (level spineY left right : ℤ),
      PrivateWrapper.SelectedPlacement Jmix T Rmix normalMix ownMix start (fun _ => height) B lower upper phase
        N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin length q y level spineY ∧
      (∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
        (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j - (primitive mesh (T i) (q i) (y i) v).lower j) ∧
      RegularCutAt B mesh 0 left ∧ RegularCutAt B mesh 0 right ∧
      PrivateWrapper.leftEdge B margin ≤ left ∧ right ≤ PrivateWrapper.rightEdge B margin ∧
      (mesh : ℤ) ≤ right - left ∧ (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) ∧
      (∀ v, HasRegularEndpoints B mesh (RodPrivateColumns.transverse
        (PrivateWrapper.cell mesh T q y start (fun _ => height) level length left right spineY v))) ∧
      (∀ u ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY,
        lower ≤ u 0 ∧ u 0 < upper) ∧
      Disjoint (PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY)
        ((Jmix).biUnion fun r => (Rmix r).finsetCells) ∧
      ∀ z, RegionPathConnected LatticeUnitAdjacent
        (A.cells \ {p | liftSite z p ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY ∪
          Finset.univ.biUnion (fun i => (producer i).cells)}) ∧
        (A.cells \ {p | liftSite z p ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY ∪
          Finset.univ.biUnion (fun i => (producer i).cells)}).Nonempty := by
  obtain ⟨hPair, hCarrier, hRegistryPair⟩ := mixedProducer_complete_guards foreignIndex foreign native nativeSeed
    capSeed cap (guard : ℤ) hNativeSeedPair hNativePair hNativeOwn hNativeForeign hCapSeedPair hCapPair
    hCapOther hCapOwn hCapForeign hMixed
  have hSeedEq (i : κ ⊕ τ) : producerWindowSeed (Xmix i) (windowMix i) = Sum.elim nativeSeed capSeed i := by
    cases i <;> rfl
  let producer := Sum.elim nativeProducer capProducer
  have hRegistryEq (i : κ ⊕ τ) : (producer i).registry = mixedProducerBoxRegistry native cap i := by
    cases i with
    | inl i => exact hNativeRegistry i
    | inr i => exact hCapRegistry i
  have hReg : ∀ i ∈ (Finset.univ : Finset (κ ⊕ τ)), ∀ Q ∈ (producer i).registry,
      ∃ r ∈ Jmix, Rmix r = Q := by
    intro i _ Q hQ
    rw [hRegistryEq] at hQ
    exact mixedProducerBoxRegistry_registered foreignIndex foreign native cap i Q hQ
  have hProducerPair : ∀ i ∈ (Finset.univ : Finset (κ ⊕ τ)), ∀ j ∈ Finset.univ, i ≠ j →
      ∀ Q ∈ (producer i).registry, ∀ U ∈ (producer j).registry, Q.SeparatedBy U 1 := by
    intro i _ j _ hij Q hQ U hU
    rw [hRegistryEq] at hQ hU
    exact (hRegistryPair i j hij Q hQ U hU).weaken_gap (by exact_mod_cast hGuard)
  refine exists_selectedLiteralProducerOuterGeometry Jmix Rmix normalMix ownMix Xmix windowMix mesh frameBound rodBound
    height N K gap margin length A B lower upper phase hBase hInset hAxis hWindowPositive hFrameBound hN hK
    hLength hMargin hMarginPeriod hGap hSourceNormal hWindowInside hRodWidth hColumnRoom hEscapeRoom hSpineRoom
    ?_ ?_ hMovieRoom hEndRoom hLateral hBackboneRoom Finset.univ producer hReg hProducerPair
  · intro i r hr hne
    rw [hSeedEq]
    exact (hCarrier i r hr hne).weaken_gap hGuardSeed
  · intro i j hij
    rw [hSeedEq, hSeedEq]
    exact (hPair hij).weaken_gap hGuardPair

end

end ContinuousRectangleTilings

end

/-! Construct the complete projected phase wrapper from raw bounded
physical boxes and the actual reserved continuing catalogue. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes TerminalEscapePartition SparseDetours
open scoped Classical



theorem TwoAxisCondition.exists_uniformProjectedPhaseSpine_three_p2mProof_ad5b7be235d5 {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (fine : ℕ+) (physicalBound rodBound capDepth nativeCount foreignCount earlyGap : ℕ),
      fineMinimum ≤ (fine : ℕ) → (M : ℕ) ∣ (fine : ℕ) →
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    ∀ {κ ι : Type} [Fintype κ] (A : HalfOpenLatticeBox 3)
      (raw : κ → HalfOpenLatticeBox 3) (J I : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
      (normal helper : ι → Fin 3) (lo hi : ℤ) (grid : Site 3),
    Fintype.card κ ≤ nativeCount → J.card ≤ foreignCount →
    (∀ b : Bool, phaseCapSideDepth A lo hi b = 0 ∨ capMinimum ≤ phaseCapSideDepth A lo hi b) →
    lo - A.lower 0 ≤ (capDepth : ℤ) → A.upper 0 - hi ≤ (capDepth : ℤ) →
    ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap
      guard width height →
    let physical := Finset.univ.biUnion (fun i => (raw i).finsetCells)
    let outside := I.biUnion (fun r => (foreign r).finsetCells)
    finiteRegionCharge P (A.finsetCells \ physical) = 0 →
    Nonempty (ActualPositivePhaseSpine P A lo hi M fine grid physical outside J foreign
      (8 * (nativeCount + 8) + 1 + nativeCount + 32) earlyGap) := by
  obtain ⟨D₁, hD₁, nativeInit⟩ := hP.exists_projectedNativeStages_three
  obtain ⟨D₂, _, capInit⟩ := hP.exists_realizedBilateralInsetCapRelays_three
  obtain ⟨D₃, _, bulkInit⟩ := hP.exists_alignedHeterogeneousProducerPacketFill_three
  let D := max D₁ (max D₂ D₃)
  refine ⟨D, hD₁.trans_le (le_max_left _ _), ?_⟩
  intro M hM hD
  obtain ⟨minN, hMinN, nativeInit⟩ := nativeInit M hM ((le_max_left _ _).trans hD)
  obtain ⟨minC, _, capInit⟩ := capInit M hM (((le_max_left _ _).trans (le_max_right _ _)).trans hD)
  obtain ⟨minS, _, bulkInit⟩ := bulkInit M hM (((le_max_right _ _).trans (le_max_right _ _)).trans hD)
  let minimum := max minN (max minC minS)
  refine ⟨minimum, hMinN.trans_le (le_max_left _ _), ?_⟩
  intro a ha haM
  obtain ⟨capK, capMin, fineMin, columnMin, capFat, capClear, hCapMin, hFineMin, _, _, hCapClear, selectCaps⟩ :=
    capInit a (((le_max_left _ _).trans (le_max_right _ _)).trans ha) haM
  refine ⟨capMin, fineMin, hCapMin, hFineMin, ?_⟩
  intro fine physicalBound rodBound capDepth nativeCount foreignCount earlyGap hFineMin' hFinePeriod
  obtain ⟨nativeK, nativeFat, nativeClear, _, hNativeClear, selectNative⟩ :=
    nativeInit a ((le_max_left _ _).trans ha) haM physicalBound
  let oldCount := max nativeK capK
  obtain ⟨oldClear, _, selectBulk⟩ :=
    bulkInit a (((le_max_right _ _).trans (le_max_right _ _)).trans ha) haM oldCount
  let gap := nativeClear + capClear + oldClear
  let depth := a * (M : ℕ) + gap
  let n := nativeCount + 8
  let k := foreignCount + nativeCount + 32
  let rawK := foreignCount + nativeCount
  let rawRodBound := max physicalBound rodBound
  obtain ⟨mesh, hMeshPeriod, hMeshFine, fill⟩ := selectBulk n fine
  let U := projectedSpineEarlyScales M fine a nativeK capK nativeFat capFat gap
    physicalBound rawRodBound capDepth nativeCount rawK
  obtain ⟨V⟩ := exists_projectedSpineLateScales mesh U.outputFrameBound U.mixedRodBound n k depth earlyGap
    (wholeFingerWidth physicalBound U.firstMesh capDepth)
  let L := projectedCapBandScales M fine nativeCount foreignCount rodBound U.capHeight U.capWidth capFat
    columnMin capDepth V.collarHeight V.lead V.guard depth earlyGap V.lateral V.normal
  have hNatGap : nativeClear ≤ gap := by dsimp only [gap]; omega
  have hCapGap : capClear ≤ gap := by dsimp only [gap]; omega
  have hOldGap : oldClear ≤ gap := by dsimp only [gap]; omega
  have hCollar := hMeshPeriod.trans V.heightAligned
  have hLead := hMeshPeriod.trans V.leadAligned
  have hRim : 2 * (fine : ℕ) ≤ L.nativeRim := by
    have hh := L.nativeRim_spec.1
    omega
  obtain ⟨gN, wN, hN, hgN, hwN, hhN, chooseNative⟩ :=
    selectNative fine capK capFat gap rawRodBound capDepth nativeCount rawK L.nativeRim V.collarHeight
      hNatGap V.heightFloor hCollar hRim
  let guard := max gN (max (U.nativeReach + (L.normalGuard : ℤ))
    (2 * (((U.nativeReach.toNat + depth : ℕ) : ℤ)) + (V.guard : ℤ) + earlyGap))
  let width := max wN (L.transverseSize : ℤ)
  let height := max hN (max wN (L.normalSize : ℤ))
  refine ⟨guard, width, height, hgN.trans_le (le_max_left _ _), hwN.trans_le (le_max_left _ _),
    hhN.trans_le (le_max_left _ _), ?_⟩
  intro κ ι _ A raw J I foreign normal helper lo hi grid hNativeCount hForeignCount hCapDepth hCapLo hCapHi
    data physical outside hZero
  let plane : Site 2 := fun j => grid j.succ
  have hWidth (j : Fin 2) : (L.transverseSize : ℤ) ≤ A.upper j.succ - A.lower j.succ :=
    (le_max_right _ _).trans (data.transverseRoom j)
  obtain ⟨B, hB, hBSpine, hBCap, hTrim, hNear, hBPhase, hCapRoom, hCapApart⟩ := L.exists_core A plane hWidth
  have hwN : ∀ j, wN ≤ A.upper j - A.lower j := by
    refine Fin.cases ?_ (fun j => (le_max_left _ _).trans (data.transverseRoom j))
    have hl := data.lower
    have hhi := data.upper
    have hn := data.normalRoom
    have hw : wN ≤ height := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hgN' : gN ≤ guard := le_max_left _ _
  have hRawCount : (J.disjSum (Finset.univ : Finset κ)).card ≤ rawK := by
    rw [Finset.card_disjSum, Finset.card_univ]
    exact Nat.add_le_add hForeignCount hNativeCount
  obtain ⟨N⟩ := chooseNative A B raw (J.disjSum (Finset.univ : Finset κ)) (Sum.elim foreign raw)
    (Sum.elim normal (fun _ => 0)) Sum.inr lo hi lo grid hNativeCount hRawCount hwN data.rawNest
    (fun i j => ⟨(Int.ofNat_le.mpr (le_max_left _ _)).trans (data.rawSize i j).1, (data.rawSize i j).2⟩)
    (fun i j => ⟨(data.rawWalls i j).1.imp_right (hgN'.trans ·), (data.rawWalls i j).2.imp_right (hgN'.trans ·)⟩)
    data.registered_raw_width
    (fun i r hr hn => (data.registered_raw_separated i r hr hn).weaken_gap hgN')
    (fun i j hij => (data.rawPair hij).weaken_gap hgN')
    data.lower data.upper (Int.ModEq.refl _) data.phase hCapLo hCapHi ((le_max_left _ _).trans data.normalRoom)
    (fun j => ⟨(hNear j).1.le, (hNear j).2.le⟩)
  let reserve := (Finset.univ : Finset κ).disjSum I
  let reserved := Sum.elim N.E foreign
  have hRim' : ((3 * (fine : ℕ) : ℕ) : ℤ) ≤ (L.nativeRim : ℤ) := Int.ofNat_le.mpr L.nativeRim_spec.1
  obtain ⟨hShape, hReservedGrid, hReserved⟩ := data.reserve_for_native B fine.pos hNear (fun i => (N.nests i).2)
    (fun i j => (N.lateral i j).1)
    (fun i j => ⟨(N.lateral i j).2.1.1.imp_right (hRim'.trans ·), (N.lateral i j).2.1.2.imp_right (hRim'.trans ·)⟩)
    (fun i j => (N.lateral i j).2.2) N.capped
  have hTZ : lo ≤ hi := by
    have hh := data.normalRoom
    have hmin : hN ≤ height := le_max_left _ _
    omega
  have hNorm : (L.normalSize : ℤ) ≤ hi - lo :=
    ((le_max_right _ _).trans (le_max_right hN _)).trans data.normalRoom
  have hBands : ((2 * L.bandSpan J.card + L.middleGap : ℕ) : ℤ) ≤ hi - lo :=
    (Int.ofNat_le.mpr (L.normalSize_spec J.card hForeignCount).1).trans hNorm
  have hForOrder : ∀ r ∈ J, (foreign r).lower 0 ≤ (foreign r).upper 0 :=
    fun r hr => (data.foreignNest r hr 0).2.1
  obtain ⟨LC, UC, hBandLower, hBandMiddle, hBandUpper, hReachL, hReachU, sides⟩ :=
    selectCaps reserve reserved J foreign normal A B plane fine rodBound foreignCount U.capHeight U.capWidth
      V.lead V.collarHeight earlyGap gap L.geometryGap L.margin L.middleGap lo hi
      hCapDepth hFineMin' hFinePeriod hTrim hNear hBPhase hBCap hShape hReservedGrid
      hForOrder data.foreignWidth data.foreignWalls hForeignCount
      U.capHeightPeriod hLead hCollar U.capWidthGrid L.marginAligned hCapGap V.heightFloor
      U.capHeightFloor U.capWidthFloor hCapRoom L.geometryEarly L.marginFloor data.phase hBands
  let bandReach : ℤ := ((capDepth + L.bandSpan foreignCount : ℕ) : ℤ)
  have hBandReach : LC.upper ≤ A.lower 0 + bandReach ∧ A.upper 0 - bandReach ≤ UC.lower := by
    have hb : (L.bandSpan J.card : ℤ) ≤ (L.bandSpan foreignCount : ℤ) :=
      Int.ofNat_le.mpr (L.bandSpan_mono hForeignCount)
    change LC.upper - lo = (L.bandSpan J.card : ℤ) at hReachL
    change hi - UC.lower = (L.bandSpan J.card : ℤ) at hReachU
    dsimp only [bandReach]
    push_cast
    omega
  have hNativeNormal : ∀ i, ((raw i).lower 0 = A.lower 0 ∨
      A.lower 0 + U.nativeReach + (L.normalGuard : ℤ) ≤ (raw i).lower 0) ∧
      ((raw i).upper 0 = A.upper 0 ∨ (raw i).upper 0 + U.nativeReach + (L.normalGuard : ℤ) ≤ A.upper 0) := by
    intro i
    have hh : U.nativeReach + (L.normalGuard : ℤ) ≤ guard :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact ⟨(data.rawWalls i 0).1.imp_right (fun hx => by omega),
      (data.rawWalls i 0).2.imp_right (fun hx => by omega)⟩
  let p : InsetCapRelayParameters :=
    ⟨M, a, capK, gap, U.capHeight, U.capWidth, V.lead, V.collarHeight, earlyGap, L.geometryGap,
      L.margin, capFat, plane, fine, L.sideReach⟩
  obtain ⟨CL, CU, C⟩ := realizedBilateralCapRelayData_of_selection p A B reserve reserved lo hi J foreign LC UC (by intro b; cases b; exact sides false; exact sides true)
  let σ := InsetCapProducerIndex CL CU
  obtain ⟨hCapCount, hCover, hOrdSep, hCornerSep, hOrd⟩ := C.inventory data.lower hTZ data.upper
  rw [hReserved] at hCover
  have hEPos (i : κ) (j : Fin 3) : (N.E i).lower j < (N.E i).upper j := by
    have hs := (data.rawSize i j).1
    have hn := (N.nests i).1 j
    have hp : (0 : ℤ) < minimum := Int.natCast_pos.mpr (hMinN.trans_le (le_max_left _ _))
    omega
  let nativeProducer (i : κ) : LiteralProducer (tailLatticeBox A) :=
    .native (N.E i) (fun j => (N.nests i).2 j.succ) (fun j => hEPos i j.succ) (N.nonspanning i)
  let grow := U.nativeReach.toNat
  have hGrow : U.nativeReach ≤ (grow : ℤ) := by dsimp only [grow]; omega
  have hExtent (i : κ) (j : Fin 3) : (raw i).lower j - (N.E i).lower j ≤ (grow : ℤ) ∧
      (N.E i).upper j - (raw i).upper j ≤ (grow : ℤ) :=
    ⟨(N.extent i j).1.trans hGrow, (N.extent i j).2.trans hGrow⟩
  have hLargeGuard : 2 * (((grow + depth : ℕ) : ℤ)) + (V.guard : ℤ) + earlyGap ≤ guard :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hNativeSeedPair, hNativePair, hNativeSeedOther, hNativeSeedForeign⟩ :=
    nativeProducer_seed_guards raw N.E N.window (fun _ => nativeK) (fun _ => gap) N.outlet J foreign
      grow depth (V.guard : ℤ) (fun i => (hEPos i 0).le) (fun i => (N.frame i).2.1) hExtent
      (fun _ => le_rfl)
      (fun i j hij => (data.rawPair hij).weaken_gap (by omega))
      (fun i r hr => (data.rawForeign i r hr).weaken_gap (by
        have hn : (0 : ℤ) ≤ ((grow + depth : ℕ) : ℤ) := Int.natCast_nonneg _
        omega))
  have hNativeEarly (i : κ) (r : ι) (hr : r ∈ J) : (N.E i).SeparatedBy (foreign r) (earlyGap : ℤ) := by
    apply (HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := (grow : ℤ)) (budgetC := 0)) _
      (hExtent i) (fun _ => ⟨sub_self _ |>.le, sub_self _ |>.le⟩)
    apply (data.rawForeign i r hr).weaken_gap
    push_cast at hLargeGuard
    omega
  have hCapMarg : 3 * (fine : ℕ) ≤ L.margin := by
    have hh := L.marginFloor
    omega
  let capProducer := C.producer fine.pos U.capWidth.pos hB hCapMarg
  have hCapSpacing : LC.upper + (V.guard : ℤ) ≤ UC.lower := by
    have h := Int.ofNat_le.mpr L.middleGuard
    omega
  have hCapBand (i : σ) : if insetCapProducerUpper CL CU i then
      UC.lower ≤ C.band i ∧ C.band i + (((U.capHeight : ℕ) + V.lead + V.collarHeight : ℕ) : ℤ) ≤ UC.upper
    else LC.lower ≤ C.band i ∧ C.band i + (((U.capHeight : ℕ) + V.lead + V.collarHeight : ℕ) : ℤ) ≤ LC.upper := by
    cases i with
    | inl i => exact (C.left i).band_bounds
    | inr i => exact (C.right i).band_bounds
  have hCapLead : depth ≤ V.lead := by
    have hh := V.leadFloor
    omega
  obtain ⟨hCapSeedPair, hCapPair, hCapSeedOther, hCapSeedOwn, hCapSeedForeign⟩ :=
    C.guard_package V.guard fine.pos V.guardPositive hBandLower hBandUpper hCapSpacing hCapApart
      V.leadFloor V.heightFloor L.geometryGuard hForOrder
  have hNativeCap :=
    realizedNativeCap_mixed_guards CL CU N.E raw N.window (fun _ => nativeK) (fun _ => gap) N.outlet
      Sum.inl (fun i => ⟨Finset.inl_mem_disjSum.mpr (Finset.mem_univ i), rfl⟩)
      C.q C.band (fun i => capEscapeEnvelope (insetCapProducerCorner CL CU i) (C.q i) U.capWidth)
      U.capHeight U.capWidth V.lead V.collarHeight V.guard LC UC L.sideReach bandReach
      (L.normalGuard : ℤ) U.nativeReach (L.nativeRim : ℤ) depth C.receiver
      data.lower data.upper fine.pos hBandLower hBandUpper hCapBand hBandReach
      N.nests hEPos (fun i => (N.frame i).2.1) (fun i => N.extent i 0) hNativeNormal
      (fun i j => (N.lateral i j).2.1) L.nativeRim_spec.2
      (by dsimp only [bandReach, ProjectedCapBandScales.normalGuard]; push_cast; omega)
      (fun _ => le_rfl) (fun i => (C.witness i).near_corner) (fun i => (C.witness i).reflected_eq)
      (fun i => (C.witness i).envelope) hCapLead V.heightFloor hShape
  let topCell := C.topologyCell
  let capWindow := fun i : σ => square U.capWidth (C.q i)
  let mixedWindow := Sum.elim N.window capWindow
  let mixedX := mixedProducerReceiver foreign N.E topCell (fun _ => nativeK) (fun _ => gap)
    (fun _ => capK) (fun _ => gap) N.outlet C.receiver
  let registry := mixedProducerRegistrySet (κ := κ) (τ := σ) J
  let carrier := mixedProducerCarrier foreign N.E topCell
  let owner := mixedProducerOwn (ι := ι) (κ := κ) (τ := σ)
  let carrierNormal := mixedProducerNormal (κ := κ) (τ := σ) normal
  have hAxis (i : κ ⊕ σ) : (mixedX i).axis = 0 := by
    cases i with
    | inl i => exact (N.receiver i).1
    | inr i => exact (C.witness i).axis_eq
  have hWindowPos (i : κ ⊕ σ) (j : Fin 2) : (mixedWindow i).lower j < (mixedWindow i).upper j := by
    cases i with
    | inl i =>
      have hw := (N.frame i).2.2.1 j
      have hp : 0 < gap := hNativeClear.trans_le hNatGap
      change (N.window i).lower j < (N.window i).upper j
      apply sub_pos.mp
      rw [hw]
      apply Int.natCast_pos.mpr
      omega
    | inr i =>
      have hp : (0 : ℤ) < (U.capWidth : ℤ) := Int.natCast_pos.mpr U.capWidth.pos
      change C.q i j < C.q i j + (U.capWidth : ℤ)
      omega
  have hWindowBound (i : κ ⊕ σ) (j : Fin 2) :
      (mixedWindow i).upper j - (mixedWindow i).lower j ≤ (U.outputFrameBound : ℤ) := by
    cases i with
    | inl i =>
      change (N.window i).upper j - (N.window i).lower j ≤ _
      rw [(N.frame i).2.2.1 j]
      exact Int.ofNat_le.mpr (le_max_left _ _)
    | inr i =>
      change C.q i j + (U.capWidth : ℤ) - C.q i j ≤ _
      rw [add_sub_cancel_left]
      exact Int.ofNat_le.mpr (le_max_right _ _)
  have hWindowInside (i : κ ⊕ σ) : (mixedWindow i).IsNestedIn B := by
    cases i with
    | inl i => exact (N.frame i).1
    | inr i => exact (C.witness i).square_inside
  have hCount : Fintype.card (κ ⊕ σ) ≤ n := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add hNativeCount hCapCount
  have hRegCount : registry.card ≤ k := by
    rw [show registry = mixedProducerRegistrySet (κ := κ) (τ := σ) J from rfl, mixedProducerRegistrySet_card]
    exact Nat.add_le_add (Nat.add_le_add hForeignCount hNativeCount) (Nat.mul_le_mul_left 4 hCapCount)
  have hShortNative (i : κ) (j : Fin 3) (_ : j ≠ 0) :
      (N.E i).upper j - (N.E i).lower j ≤ ((physicalBound + 2 * grow : ℕ) : ℤ) := by
    have he := hExtent i j
    have hw := (data.rawSize i j).2
    push_cast
    omega
  have hShortForeign (r : ι) (hr : r ∈ J) (j : Fin 3) (hj : j ≠ normal r) :
      (foreign r).upper j - (foreign r).lower j ≤ (rawRodBound : ℤ) :=
    (data.foreignWidth r hr j hj).trans (Int.ofNat_le.mpr (le_max_right _ _))
  have hRods : ∀ r ∈ registry, ∀ j, j ≠ carrierNormal r →
      (carrier r).upper j - (carrier r).lower j ≤ (U.mixedRodBound : ℤ) :=
    mixedProducerRegistry_rod_width J foreign normal N.E topCell rawRodBound (physicalBound + 2 * grow)
      (max (U.capHeight : ℕ) (max (U.capWidth : ℕ) (3 * (fine : ℕ))))
      hShortForeign hShortNative C.rod_width
  have hCapIn : ∀ i : σ, lo ≤ (C.receiver i).sourceCollarStart V.collarHeight ∧
      (C.receiver i).sourceCollarStart V.collarHeight + (V.collarHeight : ℤ) ≤ hi := by
    apply bilateralCapProducer_sourceCollar_range CL CU C.q C.band U.capHeight U.capWidth V.lead V.collarHeight
      V.collarHeight LC UC C.receiver (fun i => (C.witness i).reflected_eq) hBandLower hBandUpper hCapBand
    change LC.upper + ((V.guard + V.collarHeight : ℕ) : ℤ) ≤ UC.lower at hBandMiddle
    push_cast at hBandMiddle
    have hg : (0 : ℤ) ≤ V.guard := Int.natCast_nonneg _
    omega
  have hSource (i : κ ⊕ σ) : lo ≤ (mixedX i).sourceCollarStart V.collarHeight ∧
      (mixedX i).sourceCollarStart V.collarHeight + (V.collarHeight : ℤ) ≤ hi := by
    cases i with
    | inl i => exact ⟨(N.normalCollar i).1, (N.normalCollar i).2.1⟩
    | inr i => exact hCapIn i
  have hSourcePhases (i : κ ⊕ σ) :
      (mixedX i).sourceCollarStart V.collarHeight ≡ lo [ZMOD (M : ℤ)] ∧
      (mixedX i).sourceCollarStart V.collarHeight + (V.collarHeight : ℤ) ≡ lo [ZMOD (M : ℤ)] := by
    cases i with
    | inl i => exact (N.normalCollar i).2.2
    | inr i => exact C.sourceCollar_phases V.collarHeight hCollar data.phase i
  have hNormalSpace : (V.normal : ℤ) ≤ hi - lo :=
    (Int.ofNat_le.mpr (L.normalSize_spec J.card hForeignCount).2).trans hNorm
  have hCore (j : Fin 2) : (tailLatticeBox A).lower j < B.lower j ∧ B.upper j < (tailLatticeBox A).upper j := by
    have hp : (0 : ℤ) < (fine : ℤ) := Int.natCast_pos.mpr fine.pos
    have ht := hTrim j
    change A.lower j.succ < B.lower j ∧ B.upper j < A.upper j.succ
    omega
  have hCapRegistry (i : σ) : (capProducer i).registry = Finset.univ.image (topCell i) :=
    C.producer_registry fine.pos U.capWidth.pos hB hCapMarg i
  obtain ⟨T, _, hEnlarge, q, y, level, spineY, left, right, placed, hLive, _, _, hLeft, hRight,
    hSpineWidth, hColumns, hSpineGrid, hRange, hApart, hPath⟩ :=
    exists_selectedMixedNativeCapProducerGeometry J foreign normal N.E topCell
      (fun _ => nativeK) (fun _ => gap) (fun _ => capK) (fun _ => gap) N.outlet C.receiver N.window capWindow
      mesh U.outputFrameBound U.mixedRodBound V.collarHeight n k V.gap V.margin V.length V.guard
      (tailLatticeBox A) B lo hi lo hB hCore hAxis hWindowPos hWindowBound hCount hRegCount
      V.lengthAligned V.marginAtLeast V.marginAligned (mesh.pos.trans_le V.gapAtLeast) V.guardPositive
      hSource hWindowInside hRods (fun j => V.column.trans (hBSpine j)) (V.escape.trans (hBSpine 1))
      (V.spine.trans (hBSpine 1)) V.seed V.pair (V.movieRoom.trans hNormalSpace) (V.endRoom.trans (hBSpine 0))
      (fun j => V.radiusRoom.trans_le (hBSpine j)) (fun j => V.backbone.trans (hBSpine j))
      nativeProducer capProducer (fun _ => rfl) hCapRegistry
      hNativeSeedPair hNativePair hNativeSeedOther hNativeSeedForeign hCapSeedPair hCapPair hCapSeedOther
      hCapSeedOwn hCapSeedForeign hNativeCap
  have hReceiverHeight (i : κ ⊕ σ) : (mixedX i).height = V.collarHeight := by
    cases i with
    | inl i => exact (N.receiver i).2
    | inr i => exact (C.witness i).height_eq
  have hPacketCount (i : κ ⊕ σ) : (mixedX i).packet.count ≤ oldCount := by
    cases i with
    | inl i => exact (N.outlet i).packet.count_le.trans (le_max_left _ _)
    | inr i => exact (C.receiver i).packet.count_le.trans (le_max_right _ _)
  have hFrame (i : κ ⊕ σ) (j : Fin 2) :
      (T i).lower j ≤ (mixedX i).frame.frame.box.lower j.succ ∧
      (mixedX i).frame.frame.box.upper j.succ ≤ (T i).upper j := by
    have hen := hEnlarge i j
    cases i with
    | inl i => exact ⟨hen.1.trans ((N.frame i).2.2.2 j).1, ((N.frame i).2.2.2 j).2.trans hen.2.2⟩
    | inr i =>
      have h := (C.witness i).frame_inside j
      exact ⟨hen.1.trans h.1, h.2.trans hen.2.2⟩
  obtain ⟨hOut, hOutPair, hFill⟩ := fill mixedX placed left right hSpineWidth hColumns
    (fun _ => V.heightAtLeast) V.lengthAtLeast V.gapAtLeast hLive hPacketCount hAxis
    (fun i => by rw [hReceiverHeight i]; cases i <;> exact V.heightFloor)
    (fun i => (hReceiverHeight i).le) (fun i => by cases i <;> exact hOldGap) hFrame
  have hRelayNormal : ∀ i v, (C.cell i v).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (C.cell i v).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (C.cell i v).upper 0 ≡ lo [ZMOD (M : ℤ)] :=
    fun i v => by
      have h := (C.witness i).normal_phase v
      have hc : insetCapProducerCut CL CU i ≡ lo [ZMOD (M : ℤ)] := by
        cases i
        · exact Int.ModEq.refl lo
        · exact data.phase
      have hh : LC.upper ≤ UC.lower := by
        have hg : (0 : ℤ) ≤ V.guard := Int.natCast_nonneg _
        omega
      exact ⟨C.relay_nested hB hBandLower hBandUpper hh i v, h.1.trans hc, h.2.trans hc⟩
  let prod := Sum.elim nativeProducer capProducer
  let src := fun i => (mixedX i).sourceCollarStart V.collarHeight
  let ht := fun _ : κ ⊕ σ => V.collarHeight
  let core := PrivateWrapper.cell mesh T q y src ht level V.length left right spineY
  let W := wholeNativeSpineCell core N.E C.cell lo hi
  have hProducerCells (i : κ ⊕ σ) : (prod i).cells =
      Sum.elim (fun i => (N.E i).finsetCells) (fun i => Finset.univ.biUnion fun v => (C.cell i v).finsetCells) i := by
    cases i with
    | inl i => rfl
    | inr i => exact C.producer_cells fine.pos U.capWidth.pos hB hCapMarg i
  have hProducerReg (i : κ ⊕ σ) : (prod i).registry = mixedProducerBoxRegistry N.E topCell i := by
    cases i with
    | inl i => rfl
    | inr i => exact hCapRegistry i
  obtain ⟨_, _, hRegistryPair⟩ := mixedProducer_complete_guards J foreign N.E
    (fun i => producerWindowSeed (N.outlet i) (N.window i)) C.seed topCell (V.guard : ℤ)
    hNativeSeedPair hNativePair hNativeSeedOther hNativeSeedForeign hCapSeedPair hCapPair
    hCapSeedOther hCapSeedOwn hCapSeedForeign hNativeCap
  have hPair (i j : κ ⊕ σ) (hij : i ≠ j) (Q : HalfOpenLatticeBox 3) (hQ : Q ∈ (prod i).registry)
      (R : HalfOpenLatticeBox 3) (hR : R ∈ (prod j).registry) : Q.SeparatedBy R 1 := by
    rw [hProducerReg i] at hQ
    rw [hProducerReg j] at hR
    exact (hRegistryPair i j hij Q hQ R hR).weaken_gap (Int.ofNat_le.mpr V.guardPositive)
  have hRegister (r : ι) (hr : r ∈ J) : Sum.inl r ∈ registry := Finset.inl_mem_disjSum.mpr hr
  have hOuter : outside ⊆ registry.biUnion (fun r => (carrier r).finsetCells) := by
    intro u hu
    obtain ⟨r, hr, he⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨.inl r, hRegister r (data.continuingSub hr), he⟩
  have hCapEarly (i : σ) (r : ι) (hr : r ∈ J) (v : Fin 4) : (C.cell i v).SeparatedBy (foreign r) (earlyGap : ℤ) := by
    have h := (C.witness i).foreign_clear r hr
    have hg := Int.ofNat_le.mpr L.geometryEarly
    fin_cases v
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1.weaken_gap hg
    · exact h.2.2.2.1.weaken_gap hg
  have hForeignProd (i : κ ⊕ σ) (r : ι) (hr : r ∈ I) : Disjoint (prod i).cells (foreign r).finsetCells := by
    rw [hProducerCells]
    have hG : (0 : ℤ) ≤ earlyGap := Int.natCast_nonneg _
    cases i with
    | inl i => exact (hNativeEarly i r (data.continuingSub hr)).disjoint_finsetCells hG
    | inr i =>
      apply Finset.disjoint_left.mpr
      intro u hu hf
      obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp ((hCapEarly i r (data.continuingSub hr) v).disjoint_finsetCells hG) hu hf
  have hLeftBase : B.lower 0 ≤ left := by
    have hm : (0 : ℤ) ≤ V.margin := Int.natCast_nonneg _
    have hl := hLeft
    unfold PrivateWrapper.leftEdge at hl
    omega
  have hRightBase : right ≤ B.upper 0 := by
    have hm : (0 : ℤ) ≤ V.margin := Int.natCast_nonneg _
    have hr := hRight
    unfold PrivateWrapper.rightEdge at hr
    omega
  have hNativeGrid (i : κ) (j : Fin 3) (hj : j ≠ 0) :
      (N.E i).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine ∧
      (N.E i).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine := by
    obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact (N.lateral i t).2.2
  have hCapGrid (i : σ) (v : Fin 4) (j : Fin 3) (hj : j ≠ 0) :
      (C.cell i v).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine ∧
      (C.cell i v).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine := by
    obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact (C.witness i).grid v t
  let output := Sum.elim (fun i => (N.outlet i).output) C.output
  have hOutputEq (i : κ ⊕ σ) : output i = (mixedX i).output := by cases i <;> rfl
  let arena := PrivateWrapper.arena mesh T q y src ht level V.length left right spineY
  have hOut' (i : κ ⊕ σ) : output i ⊆ arena := by rw [hOutputEq]; exact hOut i
  have hOutPair' : Pairwise fun i j => Disjoint (output i) (output j) := by
    intro i j hij
    rw [hOutputEq, hOutputEq]
    exact hOutPair hij
  have hFill' (hz : finiteRegionCharge P (arena \ Finset.univ.biUnion output) = 0) :
      FiniteRegionTiling P (arena \ Finset.univ.biUnion output) := by
    have he : Finset.univ.biUnion output = Finset.univ.biUnion (fun i => (mixedX i).output) :=
      Finset.biUnion_congr rfl (fun i _ => hOutputEq i)
    rw [he] at hz ⊢
    exact hFill hz
  have hPos :=
    hP.positivePhaseSpine_of_selectedMixedCollector M hM A B lo hi lo grid data.ambientOrder
      data.lower hTZ data.upper data.phase (Int.ModEq.refl lo) mesh fine hMeshPeriod hMeshFine hB hTrim hBPhase
      registry carrier carrierNormal owner T q y src ht n k _ V.gap V.margin V.length level left right spineY
      placed hLeftBase hRightBase hSpineWidth (fun _ => V.heightAtLeast) V.lengthAtLeast V.gapAtLeast
      hSource hSourcePhases hLive N.E C.cell nativeProducer capProducer I foreign helper
      (fun r hr => data.foreignNest r (data.continuingSub hr)) data.continuingPeriod data.continuingPair
      (CL.ordinary ∪ CU.ordinary) (fun i => (raw i).finsetCells) (fun i => (N.outlet i).output)
      C.cornerRegion C.output
      hSpineGrid hRange hApart hOuter hForeignProd hProducerCells
      (fun i Q hQ => mixedProducerBoxRegistry_registered J foreign N.E topCell i Q (hProducerReg i ▸ hQ))
      hPair hPath (fun i => ⟨(N.nests i).2, N.phases i⟩)
      hRelayNormal hNativeGrid hCapGrid hZero hCover hOrdSep hOrd hCornerSep
      (fun i => (N.nests i).1.finsetCells_subset) N.tile C.positive hOut' hOutPair' hFill'
  have hKey : Fintype.card (PrivateWrapper.Index mesh T q y ⊕ (κ ⊕ (σ × Fin 4))) ≤
      8 * (nativeCount + 8) + 1 + nativeCount + 32 := by
    have hCoreCount : Fintype.card (PrivateWrapper.Index mesh T q y) ≤ 8 * n + 1 :=
      (PrivateWrapper.index_card_le mesh mesh.pos T q y).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hCount) 1)
    have hTailCount : Fintype.card (κ ⊕ (σ × Fin 4)) ≤ nativeCount + 32 := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      exact Nat.add_le_add hNativeCount (Nat.mul_le_mul_right 4 hCapCount)
    calc
      _ ≤ (8 * n + 1) + (nativeCount + 32) := by
        rw [Fintype.card_sum]
        exact Nat.add_le_add hCoreCount hTailCount
      _ = _ := by dsimp only [n]; omega
  refine ⟨⟨_, inferInstance, W, hKey, hPos, ?_⟩⟩
  intro r hr i
  exact placed.wholeNativeSpine_separated_foreign left right hLeft hRight N.E C.cell (.inl r)
    (hRegister r hr) (fun t => by cases t <;> simp [mixedProducerOwn]) (earlyGap : ℤ)
    (Int.ofNat_le.mpr V.gapFloor) (fun i => hNativeEarly i r hr) (fun i v => hCapEarly i r hr v) i

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniformProjectedPhaseSpine_three_p2mProof_ad5b7be235d5 := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniformProjectedPhaseSpine_three_p2mProof_ad5b7be235d5
