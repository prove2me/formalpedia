-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedSelectedWallRealizedEvent_sourceCountsFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:21:22.550418+00:00
-- url     : https://prove2.me/submissions/4312c0aa-55f9-4d76-be50-eb9f01bec462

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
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
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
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
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_07.hex_50.Def_RectangleTilingsEventStationaryGuardBox
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_de.hex_61.Def_RectangleTilingsActualStartingSlots
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
import Definitions.hex_2f.hex_62.Def_RectangleTilingsRegularLeadCohortCore
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_ff.hex_51.Def_RectangleTilingsProjectedCornerTubeClearance
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_a3.hex_d6.Def_RectangleTilingsStartingStreamEnclosure
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_a4.hex_6e.Def_RectangleTilingsLiteralStageLimits
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3a.hex_fa.Def_RectangleTilingsStartingDirectGuardEnclosure
import Definitions.hex_82.hex_bf.Def_RectangleTilingsJointNativeOwnerReceivers
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_de.hex_de.Def_RectangleTilingsStartingCollarTrimmedInput
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_af.hex_d6.Def_RectangleTilingsShoulderedSelectedPreparedWallEvent
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_df.hex_48.Def_RectangleTilingsWallEventSourceOrder
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_30.hex_27.Def_RectangleTilingsShoulderedUpperPrimitives
import Definitions.hex_f8.hex_43.Def_RectangleTilingsShoulderedUniformWallActualGuardedEvent
import Definitions.hex_9e.hex_0c.Def_RectangleTilingsShoulderedOrientedPreparedWallEvent
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_e8.hex_b6.Def_RectangleTilingsOrdinarySourceFarMargin
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_59.hex_d1.Def_RectangleTilingsOrdinaryNativeOwnerNode
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Theorems.hex_68.hex_e8.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_uniformShoulderedOrientedWallPreparedRealizedEvent_sourceCountsFirst_four
import Theorems.hex_3c.hex_cc.Thm_ContinuousRectangleTilings_StartingColumnCollar_directGuard_disjoint_nativePath
import Theorems.hex_ec.hex_14.Thm_ContinuousRectangleTilings_LiteralCohortTags_selectedEventBody_geometry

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

/-! Exact finite grouping of physical endpoint slots in a periodic band. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open scoped BigOperators

variable {ι : Type}









variable (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

















theorem groups_pairwiseDisjoint : Pairwise fun z z' : Cut S level len start top =>
    Disjoint (groups S level len start top z) (groups S level len start top z') := by
  intro z z' h
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  exact h (Subtype.ext (((mem_groups S level len start top).mp ht).symm.trans
    ((mem_groups S level len start top).mp ht')))





















end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Jointly select private far columns after fixed-width native F/G exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton







theorem horizontal_eq_normal_or_turn {i : Fin 3} (hi : i ≠ 2) {j : Fin 3} (hj : j ≠ 2) :
    j = i ∨ j = openCornerTurnAxis i := by
  fin_cases i <;> fin_cases j <;> simp_all [openCornerTurnAxis]







namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T fat minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T fat minSpan turnMargin extra F f L s axis cut)





end FixedApertureBentExit



end ContinuousRectangleTilings

end

/-! The full selected cohort room protects the exact newborn array inside it. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

open scoped BigOperators



theorem separatedBy_of_disjoint_fullRoom
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {input : Finset (Site 3)} {core room : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}
    (X : PhysicalCohortArrayPattern P M movie input core scale gap front bound)
    {rim : ℤ} (hRim : 0 < rim) (hMargins : AnnularRoomMargins room core rim)
    (S : HalfOpenLatticeBox 3) (hPos : ∀ j, S.lower j < S.upper j)
    (hDis : Disjoint S.finsetCells room.finsetCells)
    (p : Fin X.count) :
    S.SeparatedBy (arrayFootprint movie (X.array p) scale) (rim + (gap : ℤ)) := by
  have hRoomPos (j : Fin 3) : room.lower j < room.upper j := by
    have hm := hMargins.nested hRim.le j
    have hc := hMargins j none
    simp only [annularGridInterval] at hc
    omega
  have hCell : Disjoint S.cells room.cells := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hDis ((S.mem_finsetCells_iff x).mpr hx) ((room.mem_finsetCells_iff x).mpr hy)
  obtain ⟨j, hj | hj⟩ := HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint hPos hRoomPos hCell
  · have hLower := hMargins j (some false)
    have hArray := (X.clearance p j).1
    simp only [annularGridInterval] at hLower
    exact ⟨j, Or.inl (by omega)⟩
  · have hUpper := hMargins j (some true)
    have hArray := (X.clearance p j).2
    simp only [annularGridInterval] at hUpper
    exact ⟨j, Or.inr (by omega)⟩

end ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

end

/-! Exact two-face collar at a physical column that persists after a starting cut. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings



namespace StartingColumnCollar

variable (C : StartingColumnCollar)



































/-- The residual auxiliary slabs themselves have the desired spatial
clearance before any auxiliary tiling or port window is chosen. -/
theorem far_separated (k : Fin 2) (margin : ℤ) (hMargin : margin ≤ (C.collarWidth k : ℤ)) :
    (C.far k).SeparatedBy C.original.footprint margin := by
  refine ⟨normal k, ?_⟩
  fin_cases k
  · change margin ≤ (C.collarWidth 0 : ℤ) at hMargin
    cases hs : C.reflected 1 <;>
      simp [far, normal, original, openCornerArenas, openCornerRect, openCornerBox, hs, Nat.cast_add] <;> omega
  · change margin ≤ (C.collarWidth 1 : ℤ) at hMargin
    cases hs : C.reflected 2 <;>
      simp [far, normal, original, openCornerArenas, openCornerRect, openCornerBox, hs, Nat.cast_add] <;> omega



end StartingColumnCollar
end ContinuousRectangleTilings

end

/-! A real coarse tube keeps the native and regular nodes separated. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton









theorem nativeWideLead_disjoint_ownNodes (R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3) (reflected : Bool) :
    Disjoint (nativeWideLeadTube R T coarse reflected false).cells R.cells ∧
      Disjoint (nativeWideLeadTube R T coarse reflected false).cells (placedGridRoom T coarse).cells := by
  constructor <;> apply Set.disjoint_left.mpr <;> intro x hx hy
  all_goals
    have h := hx 2
    have h' := hy 2
    cases reflected <;> simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab] at h <;> omega









end ContinuousRectangleTilings

end

/-! Literal width and phase budgets for widened native delivery rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



/-- In either horizontal coordinate, the far room stands at the
original exit span or at that exit's actual turn endpoint. -/
theorem FixedApertureBentExit.farRoom_outward_near
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (hAxis : axis ≠ 2) (j : Fin 3) (hj : j ≠ 2) :
    let a := openCornerAnchor F s
    let R := placedGridRoom T X.far
    let z := if j = axis then (openCornerReach f L j : ℤ) + X.native.span else cut + X.turn
    if s j then R.upper j = a j - z else R.lower j = a j + z := by
  intro a R z
  rcases horizontal_eq_normal_or_turn hAxis hj with h | h
  · subst j
    have hp := X.native.profile.end_face
    have hs' := X.same axis (openCornerTurnAxis_ne axis).symm
    cases hs : s axis <;>
      simp [R, z, a, placedGridRoom, hs', openCornerGridExitLink, openCornerBox, hs] at hp ⊢ <;> omega
  · subst j
    have hp := X.turn_plane
    have hn := openCornerTurnAxis_ne axis
    cases hs : s (openCornerTurnAxis axis) <;>
      simp [R, z, a, hn, hs] at hp ⊢ <;> omega





end ContinuousRectangleTilings

end

/-! The starting collar fits before the actual native G escape. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Every one of the literal seven G-path boxes is beyond y = L_y.
In particular widening the late room cannot enter an early collar
when the actual outward span pays for the widening. -/
theorem FixedApertureBentExit.startingPathBox_outward
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (hWing : wing ≤ X.native.span) (k : Fin 7) :
    let a := openCornerAnchor F s
    let B := X.nativePathBox R wing plane k
    if s 1 then B.upper 1 ≤ a 1 - (L 1 : ℤ) else a 1 + (L 1 : ℤ) ≤ B.lower 1 := by
  intro a B
  have hTurn : openCornerTurnAxis (1 : Fin 3) = 0 := by decide
  have hSame : X.far 1 = X.native.site 1 := X.same 1 (by rw [hTurn]; decide)
  have hRoom := X.farRoom_outward_near (by decide : (1 : Fin 3) ≠ 2) 1 (by decide)
  have hT := Int.natCast_nonneg T
  have hf := Int.natCast_nonneg (f 1)
  have hSpan := Int.ofNat_le.mpr hWing
  change (if s 1 then (placedGridRoom T X.far).upper 1 = a 1 - ((openCornerReach f L 1 : ℤ) + X.native.span)
    else (placedGridRoom T X.far).lower 1 = a 1 + ((openCornerReach f L 1 : ℤ) + X.native.span)) at hRoom
  cases hs : s 1 <;>
    simp only [hs, Bool.false_eq_true, if_false, if_true, placedGridRoom,
      openCornerReach, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_add] at hRoom ⊢
  all_goals
    fin_cases k <;>
      simp [B, FixedApertureBentExit.nativePathBox, StackedPhysicalExit.literalArmCore,
        StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox, openCornerReach,
        placedGridBend, nativeDeliveryColumn, nativeLandingRoom, HalfOpenLatticeBox.axisSlab,
        hTurn, placedGridRoom, placedGridCore, hs, ← hSame, Nat.cast_add, a] at hRoom ⊢ <;> omega

/-- The full expanded G terminal and its continuation are physically
disjoint. The continuation also keeps the claimed clearance from
the actual persistent F on the original absorption-normal axis. -/
theorem FixedApertureBentExit.startingCollar_disjoint_and_clear
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (hWing : wing ≤ X.native.span)
    (w u : Fin 2 → ℕ) (clearance : ℤ)
    (hY : f 1 + w 0 ≤ L 1) (hClear : clearance ≤ (L 1 : ℤ) - f 1) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    (∀ p, Disjoint (C.upperPiece p).finsetCells (X.nativePathCore R wing plane)) ∧
      ∀ k, (X.nativePathBox R wing plane k).SeparatedBy C.original.footprint clearance := by
  intro C
  let a := openCornerAnchor F s
  let B := X.nativePathBox R wing plane
  have hOut (k : Fin 7) : if s 1 then (B k).upper 1 ≤ a 1 - (L 1 : ℤ)
      else a 1 + (L 1 : ℤ) ≤ (B k).lower 1 := X.startingPathBox_outward R wing plane hWing k
  have hBefore (p : Fin 5) {x : Site 3} (hx : x ∈ (C.upperPiece p).finsetCells) :
      openCornerCoordinate a s x 1 < L 1 := by
    change openCornerCoordinate (openCornerAnchor F s) s x 1 < L 1
    have hy := Int.ofNat_le.mpr hY
    have hw := Int.natCast_nonneg (w 0)
    fin_cases p <;>
      simp [C, StartingColumnCollar.upperPiece, StartingColumnCollar.face, StartingColumnCollar.corner,
        StartingColumnCollar.far, mem_openCornerRect, Nat.cast_add] at hx <;> omega
  refine ⟨?_, ?_⟩
  · intro p
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [← X.nativePathBox_cover R wing plane] at hy
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hy
    have h1 := ((B k).mem_finsetCells_iff x).mp hk 1
    have h2 := hOut k
    have h3 := hBefore p hx
    cases hs : s 1 <;> simp [hs, openCornerCoordinate] at h2 h3 <;> omega
  · intro k
    refine ⟨1, ?_⟩
    have hh := hOut k
    cases hs : s 1 <;>
      simp [C, a, B, StartingColumnCollar.original, openCornerArenas, openCornerRect, openCornerBox, hs] at hh ⊢ <;>
      omega

end ContinuousRectangleTilings

end

/-! Select the literal direct collar and Q outlet on an actual starting-parked owner. -/
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags RectilinearNetworkSkeleton



theorem FixedApertureBentExit.reindexAxis_readback
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis axis' : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (h : axis = axis') :
    (X.reindexAxis h).far = X.far ∧ (X.reindexAxis h).native.span = X.native.span ∧
      (X.reindexAxis h).turn = X.turn := by cases h; exact ⟨rfl, rfl, rfl⟩






end ContinuousRectangleTilings

end

/-! Read the literal original footprint and periodic carrier from each actual native enclosure. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags



/-- All of the physical carrier fits the actual inner native node.
The two grown base coordinates use the literal selected M-lengths. -/
theorem openCornerCarrier_nested_nativeNode
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (lo hi : Site 3)
    (hFL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) ≤ hi j) :
    (openCornerArenas a s f L).carrier.IsNestedIn (openCornerBox a s lo hi) := by
  intro j
  have h₁ := hLo j
  have h₂ := hHi j
  have h₃ := hFL j
  fin_cases j
  · cases hs : s 0 <;>
      simp [openCornerArenas, openCornerRect, openCornerBox, openCornerReach, hs] at h₁ h₂ h₃ ⊢ <;> omega
  · cases hs : s 1 <;>
      simp [openCornerArenas, openCornerRect, openCornerBox, openCornerReach, hs] at h₁ h₂ h₃ ⊢ <;> omega
  · cases hs : s 2 <;>
      simp [openCornerArenas, openCornerRect, openCornerBox, openCornerReach, hs] at h₁ h₂ h₃ ⊢ <;> omega



end ContinuousRectangleTilings

end

/-! Combine the actual disjoint cohort layouts while retaining every literal room and link. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.ProtectedNetworkLayout

variable {Z : Type} {V E : Z → Type} {g : ℤ}
  [∀ z, Fintype (V z)] [∀ z, Fintype (E z)]







theorem sigmaFamily_arena [Fintype Z] (L : ∀ z, ProtectedNetworkLayout (V z) (E z) g)
    (hSep : Pairwise fun z u => Disjoint (L z).arena (L u).arena) :
    (sigmaFamily L hSep).arena = Finset.univ.biUnion (fun z => (L z).arena) := by
  classical
  ext x
  simp only [arena, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨z, v⟩ | ⟨z, e⟩, hx⟩
    · exact ⟨z, .inl v, hx⟩
    · exact ⟨z, .inr e, hx⟩
  · rintro ⟨z, v | e, hx⟩
    · exact ⟨.inl ⟨z, v⟩, hx⟩
    · exact ⟨.inr ⟨z, e⟩, hx⟩



end ContinuousRectangleTilings.ProtectedNetworkLayout

end

/-! Literal site exclusion implies a uniform projected separation bound. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox



theorem separatedBy_iff_disjoint_guardNeighborhood {d : ℕ} (B S : HalfOpenLatticeBox d)
    (gap : ℤ) (hg : 0 ≤ gap) (hB : ∀ j, B.lower j < B.upper j) (hS : ∀ j, S.lower j < S.upper j) :
    B.SeparatedBy S gap ↔ Disjoint B.cells (S.guardNeighborhood gap).cells := by
  constructor
  · rintro ⟨j, h | h⟩
    all_goals
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hp := hx j
      have hq := hy j
      change S.lower j - gap ≤ x j ∧ x j < S.upper j + gap at hq
      omega
  · intro h
    have hR (j : Fin d) : (S.guardNeighborhood gap).lower j < (S.guardNeighborhood gap).upper j := by
      change S.lower j - gap < S.upper j + gap
      have hp := hS j
      omega
    obtain ⟨j, hj | hj⟩ := separatedBy_zero_of_cells_disjoint hB hR h
    · refine ⟨j, Or.inl ?_⟩
      change B.upper j + 0 ≤ S.lower j - gap at hj
      omega
    · refine ⟨j, Or.inr ?_⟩
      change S.upper j + gap + 0 ≤ B.lower j at hj
      omega



end ContinuousRectangleTilings.HalfOpenLatticeBox

end

/-! The late part of each literal cohort consists of its own exact lead and regular cells. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton PrivateCohortComb

theorem actualEventLateRegions_geometry {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
    (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
      ↥(cohortCombMembers S level len start top z))
    (side : Slot S level len start top → Bool)
    (T : ℕ) (hT : 0 < T)
    (B : HalfOpenLatticeBox 3) (R : ↥S → HalfOpenLatticeBox 3)
    (q : Slot S level len start top → Site 3) (stationary : Finset (Site 3)) :
    let own := eventOwner S level len start top
    let L := twoSidedCohortLayout S level len start top W order side T hT
    let leads (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) T (q t) (side t) true
    let tubes (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) T (q t) (side t) false
    let late (z : Cut S level len start top) := (L z).innerNetwork ∪
      Finset.univ.biUnion (fun t : CohortNative z => (leads t.val).finsetCells)
    (∀ z, (L z).arena ⊆ B.finsetCells \ stationary) →
    (∀ z v, Disjoint (L z).arena (R v).finsetCells) →
    (Pairwise fun z w => Disjoint (L z).arena (L w).arena) →
    (∀ t, (tubes t).finsetCells ⊆ B.finsetCells \ stationary) →
    (∀ t v, Disjoint (tubes t).finsetCells (R v).finsetCells) →
    (∀ z t, Disjoint (L z).arena (tubes t).finsetCells) →
    (Pairwise fun t u => Disjoint (tubes t).finsetCells (tubes u).finsetCells) →
    (∀ t, (T : ℤ) ≤ (nativeWideLeadEnds (R (own t)) T (q t) (side t)).2 -
      (nativeWideLeadEnds (R (own t)) T (q t) (side t)).1) →
    (∀ z, late z ⊆ B.finsetCells \ stationary) ∧
      (∀ z v, Disjoint (late z) (R v).finsetCells) ∧
      Pairwise fun z w => Disjoint (late z) (late w) := by
  classical
  intro own L leads tubes late hLa hLR hLP hTa hTR hLT hTP hDepth
  have inner_in (z : Cut S level len start top) : (L z).innerNetwork ⊆ (L z).arena := by
    rw [← ((L z).partition (Int.natCast_pos.mpr hT)).2]
    exact Finset.subset_union_right
  have lead_in (t : Slot S level len start top) : (leads t).finsetCells ⊆ (tubes t).finsetCells := by
    have h := nativeWideLead_shell (R (own t)) T (q t) (side t) (hDepth t)
    exact (h.nested (Int.natCast_nonneg T)).finsetCells_subset
  refine ⟨?_, ?_, ?_⟩
  · intro z
    exact Finset.union_subset ((inner_in z).trans (hLa z))
      (Finset.biUnion_subset.mpr fun t _ => (lead_in t.val).trans (hTa t.val))
  · intro z v
    apply Finset.disjoint_union_left.mpr
    refine ⟨(hLR z v).mono_left (inner_in z), ?_⟩
    apply Finset.disjoint_left.mpr
    intro x hx hr
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (hTR t.val v) (lead_in t.val ht) hr
  · intro z w hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_union.mp hy with k | k
    · exact Finset.disjoint_left.mp (hLP hne) (inner_in z h) (inner_in w k)
    · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp k
      exact Finset.disjoint_left.mp (hLT z u.val) (inner_in z h) (lead_in u.val hu)
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp (hLT w t.val) (inner_in w k) (lead_in t.val ht)
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp h
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp k
      have he : t.val ≠ u.val := fun eq =>
        Finset.disjoint_left.mp (groups_pairwiseDisjoint S level len start top hne) t.property (eq.symm ▸ u.property)
      exact Finset.disjoint_left.mp (hTP he) (lead_in t.val ht) (lead_in u.val hu)

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Map the actual selected native guards and receiver hull to the reserve requirements. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve RectilinearNetworkSkeleton





theorem NativeOwnerReceiver.terminalBoxes_nested_of_reach
    {Q : Finset (Box 3)} {M a K gap height T mesh outerDepth : ℕ}
    {anchor : Site 3} {side : Fin 3 → Bool} {guard : HalfOpenLatticeBox 3}
    (N : NativeOwnerReceiver Q M a K gap height T mesh outerDepth anchor side guard)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) (hR : ∀ j, (openCornerReach f L j : ℤ) ≤ N.hi j) :
    ∀ p, ((openCornerArenas anchor side f L).terminalBoxes p).IsNestedIn N.box := by
  intro p j
  have hlo := N.lo_nonpos j
  have hhi := hR j
  have hf := Int.ofNat_le.mpr (hL j)
  have hf0 := Int.natCast_nonneg (f j)
  have hL0 := Int.natCast_nonneg (L j)
  fin_cases p <;> fin_cases j <;>
    simp [NativeOwnerReceiver.box, OpenCornerArenas.terminalBoxes, openCornerArenas, openCornerRect,
      openCornerBox, openCornerReach, Nat.cast_add] at hf hlo hhi hf0 hL0 ⊢ <;> split_ifs <;> omega



end ContinuousRectangleTilings

end

/-! A geometric stationary exclusion can extend past its positive enclosure. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

variable {d : ℕ} (B X : HalfOpenLatticeBox d)



theorem clippedGuard_nested (gap : ℕ) (hX : X.IsNestedIn B) :
    X.IsNestedIn (B.clippedGuard X gap) ∧ (B.clippedGuard X gap).IsNestedIn B := by
  constructor
  · intro j
    exact ⟨max_le (hX j).1 (by have h := Int.natCast_nonneg gap; omega),
      (hX j).2.1, le_min (hX j).2.2 (by have h := Int.natCast_nonneg gap; omega)⟩
  · intro j
    have hl : (B.clippedGuard X gap).lower j ≤ X.lower j :=
      max_le (hX j).1 (by have h := Int.natCast_nonneg gap; omega)
    have hu : X.upper j ≤ (B.clippedGuard X gap).upper j :=
      le_min (hX j).2.2 (by have h := Int.natCast_nonneg gap; omega)
    exact ⟨le_max_left _ _, hl.trans ((hX j).2.1.trans hu), min_le_left _ _⟩



theorem separatedBy_clippedGuard (gap : ℕ) {S : HalfOpenLatticeBox d} {g : ℤ}
    (h : S.SeparatedBy X (g + (gap : ℤ))) : S.SeparatedBy (B.clippedGuard X gap) g := by
  obtain ⟨j, hj | hj⟩ := h
  · have hw := (B.clippedGuard_under_expansion X gap j).1
    exact ⟨j, Or.inl (by omega)⟩
  · have hw := (B.clippedGuard_under_expansion X gap j).2
    exact ⟨j, Or.inr (by omega)⟩

theorem separatedBy_of_disjoint_clippedGuard (gap : ℕ) {S : HalfOpenLatticeBox d}
    (hS : S.finsetCells ⊆ B.finsetCells) (hPosS : ∀ j, S.lower j < S.upper j)
    (hPosX : ∀ j, X.lower j < X.upper j)
    (hDis : Disjoint S.finsetCells (B.clippedGuard X gap).finsetCells) :
    S.SeparatedBy X (gap : ℤ) := by
  apply (separatedBy_iff_disjoint_guardNeighborhood S X (gap : ℤ)
    (Int.natCast_nonneg gap) hPosS hPosX).mpr
  apply Set.disjoint_left.mpr
  intro u hu hv
  have hCell := (S.mem_finsetCells_iff u).mpr hu
  have hIn := (B.mem_finsetCells_iff u).mp (hS hCell)
  apply Finset.disjoint_left.mp hDis hCell
  apply ((B.clippedGuard X gap).mem_finsetCells_iff u).mpr
  intro j
  exact ⟨max_le (hIn j).1 (hv j).1, lt_min (hIn j).2 (hv j).2⟩

theorem disjoint_clippedGuard_of_separated (gap : ℕ) {S : HalfOpenLatticeBox d}
    (h : S.SeparatedBy X (gap : ℤ)) :
    Disjoint S.finsetCells (B.clippedGuard X gap).finsetCells := by
  have hDis : S.SeparatedBy (B.clippedGuard X gap) 0 := by
    apply B.separatedBy_clippedGuard X gap
    rwa [zero_add]
  exact hDis.disjoint_finsetCells (by decide)

theorem clippedGuard_in_receiverHalo (gap : ℕ) {R : HalfOpenLatticeBox d}
    (hXR : X.IsNestedIn R) :
    (B.clippedGuard X gap).finsetCells ⊆ (R.guardNeighborhood (gap : ℤ)).finsetCells := by
  intro u hu
  apply ((R.guardNeighborhood (gap : ℤ)).mem_finsetCells_iff u).mpr
  intro j
  have hs := ((B.clippedGuard X gap).mem_finsetCells_iff u).mp hu j
  have hn := hXR j
  have hLower : X.lower j - (gap : ℤ) ≤ (B.clippedGuard X gap).lower j := le_max_right _ _
  have hUpper : (B.clippedGuard X gap).upper j ≤ X.upper j + (gap : ℤ) := min_le_right _ _
  change R.lower j - (gap : ℤ) ≤ u j ∧ u j < R.upper j + (gap : ℤ)
  exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings.HalfOpenLatticeBox

end

/-! Keep the upper starting cohort away from its own persistent physical column. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem StartingColumnCollar.remainingG_disjoint_originalGuard
    (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3) (gap : ℕ)
    (hWidth : ∀ k, gap ≤ C.collarWidth k) :
    Disjoint C.remainingG (B.clippedGuard C.original.footprint gap).finsetCells := by
  rw [StartingColumnCollar.remainingG, Finset.disjoint_union_left]
  exact ⟨B.disjoint_clippedGuard_of_separated C.original.footprint gap
      (C.far_separated 0 (gap : ℤ) (Int.ofNat_le.mpr (hWidth 0))),
    B.disjoint_clippedGuard_of_separated C.original.footprint gap
      (C.far_separated 1 (gap : ℤ) (Int.ofNat_le.mpr (hWidth 1)))⟩

theorem FixedApertureBentExit.startingNativePath_disjoint_originalGuard
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R B : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (hWing : wing ≤ X.native.span)
    (w u : Fin 2 → ℕ) (gap : ℕ) (hY : f 1 + w 0 ≤ L 1) (hClear : f 1 + gap ≤ L 1) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    Disjoint (X.nativePathCore R wing plane) (B.clippedGuard C.original.footprint gap).finsetCells := by
  classical
  intro C
  have hLen : (gap : ℤ) ≤ (L 1 : ℤ) - f 1 := by
    have h := Int.ofNat_le.mpr hClear
    push_cast at h
    omega
  have h := (X.startingCollar_disjoint_and_clear R wing plane hWing w u (gap : ℤ) hY hLen).2
  rw [← X.nativePathBox_cover R wing plane]
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
  exact Finset.disjoint_left.mp (B.disjoint_clippedGuard_of_separated C.original.footprint gap (h k)) hk hx'

/-- The outward end of the receiver provides room independently of its
inward wall face. Every cell of the attached lead is farther outward. -/
theorem nativeWideLead_separatedFromPhysical (R F : HalfOpenLatticeBox 3) (mesh : ℕ)
    (q : Site 3) (reflected core : Bool) (gap : ℤ)
    (hFar : if reflected then R.lower 2 + gap ≤ F.lower 2 else F.upper 2 + gap ≤ R.upper 2) :
    (nativeWideLeadTube R mesh q reflected core).SeparatedBy F gap := by
  refine ⟨2, ?_⟩
  cases reflected
  · exact Or.inr (by
      simpa only [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, if_false,
        Bool.false_eq_true, Function.update_self] using hFar)
  · exact Or.inl (by
      simpa only [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, if_true,
        Function.update_self] using hFar)

namespace LiteralCohortTags

theorem slot_mem_startingCollar_of_topActive {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start : ℤ) (height : ℕ)
    (t : Slot S level len start (start + (height : ℤ)))
    (hPark : t.val.1 ∈ parkedBandPorts S start height level len) :
    t ∈ startingCollarSlots S level len start (start + (height : ℤ)) := by
  classical
  have hEnd := (Finset.mem_filter.mp hPark).2.2.2
  have hNotEnd : (t.val.1, true) ∉ tags S level len start (start + (height : ℤ)) := by
    intro h
    have ht := (mem_tags.mp h).2.2.2
    simp only [LiteralCohortTags.height, if_true] at ht
    omega
  have hFalse : t.val.2 = false := by
    by_cases h : t.val.2 = true
    · exact False.elim (hNotEnd ((Prod.ext rfl h : t.val = (t.val.1, true)) ▸ t.property))
    · exact Bool.eq_false_of_not_eq_true h
  have hStart : (t.val.1, false) ∈ tags S level len start (start + (height : ℤ)) :=
    (Prod.ext rfl hFalse : t.val = (t.val.1, false)) ▸ t.property
  refine (mem_startingCollarSlots S level len start _).mpr ⟨hFalse, ?_⟩
  simp only [eventMode, if_pos hStart, if_neg hNotEnd]

end LiteralCohortTags

end ContinuousRectangleTilings

end

/-! Direct guard neighborhoods stay inside the real rounded receiver after clipping to physical walls. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar



theorem directBase_subset_directHull (C : StartingColumnCollar) :
    C.directBase ⊆ (openCornerBox C.anchor C.reflected 0 C.directUpper).finsetCells := by
  intro x hx
  have hu₀ : (C.extensionWidth 0 : ℤ) ≤ max (C.extensionWidth 0 : ℤ) (C.extensionWidth 1 : ℤ) := le_max_left _ _
  have hu₁ : (C.extensionWidth 1 : ℤ) ≤ max (C.extensionWidth 0 : ℤ) (C.extensionWidth 1 : ℤ) := le_max_right _ _
  have hn : (0 : ℤ) ≤ max (C.extensionWidth 0 : ℤ) (C.extensionWidth 1 : ℤ) :=
    (Int.natCast_nonneg _).trans hu₀
  simp only [directBase, Finset.mem_union, face, corner, Matrix.cons_val_zero, Matrix.cons_val_one,
    mem_openCornerRect, Nat.cast_add] at hx
  rw [mem_openCornerBox]
  intro j
  fin_cases j <;> simp [directUpper] <;> omega

/-- Reserve at a near face can be supplied by geometric slack or by
the actual ambient wall. No points beyond that wall enter this halo. -/
theorem directGuard_clipped_subset_enclosure (C : StartingColumnCollar)
    (B Q : HalfOpenLatticeBox 3) (lo hi : Site 3) (guard : ℤ)
    (hNear : ∀ j, lo j + guard ≤ 0 ∨ lo j = openCornerAmbientLo C.anchor C.reflected B j)
    (hFar : ∀ j, C.directUpper j + guard ≤ hi j)
    (hQ : ∀ j, Q.lower j < Q.upper j) (hIn : Q.finsetCells ⊆ C.directBase) :
    (Q.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆
      (openCornerBox C.anchor C.reflected lo hi).finsetCells := by
  let H := openCornerBox C.anchor C.reflected 0 C.directUpper
  have hNest := HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset hQ
    (hIn.trans C.directBase_subset_directHull)
  intro x hx
  obtain ⟨hqx, hbx⟩ := Finset.mem_inter.mp hx
  have hq := ((Q.guardNeighborhood guard).mem_finsetCells_iff _).mp hqx
  have hb := (B.mem_finsetCells_iff _).mp hbx
  apply (mem_openCornerBox _ _ _ _ _).mpr
  intro j
  have hJn := hNest j
  have hq' := hq j
  have hb' := hb j
  have hFar' := hFar j
  change Q.lower j - guard ≤ x j ∧ x j < Q.upper j + guard at hq'
  change H.lower j ≤ Q.lower j ∧ Q.lower j ≤ Q.upper j ∧ Q.upper j ≤ H.upper j at hJn
  rcases hNear j with h | h
  · cases hs : C.reflected j <;>
      simp [H, openCornerBox, openCornerCoordinate, hs] at hJn ⊢ <;> omega
  · cases hs : C.reflected j <;>
      simp [H, openCornerBox, openCornerCoordinate, openCornerAmbientLo, hs] at hJn h ⊢ <;> omega



end ContinuousRectangleTilings.StartingColumnCollar

end

/-! Read starting guards directly from the selected collar and wide receiver. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings

open StartingColumnCollar

theorem FixedApertureBentExit.reindexAxis_nativePathCore
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis other : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (h : axis = other) (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) :
    (X.reindexAxis h).nativePathCore R wing plane = X.nativePathCore R wing plane := by
  cases h
  rfl

/-- The chosen widths already leave the required halo at the outer
direct edges; the only near savings come from a true copied wall. -/
theorem NativeOwnerReceiver.startingGuard_of_selectedWidths
    {P : Finset (Box 3)} {M a K gap height T mesh outerDepth : ℕ}
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {pad minSpan turnMargin extra : ℕ} {F G : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (hAxis : axis = 1)
    (N : NativeOwnerReceiver P M a K gap height T mesh outerDepth (openCornerAnchor F s) s G)
    (B : HalfOpenLatticeBox 3) (w u : Fin 2 → ℕ) (wing aperture slack : ℕ) (guard clear : ℤ)
    (hGuard : 0 ≤ guard) (hClear : guard ≤ clear)
    (hAp : guard ≤ (aperture : ℤ)) (hSlack : guard ≤ (slack : ℤ))
    (hNear : ∀ j, (N.lo j = 0 ∧ openCornerAmbientLo (openCornerAnchor F s) s G j = 0) ∨
      N.lo j + (aperture : ℤ) ≤ 0)
    (hWall : ∀ j, openCornerAmbientLo (openCornerAnchor F s) s G j = 0 →
      openCornerAmbientLo (openCornerAnchor F s) s B j = 0)
    (hFar : ∀ j, (openCornerReach f L j : ℤ) ≤ N.hi j)
    (hSame : u 0 = u 1)
    (hWidths : ∀ j, let e := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
      f j + e + slack ≤ L j)
    (hWing : (L 1 : ℤ) + (wing : ℤ) ≤ (openCornerReach f L 1 : ℤ) + X.native.span + T) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    C.directBase ⊆ N.box.finsetCells ∧
    ∀ Q : HalfOpenLatticeBox 3, Q.finsetCells ⊆ C.directBase →
      (∀ j, Q.lower j < Q.upper j) →
      (if C.reflected 0 then Q.upper 0 + clear ≤ C.original.footprint.lower 0
        else C.original.footprint.upper 0 + clear ≤ Q.lower 0) →
      (Q.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ N.box.finsetCells ∧
      Disjoint (C.remainingG ∪ X.nativePathCore N.box wing N.cut) (Q.guardNeighborhood guard).finsetCells := by
  intro C
  have hWidth (j : Fin 3) : C.directUpper j + guard ≤ (L j : ℤ) := by
    have h := hWidths j
    have h' : (f j : ℤ) + ((![u 0, w 0, w 1] : Fin 3 → ℕ) j : ℤ) + slack ≤ L j := by
      exact_mod_cast h
    fin_cases j <;> simp [C, directUpper, ← hSame] at h' ⊢ <;> omega
  have hHigh (j : Fin 3) : C.directUpper j + guard ≤ N.hi j := by
    refine (hWidth j).trans (?_ : (L j : ℤ) ≤ N.hi j)
    refine (show (L j : ℤ) ≤ (openCornerReach f L j : ℤ) from ?_).trans (hFar j)
    fin_cases j <;> simp [openCornerReach]
  have hLow (j : Fin 3) : N.lo j + guard ≤ 0 ∨
      N.lo j = openCornerAmbientLo C.anchor C.reflected B j := by
    rcases hNear j with ⟨hl, hg⟩ | hh
    · exact Or.inr (hl.trans (hWall j hg).symm)
    · exact Or.inl (by omega)
  constructor
  · intro x hx
    have hHull := (mem_openCornerBox _ _ _ _ _).mp (C.directBase_subset_directHull hx)
    apply (mem_openCornerBox _ _ _ _ _).mpr
    intro j
    have h := hHull j
    have hl := N.lo_nonpos j
    have hu := hHigh j
    change 0 ≤ openCornerCoordinate C.anchor C.reflected x j ∧
      openCornerCoordinate C.anchor C.reflected x j < C.directUpper j at h
    change N.lo j ≤ openCornerCoordinate C.anchor C.reflected x j ∧
      openCornerCoordinate C.anchor C.reflected x j < N.hi j
    exact ⟨by omega, by omega⟩
  · intro Q hFit hPos hAway
    refine ⟨C.directGuard_clipped_subset_enclosure B Q N.lo N.hi guard hLow hHigh hPos hFit, ?_⟩
    have hY : (f 1 : ℤ) + (w 0 : ℤ) + guard ≤ L 1 := by
      simpa [C, directUpper] using hWidth 1
    have hWing' : (L 1 : ℤ) + (wing : ℤ) ≤
        (openCornerReach f L 1 : ℤ) + (X.reindexAxis hAxis).native.span + T := by
      rw [(X.reindexAxis_readback hAxis).2.1]
      exact hWing
    have h := StartingColumnCollar.directGuard_disjoint_nativePath (X.reindexAxis hAxis)
      w u N.box Q wing N.cut guard clear hClear hY hWing' hPos hFit hAway
    rwa [FixedApertureBentExit.reindexAxis_nativePathCore] at h

end ContinuousRectangleTilings

end

/-! The actual common atlas and its guarded tubes supply all late cohort separations. -/
set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton PrivateCohortComb

private theorem finiteCells_subset_paletteHalo {R : HalfOpenLatticeBox 3} :
    R.finsetCells ⊆ (paletteHalo R 1).finsetCells := by
  intro x hx
  have h := (R.mem_finsetCells_iff x).mp hx
  apply ((paletteHalo R 1).mem_finsetCells_iff x).mpr
  intro j
  have e := h j
  simp [paletteHalo] at e ⊢
  omega

theorem actualEventLateRegions_from_atlas {ι σ : Type} [Fintype σ]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
    (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
      ↥(cohortCombMembers S level len start top z))
    (side : Slot S level len start top → Bool) (q : Slot S level len start top → Site 3)
    (mesh : ℕ) (hMesh : 0 < mesh)
    (hPairLayout : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena)
    (B : HalfOpenLatticeBox 3) (R G : ↥S → HalfOpenLatticeBox 3)
    (stationaryBoxes : σ → HalfOpenLatticeBox 3) (stationaryActual : σ → Finset (Site 3)) :
    let own := eventOwner S level len start top
    let layout := commonTwoSidedCohortLayout S level len start top W order side mesh hMesh hPairLayout
    let L := twoSidedCohortLayout S level len start top W order side mesh hMesh
    let stationary := Finset.univ.biUnion stationaryActual
    let tube (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (side t) false
    let lead (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (side t) true
    let late (z : Cut S level len start top) := (L z).innerNetwork ∪
      Finset.univ.biUnion (fun t : CohortNative z => (lead t.val).finsetCells)
    layout.arena ⊆ B.finsetCells →
    (∀ v, Disjoint layout.arena (paletteHalo (R v) 1).finsetCells) →
    (∀ p, Disjoint layout.arena (paletteHalo (stationaryBoxes p) 1).finsetCells) →
    (∀ v, (R v).IsNestedIn (G v)) → (∀ v, (G v).IsNestedIn B) →
    (Pairwise fun v w => (G v).SeparatedBy (G w) 1) →
    (∀ t, (tube t).IsNestedIn (G (own t))) →
    (∀ t, Disjoint layout.arena (tube t).finsetCells) →
    (∀ t p, Disjoint (tube t).cells (stationaryBoxes p).cells) →
    (Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells) →
    (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (own t)) mesh (q t) (side t)).2 -
      (nativeWideLeadEnds (R (own t)) mesh (q t) (side t)).1) →
    (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
    (∀ v p, (R v).SeparatedBy (stationaryBoxes p) 1) →
    (∀ v, Disjoint (R v).finsetCells stationary) ∧
    (∀ z, late z ⊆ B.finsetCells \ stationary) ∧
    (∀ z v, Disjoint (late z) (R v).finsetCells) ∧
    Pairwise fun z w => Disjoint (late z) (late w) := by
  classical
  intro own layout L stationary tube lead late hA hRHalo hSHalo hRG hGB hGPair hTube hTLayout hTStat hTPair hLength hStat hRS
  have hLocalPair := twoSidedCohortLayout_pairwise S level len start top W order side mesh hMesh hPairLayout
  have hLocal (z : Cut S level len start top) : (L z).arena ⊆ layout.arena := by
    intro x hx
    have he := ProtectedNetworkLayout.sigmaFamily_arena L hLocalPair
    change layout.arena = _ at he
    rw [he]
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hx⟩
  have hRegStat : Disjoint layout.arena stationary := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hs
    exact Finset.disjoint_left.mp (hSHalo p) hx (finiteCells_subset_paletteHalo (hStat p hp))
  have hTStat' (t : Slot S level len start top) : Disjoint (tube t).finsetCells stationary := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hs
    exact Set.disjoint_left.mp (hTStat t p)
      (((tube t).mem_finsetCells_iff x).mp hx) (((stationaryBoxes p).mem_finsetCells_iff x).mp (hStat p hp))
  have hRStat (v : ↥S) : Disjoint (R v).finsetCells stationary := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hs
    exact Finset.disjoint_left.mp ((hRS v p).disjoint_finsetCells (by norm_num)) hx (hStat p hp)
  have hTR (t : Slot S level len start top) (v : ↥S) : Disjoint (tube t).finsetCells (R v).finsetCells := by
    by_cases he : own t = v
    · subst v
      apply Finset.disjoint_left.mpr
      intro x hx hr
      exact Set.disjoint_left.mp (nativeWideLead_disjoint_ownNodes (R (own t)) mesh (q t) (side t)).1
        (((tube t).mem_finsetCells_iff x).mp hx) (((R (own t)).mem_finsetCells_iff x).mp hr)
    · exact ((hGPair he).disjoint_finsetCells (by norm_num)).mono
        ((hTube t).finsetCells_subset) ((hRG v).finsetCells_subset)
  refine ⟨hRStat, actualEventLateRegions_geometry S level len start top W order side mesh hMesh B R q stationary
    (fun z => Finset.subset_sdiff.mpr ⟨(hLocal z).trans hA, hRegStat.mono_left (hLocal z)⟩)
    (fun z v => (hRHalo v).mono (hLocal z) finiteCells_subset_paletteHalo) hLocalPair
    (fun t => Finset.subset_sdiff.mpr ⟨(hTube t).finsetCells_subset.trans (hGB _).finsetCells_subset, hTStat' t⟩)
    hTR (fun z t => (hTLayout t).mono_left (hLocal z)) hTPair hLength⟩

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Construct the microscopic native inputs inside the uniform actual scheduled event. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton PrivateCohortComb







/-- The exact native paths of the prepared observed F and G tracks
supply the small charts inside this same positive event. No positive
Q or H fill is part of the input. -/
theorem exists_uniformShoulderedSelectedWallRealizedEvent_sourceCountsFirst_four_p2mProof_0e82c0834407 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : selectedWallStatement P movie true := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedOrientedWallPreparedRealizedEvent_sourceCountsFirst_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve guard hg
  refine ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq, c, d, period, hCD, hc, hd, hMP, hPeriod,
    fun reserve hR hr scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase,
    KH, nativeFat, nativeClear, hNativeFat, hNativeClear, solve⟩ := solve reserve hR hr scaleFloor
  refine ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear,
    hNativeFat, hNativeClear, fun K baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPT, hMT, hOpening, hOpenFit, enlarge, solve⟩ := solve K baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening,
    hOpenFit, enlarge, fun maxPorts => ?_⟩
  obtain ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, solve⟩ := solve maxPorts
  refine ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, fun stationaryBound => ?_⟩
  obtain ⟨qFat, qClear, hQFat, hQClear, solve⟩ := solve stationaryBound
  refine ⟨qFat, qClear, hQFat, hQClear, ?_⟩
  intro packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep
  let bound := sourceBound nativeGap nativeDepth
  have solve := @solve packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep
  intro ι σ κ J _ _ _ ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hRawPhysical hGlobal
    held clipIndex clips side L stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
    S B start height top center len level Fbox f anchor lanes stationary T D A F carrier physical
    hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hCarrier hCarrierFit hStat hStatClear hPer hMargins
    hHeight hClear hClearStation hPhysicalPos C guardBoxes enlargement W order q array banned minSpan turnMargin extra cut own dir native mesh wing
    hMesh hPairLayout outerDepth nativeGuardAperture slack N R omitted receive fine arrivalSide nativePlane plane
    localLayout layout remote room path tube lead late lateAt core input arena direct Q
    mode terminal slots occupied hFoot hSame hWidths hSlackCollar hSlackNative hGuardAp hGuardSlack hWingMin
    hOrdinary hStarting hOrdFit hStartFit hNearSel hGuardWall hReach hCut
    hMeshFat hAmbient hRCut hSCut hGB hStatIn hRP hSP hRNonspan hSNonspan hGuard hSS hRS hArena hRHalo hSHalo
    hFit hLength hTubeIn hLeadApart hLeadStat hLeadPair hSep hDepth hRequired hLabels hCoreWide hMeshPer
    hWidthR hFatR hCollarR hGuardReserve hTurnCut hCEq hWidthPad hTurn hSourceWidths hSpan Jv Y old before
    hOld hBaseline hColDepth hLandDepth hFine hTang hNativeDepth hWindow hWideLength hRegularMesh
    hArrayGap hPackWidth hShoulderMesh hFarRoom hActual hInterior
  have hRG (v : ↥S) : (R v).IsNestedIn (guardBoxes v) := (N v).nested
  have hRB (v : ↥S) : (R v).IsNestedIn B := fun j => by
    have h₁ := hRG v j
    have h₂ := hGB v j
    exact ⟨h₂.1.trans h₁.1, h₁.2.1, h₁.2.2.trans h₂.2.2⟩
  have hTermNest (v : ↥S) (k : Fin 3) : ((A v.val).terminalBoxes k).IsNestedIn (R v) :=
    (N v).terminalBoxes_nested_of_reach (f v.val) (L v.val) (fun j => (hPer v.val v.property j).1)
      (hReach v) k
  have hDirectFit (d : D) : (C d).original.carrier.IsNestedIn B ∧ (C d).extensionWidth 0 = (C d).extensionWidth 1 := by
    let v := own d.val
    have hs := congrArg StartingColumnCollar.original (hCEq d)
    change (C d).original = A v.val at hs
    refine ⟨?_, hSame d⟩
    rw [hs]
    have hn := openCornerCarrier_nested_nativeNode (anchor v.val) (side v.val) (f v.val) (L v.val)
      (N v).lo (N v).hi (fun j => (hPer v.val v.property j).1) (N v).lo_nonpos (hReach v)
    exact fun j => ⟨(hRB v j).1.trans (hn j).1, (hn j).2.1, (hn j).2.2.trans (hRB v j).2.2⟩
  have hSizes (d : D) (j : Fin 3) :
      let w := (![ (C d).extensionWidth 0, (C d).collarWidth 0, (C d).collarWidth 1] : Fin 3 → ℕ) j
      need clear j ≤ w ∧ (M : ℕ) ∣ w ∧ (C d).footprintWidth j + w + collarMargin ≤ (C d).carrierWidth j := by
    have h := hWidths d j
    exact ⟨(le_max_right _ _).trans h.1, h.2.1, (Nat.add_le_add_left hSlackCollar _).trans h.2.2⟩
  have hWidthLate (d : D) (j : Fin 3) :
      f (own d.val).val j + (![ (C d).extensionWidth 0, (C d).collarWidth 0, (C d).collarWidth 1] : Fin 3 → ℕ) j +
        slack ≤ L (own d.val).val j := by
    have h := (hWidths d j).2.2
    have hF := congrArg (fun C : StartingColumnCollar => C.footprintWidth j) (hCEq d)
    have hL := congrArg (fun C : StartingColumnCollar => C.carrierWidth j) (hCEq d)
    change (C d).footprintWidth j = f (own d.val).val j at hF
    change (C d).carrierWidth j = L (own d.val).val j at hL
    rw [hF, hL] at h
    exact h
  have hY (d : D) : (C d).footprintWidth 1 + (C d).collarWidth 0 ≤ (C d).carrierWidth 1 := by
    have h := (hWidths d 1).2.2
    exact (Nat.le_add_right _ _).trans h
  have hZ (d : D) : (C d).footprintWidth 2 + (C d).collarWidth 1 ≤ (C d).carrierWidth 2 := by
    have h := (hWidths d 2).2.2
    exact (Nat.le_add_right _ _).trans h
  have hSourceY (d : D) : f (own d.val).val 1 + (C d).collarWidth 0 + (nativeFat + 2 * reserve) ≤ L (own d.val).val 1 :=
    (Nat.add_le_add_left hSlackNative _).trans (hWidthLate d 1)
  have hSourceZ (d : D) : f (own d.val).val 2 + (C d).collarWidth 1 + (nativeFat + 2 * reserve) ≤ L (own d.val).val 2 :=
    (Nat.add_le_add_left hSlackNative _).trans (hWidthLate d 2)
  have hPlainArena : layout.arena ⊆ B.finsetCells := by
    intro x hx
    have hh := (HalfOpenLatticeBox.mem_finsetCells_iff _ x).mp (hArena hx)
    exact (B.mem_finsetCells_iff x).mpr fun j =>
      ⟨(le_add_of_nonneg_right (Int.natCast_nonneg chartFat)).trans (hh j).1,
        (hh j).2.trans_le (sub_le_self _ (Int.natCast_nonneg chartFat))⟩
  have hGuard' : Pairwise fun v w => (guardBoxes v).SeparatedBy (guardBoxes w) 1 :=
    fun _ _ h => HalfOpenLatticeBox.SeparatedBy.lower_gap (hGuard h) (le_max_left _ _)
  have hRHalo' (v : ↥S) : Disjoint layout.arena (paletteHalo (R v) 1).finsetCells := by
    apply (hRHalo v).mono_right
    intro x hx
    apply ((paletteHalo (R v) (stationaryGuard + 1)).mem_finsetCells_iff x).mpr
    intro j
    have hj := ((paletteHalo (R v) 1).mem_finsetCells_iff x).mp hx j
    simp only [paletteHalo, Nat.cast_add, Nat.cast_one] at hj ⊢
    have hn := Int.natCast_nonneg stationaryGuard
    exact ⟨by omega, by omega⟩
  let foreign (p : σ) := B.clippedGuard (stationaryBoxes p) stationaryGuard
  have hForeignNested (p : σ) : (stationaryBoxes p).IsNestedIn (foreign p) :=
    (B.clippedGuard_nested (stationaryBoxes p) stationaryGuard (hStatIn p)).1
  have hRS' (v : ↥S) (p : σ) : (R v).SeparatedBy (stationaryBoxes p) 1 :=
    ((hRS v p).symm.mono_endpoints (fun j => ⟨(hForeignNested p j).1, (hForeignNested p j).2.2⟩)).symm
  have hSHalo' (p : σ) : Disjoint layout.arena (paletteHalo (stationaryBoxes p) 1).finsetCells := by
    apply (hSHalo p).mono_right
    intro x hx
    have h := ((paletteHalo (stationaryBoxes p) 1).mem_finsetCells_iff x).mp hx
    apply ((paletteHalo (foreign p) 1).mem_finsetCells_iff x).mpr
    intro j
    have hn := hForeignNested p j
    have hj := h j
    simp only [paletteHalo] at hj ⊢
    exact ⟨by omega, by omega⟩
  have hLeadStat' (t : Slot S level len start top) (p : σ) :
      Disjoint (tube t).cells (stationaryBoxes p).cells := by
    apply (hLeadStat t p).mono_right
    intro x hx j
    exact ⟨(hForeignNested p j).1.trans (hx j).1, (hx j).2.trans_le (hForeignNested p j).2.2⟩
  obtain ⟨hRStat, hLateIn, hLate, hLatePair⟩ :=
    actualEventLateRegions_from_atlas S level len start top W order arrivalSide q mesh hMesh hPairLayout B R guardBoxes
      stationaryBoxes stationaryActual hPlainArena hRHalo' hSHalo' hRG hGB hGuard' hTubeIn hLeadApart hLeadStat' hLeadPair
      hLength hActual hRS'
  have hSepOne : Pairwise (fun v w => (R v).SeparatedBy (R w) 1) := by
    intro v w h
    obtain ⟨j, hj⟩ := hGuard' h
    have hv := hRG v j
    have hw := hRG w j
    refine ⟨j, hj.imp (fun he => ?_) (fun he => ?_)⟩ <;> omega
  have hGuardLocal (d : D) (J : HalfOpenLatticeBox 3) (hFit : J.finsetCells ⊆ direct d)
      (hPos : ∀ j, J.lower j < J.upper j)
      (hAside : if (C d).reflected 0 then J.upper 0 + (clear : ℤ) ≤ (C d).original.footprint.lower 0
        else (C d).original.footprint.upper 0 + (clear : ℤ) ≤ J.lower 0) :
      (J.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ (R (own d.val)).finsetCells ∧
      Disjoint ((C d).remainingG ∪ path d.val) (J.guardNeighborhood guard).finsetCells := by
    let v := own d.val
    have hWing : (L v.val 1 : ℤ) + (wing : ℤ) ≤
        (openCornerReach (f v.val) (L v.val) 1 : ℤ) + (native d.val).native.span + fineT := by
      have hsp : (wing : ℤ) ≤ ((native d.val).native.span : ℤ) :=
        Int.ofNat_le.mpr (hWingMin.trans (native d.val).native.span_min)
      have hr : (L v.val 1 : ℤ) ≤ (openCornerReach (f v.val) (L v.val) 1 : ℤ) := by
        exact_mod_cast (show L v.val 1 ≤ openCornerReach (f v.val) (L v.val) 1 by simp [openCornerReach])
      exact (add_le_add hr hsp).trans (le_add_of_nonneg_right (Int.natCast_nonneg _))
    let E : StartingColumnCollar := ⟨anchor v.val, side v.val, f v.val, L v.val, (C d).collarWidth, (C d).extensionWidth⟩
    have he : E = C d := (hCEq d).symm
    have H := (N v).startingGuard_of_selectedWidths (native d.val) (startingSlot_axis S level len start top d) B
      (C d).collarWidth (C d).extensionWidth wing nativeGuardAperture slack guard clear hg hClear hGuardAp hGuardSlack
      (hNearSel d) (hGuardWall v) (hReach v) (hSame d) (hWidthLate d) hWing
    have hc : ∀ J : HalfOpenLatticeBox 3, J.finsetCells ⊆ (C d).directBase →
        (∀ j, J.lower j < J.upper j) →
        (if (C d).reflected 0 then J.upper 0 + (clear : ℤ) ≤ (C d).original.footprint.lower 0
          else (C d).original.footprint.upper 0 + (clear : ℤ) ≤ J.lower 0) →
        (J.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ (R v).finsetCells ∧
        Disjoint ((C d).remainingG ∪ path d.val) (J.guardNeighborhood guard).finsetCells :=
      he ▸ H.2
    exact hc J hFit hPos hAside
  obtain ⟨hRead, hApart, hInside, hPair, hOmit, hOmitFit, hIDis, hIPair, hIIn, hRawCore, hGuardGeom⟩ :=
    selectedEventBody_geometry S level len start height B anchor side f L R omitted stationary guard clear C path lateAt
      (fun p hp j => (hPer p hp j).1) hCEq hY hZ hOrdinary hStarting hOrdFit
      (fun d => hStartFit d (hWingMin.trans (native d.val).native.span_min)) hRB hSepOne hRStat
      hLateIn hLate hLatePair hGuardLocal
  -- The regions used for the source geometry avoid the whole stationary boxes.
  let stationEnclosures := Finset.univ.biUnion (fun p => (foreign p).finsetCells)
  obtain ⟨hRFull, hLateFull, _, _⟩ :=
    actualEventLateRegions_from_atlas S level len start top W order arrivalSide q mesh hMesh hPairLayout B R guardBoxes
      foreign (fun p => (foreign p).finsetCells)
      hPlainArena hRHalo' hSHalo hRG hGB hGuard' hTubeIn hLeadApart hLeadStat hLeadPair
      hLength (fun _ => Finset.Subset.refl _) hRS
  obtain ⟨_, _, hInsideFull, _, _⟩ :=
    selectedEventBody_geometry S level len start height B anchor side f L R omitted stationEnclosures guard clear C path lateAt
      (fun p hp j => (hPer p hp j).1) hCEq hY hZ hOrdinary hStarting hOrdFit
      (fun d => hStartFit d (hWingMin.trans (native d.val).native.span_min)) hRB hSepOne hRFull
      hLateFull hLate hLatePair hGuardLocal
  have hOwn (t : Slot S level len start top) : (receive (own t)).axis = 2 ∧ (receive (own t)).side = arrivalSide t :=
    ⟨(N (own t)).axis_eq, (N (own t)).side_eq⟩
  have hFar (v : ↥S) : if (receive v).side then B.lower (receive v).axis < (R v).lower (receive v).axis
      else (R v).upper (receive v).axis < B.upper (receive v).axis := by
    change if (N v).site.side then B.lower (N v).site.axis < (R v).lower (N v).site.axis
      else (R v).upper (N v).site.axis < B.upper (N v).site.axis
    rw [(N v).axis_eq, (N v).side_eq]
    have hh := hGuardReserve v 2
    have hn := hRG v 2
    have hp : (0 : ℤ) < chartFat := Int.ofNat_lt.mpr ((Nat.zero_le reserve).trans_lt hFatR)
    cases hs : side v.val 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hh ⊢ <;> omega
  obtain ⟨X, H, ports, inventory, streams, hCount, hArrayCount, hWidth, hPortApart,
    hTo, hFrom, hOrigin, hProtect, hSource, hClearPhysical, hStage⟩ :=
    solve ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hRawPhysical hGlobal
    held clipIndex clips side L stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
    hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hCarrier hCarrierFit hStat hStatClear hPer hMargins
    hHeight hClear C omitted R guardBoxes enlargement W order fine q arrivalSide plane array banned minSpan turnMargin
    extra cut nativePlane native hMesh hPairLayout receive hRead hDirectFit hFoot hSizes hCut hApart hInside hPair hOmit
    hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan hGuard' hSS hRS' hArena hRHalo' hSHalo'
    hOwn hFit hLength hTubeIn hLeadApart hLeadStat' hLeadPair hOmitFit hSep hDepth hRequired hFar
    hLabels hCoreWide hMeshPer hWidthR hFatR hCollarR hGuardReserve hTermNest hTurnCut hCEq
    hWidthPad hTurn hSourceWidths hSpan (fun _ => ⟨rfl, rfl, rfl⟩)
    hOld hBaseline hColDepth hLandDepth hSourceY hSourceZ hFine
    (fun t => ⟨(N (own t)).cut_inside.1.le, (N (own t)).cut_inside.2.le⟩)
    hTang hNativeDepth hWindow hWideLength hRegularMesh hArrayGap hIDis hIPair hIIn hLate hRawCore
    hPackWidth hShoulderMesh hFarRoom hActual hInterior hGuardGeom
  have hStreamArena (t : Fin streams.count) : ∃ c : T ⊕ D,
      (streams.footprint t).finsetCells ⊆ Sum.elim arena direct c := by
    obtain ⟨c, _, hFootprint⟩ := (hOrigin t).exists
    refine ⟨c, fun x hx => ?_⟩
    have h := hFootprint hx
    cases c with
    | inl z => exact (Finset.mem_sdiff.mp h).1
    | inr d => exact h
  have hForeign (t : Fin streams.count) (p : σ) :
      Disjoint (streams.footprint t).finsetCells (foreign p).finsetCells := by
    obtain ⟨c, hc⟩ := hStreamArena t
    apply Finset.disjoint_left.mpr
    intro x hx hp
    exact (Finset.mem_sdiff.mp (hInsideFull c (hc hx))).2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩))
  have hPortPos (t : Fin streams.count) (j : Fin 3) : (streams.footprint t).lower j < (streams.footprint t).upper j := by
    change (streams.box t).lower (movie.succAbove j) < (streams.box t).upper (movie.succAbove j)
    by_cases hj : movie.succAbove j = streams.normal t
    · rw [hj]
      exact streams.normal_pos t
    · exact sub_pos.mp (streams.transverse t _ hj).1
  have hPortBase (t : Fin streams.count) : (streams.footprint t).finsetCells ⊆ B.finsetCells := by
    obtain ⟨c, hc⟩ := hStreamArena t
    exact hc.trans ((hInsideFull c).trans Finset.sdiff_subset)
  have hCrossArray (t : Fin streams.count) :
      ∃ owner : Option T, ∀ z, ∀ p : Fin (X z).count,
        (streams.footprint t).SeparatedBy (arrayFootprint movie ((X z).array p) scale)
          (ordinaryArrayPortGap owner z stationaryGuard mesh arrayGap) := by
    have hLayouts := twoSidedCohortLayout_pairwise S level len start top W order arrivalSide mesh hMesh hPairLayout
    let key (z : T) := localCohortOutputRoom order z
    let outer (z : T) := (localLayout z).room (key z)
    have hOuter (z : T) : (outer z).finsetCells ⊆ (localLayout z).arena :=
      fun x hx => Finset.mem_biUnion.mpr ⟨Sum.inl (key z), Finset.mem_univ _, hx⟩
    have hLocal (z : T) : (localLayout z).arena ⊆ layout.arena := by
      intro x hx
      have h := ProtectedNetworkLayout.sigmaFamily_arena localLayout hLayouts
      change layout.arena = _ at h
      rw [h]
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hx⟩
    have hRN (v : ↥S) : Disjoint (R v).finsetCells layout.arena := by
      apply ((hRHalo' v).mono_right ?_).symm
      intro x hx
      have h := ((R v).mem_finsetCells_iff x).mp hx
      apply ((paletteHalo (R v) 1).mem_finsetCells_iff x).mpr
      intro j
      have hj := h j
      simp only [paletteHalo, Nat.cast_one]
      omega
    have hDirectR (d : D) : direct d ⊆ (R (own d.val)).finsetCells := by
      intro x hx
      apply (hStartFit d (hWingMin.trans (native d.val).native.span_min)).1
      rw [hStarting d]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hOutside (z : T) (hDis : Disjoint (streams.footprint t).finsetCells (outer z).finsetCells)
        (p : Fin (X z).count) :
        (streams.footprint t).SeparatedBy (arrayFootprint movie ((X z).array p) scale)
          ((mesh : ℤ) + (arrayGap : ℤ)) :=
      (X z).separatedBy_of_disjoint_fullRoom (Int.ofNat_lt.mpr hMesh) ((localLayout z).roomMargins (key z))
        (streams.footprint t) (hPortPos t) hDis p
    rcases hSource t with ⟨c, i, _, _, _, _, hFit, hSame⟩ | ⟨d, k, _, _, _, hFit, _⟩
    · refine ⟨some c, fun z p => ?_⟩
      by_cases h : c = z
      · subst z
        simpa only [ordinaryArrayPortGap, if_pos rfl] using hSame p
      have hz : (some c : Option T) ≠ some z := fun h' => h (Option.some.inj h')
      simp only [ordinaryArrayPortGap, if_neg hz]
      apply hOutside z _ p
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      have hLocalX := (hOuter z) hx'
      have hWhole := (hLocal z) hLocalX
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (hFit hx)).1 with h | h
      · obtain ⟨slot, _, hs⟩ := Finset.mem_biUnion.mp h
        exact Finset.disjoint_left.mp (hRN (own slot)) (hIIn slot (Finset.mem_union_left _ hs)) hWhole
      · rcases Finset.mem_union.mp h with h | h
        · obtain ⟨slot, _, hs⟩ := Finset.mem_biUnion.mp h
          exact Finset.disjoint_left.mp (hRN (own slot.val)) (hIIn slot.val (Finset.mem_union_right _ hs)) hWhole
        · rcases Finset.mem_union.mp h with h | h
          · have hNot : c ≠ z := fun e => hz (congrArg some e)
            have hSub : (localLayout c).innerNetwork ⊆ (localLayout c).arena := by
              rw [← ((localLayout c).partition (Int.natCast_pos.mpr hMesh)).2]
              exact Finset.subset_union_right
            exact Finset.disjoint_left.mp (hLayouts hNot) (hSub h) hLocalX
          · obtain ⟨slot, _, hs⟩ := Finset.mem_biUnion.mp h
            have hSub : (lead slot.val).finsetCells ⊆ (tube slot.val).finsetCells :=
              ((nativeWideLead_shell _ _ _ _ (hLength slot.val)).nested (Int.natCast_nonneg mesh)).finsetCells_subset
            exact Finset.disjoint_left.mp (hLeadApart slot.val) hWhole (hSub hs)
    · refine ⟨none, fun z p => ?_⟩
      have hn : (none : Option T) ≠ some z := by simp
      simpa only [ordinaryArrayPortGap, if_neg hn] using hOutside z
        ((hRN (own d.val)).mono (hFit.trans (hDirectR d)) ((hOuter z).trans (hLocal z))) p
  refine ⟨X, H, ports, inventory, streams, hCount, hArrayCount, hWidth, hPortApart,
    hTo, hFrom, hOrigin, hProtect, hSource, fun t p => (hForeign t p).mono_right
      ((hForeignNested p).finsetCells_subset),
    fun t p => B.separatedBy_of_disjoint_clippedGuard (stationaryBoxes p) stationaryGuard
      (hPortBase t) (hPortPos t) (hSP p) (hForeign t p), ?_, hCrossArray, hClearPhysical, hStage⟩
  have hRawBox (v : ↥S) : (A v.val).footprint = Fbox v.val := by
    apply openCornerArenas_recovers_footprint
    intro j
    have hG := hGeom v.val ((mem_regularPhysicalMovieBandInventory I original movie kind sub v.val).mp v.property).1.1
    exact (Int.toNat_of_nonneg (sub_nonneg.mpr (hG.nested (movie.succAbove j)).2.1)).symm
  have hRawPos (v : ↥S) (j : Fin 3) : (Fbox v.val).lower j < (Fbox v.val).upper j := by
    have hG := hGeom v.val ((mem_regularPhysicalMovieBandInventory I original movie kind sub v.val).mp v.property).1.1
    exact sub_pos.mp ((Int.natCast_pos.mpr hPhysicalPos).trans_le (hG.minimum_width (movie.succAbove j)))
  have hRawIn (v : ↥S) : (Fbox v.val).IsNestedIn (R v) := by
    rw [← hRawBox v]
    exact hTermNest v 0
  have hCollarRaw (d : D) : (C d).original.footprint = Fbox (own d.val).val :=
    (congrArg (fun X : StartingColumnCollar => X.original.footprint) (hCEq d)).trans (hRawBox (own d.val))
  let rawGuard (v : ↥S) := B.clippedGuard (Fbox v.val) stationaryGuard
  have hAgainstOther (v w : ↥S) (hne : v ≠ w) :
      Disjoint (guardBoxes v).finsetCells (rawGuard w).finsetCells := by
    apply B.disjoint_clippedGuard_of_separated (Fbox w.val) stationaryGuard
    have hn (j : Fin 3) : (guardBoxes w).lower j ≤ (Fbox w.val).lower j ∧
        (Fbox w.val).upper j ≤ (guardBoxes w).upper j :=
      ⟨(hRG w j).1.trans (hRawIn w j).1, (hRawIn w j).2.2.trans (hRG w j).2.2⟩
    exact HalfOpenLatticeBox.SeparatedBy.lower_gap ((hGuard hne).symm.mono_endpoints hn).symm
      (le_max_right _ _)
  have hOwnSlot (t : Slot S level len start top)
      (ht : (own t).val ∈ parkedBandPorts S start height level len) : t ∈ startingCollarSlots S level len start top :=
    slot_mem_startingCollar_of_topActive S level len start height t ht
  have hCollarWidth (d : D) (k : Fin 2) : stationaryGuard ≤ (C d).collarWidth k := by
    fin_cases k
    · exact (le_max_left _ _).trans (hWidths d 1).1
    · exact (le_max_left _ _).trans (hWidths d 2).1
  have hStartIn (d : D) :
      Disjoint ((C d).remainingG ∪ path d.val) (rawGuard (own d.val)).finsetCells := by
    change Disjoint ((C d).remainingG ∪ path d.val) (B.clippedGuard (Fbox (own d.val).val) stationaryGuard).finsetCells
    rw [← hCollarRaw d, Finset.disjoint_union_left]
    refine ⟨(C d).remainingG_disjoint_originalGuard B stationaryGuard (hCollarWidth d), ?_⟩
    let hAxis := startingSlot_axis S level len start top d
    let Z := (native d.val).reindexAxis hAxis
    have hWing : wing ≤ Z.native.span := by
      change wing ≤ ((native d.val).reindexAxis hAxis).native.span
      rw [(FixedApertureBentExit.reindexAxis_readback (native d.val) hAxis).2.1]
      exact hWingMin.trans (native d.val).native.span_min
    have hf : (C d).footprintWidth 1 = f (own d.val).val 1 :=
      congrArg (fun X : StartingColumnCollar => X.footprintWidth 1) (hCEq d)
    have hL : (C d).carrierWidth 1 = L (own d.val).val 1 :=
      congrArg (fun X : StartingColumnCollar => X.carrierWidth 1) (hCEq d)
    have hY' := hY d
    rw [hf, hL] at hY'
    have hS := (Nat.add_le_add_left (hCollarWidth d 0) _).trans hY'
    have hi := Z.startingNativePath_disjoint_originalGuard (R (own d.val)) B wing (nativePlane (own d.val))
      hWing (C d).collarWidth (C d).extensionWidth stationaryGuard hY' hS
    change Disjoint (Z.nativePathCore (R (own d.val)) wing (nativePlane (own d.val)))
      (B.clippedGuard ((⟨anchor (own d.val).val, side (own d.val).val, f (own d.val).val, L (own d.val).val,
          (C d).collarWidth, (C d).extensionWidth⟩ : StartingColumnCollar).original.footprint)
        stationaryGuard).finsetCells at hi
    unfold Z at hi
    rw [← hCEq d, FixedApertureBentExit.reindexAxis_nativePathCore] at hi
    exact hi
  have hLeadOwn (t : Slot S level len start top)
      (ht : (own t).val ∈ parkedBandPorts S start height level len) :
      (tube t).SeparatedBy (Fbox (own t).val) (stationaryGuard : ℤ) := by
    let d : D := ⟨t, hOwnSlot t ht⟩
    have hf : (C d).footprintWidth 2 = f (own t).val 2 :=
      congrArg (fun X : StartingColumnCollar => X.footprintWidth 2) (hCEq d)
    have hL : (C d).carrierWidth 2 = L (own t).val 2 :=
      congrArg (fun X : StartingColumnCollar => X.carrierWidth 2) (hCEq d)
    have hZ' := hZ d
    rw [hf, hL] at hZ'
    have hh := Int.ofNat_le.mpr ((Nat.add_le_add_left (hCollarWidth d 1) _).trans hZ')
    have hReach2 := hReach (own t) 2
    change (L (own t).val 2 : ℤ) ≤ (N (own t)).hi 2 at hReach2
    have hSize : (f (own t).val 2 : ℤ) = (Fbox (own t).val).upper 2 - (Fbox (own t).val).lower 2 :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hRawPos (own t) 2).le)
    push_cast at hh
    apply nativeWideLead_separatedFromPhysical
    change if side (own t).val 2 then (R (own t)).lower 2 + (stationaryGuard : ℤ) ≤ (Fbox (own t).val).lower 2
      else (Fbox (own t).val).upper 2 + (stationaryGuard : ℤ) ≤ (R (own t)).upper 2
    cases hs : side (own t).val 2 <;>
      simp only [R, NativeOwnerReceiver.box, openCornerBox, anchor, openCornerAnchor, hs, if_true,
        if_false, Bool.false_eq_true] <;> omega
  have hInner (z : T) : (localLayout z).innerNetwork ⊆ layout.arena := by
    have hn : (localLayout z).innerNetwork ⊆ (localLayout z).arena := by
      rw [← ((localLayout z).partition (Int.natCast_pos.mpr hMesh)).2]
      exact Finset.subset_union_right
    intro x hx
    have h := ProtectedNetworkLayout.sigmaFamily_arena localLayout
      (twoSidedCohortLayout_pairwise S level len start top W order arrivalSide mesh hMesh hPairLayout)
    change layout.arena = _ at h
    rw [h]
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hn hx⟩
  have hRegular (z : T) (v : ↥S) (hv : v.val ∈ parkedBandPorts S start height level len) :
      Disjoint (arena z) (rawGuard v).finsetCells := by
    have hSlot (t : Slot S level len start top) :
        Disjoint (slotTrimmedInput S level len start top F carrier C t ∪ path t) (rawGuard v).finsetCells := by
      by_cases he : own t = v
      · have hst := hOwnSlot t (he.symm ▸ hv)
        let d : D := ⟨t, hst⟩
        have hd := hStartIn d
        change Disjoint ((C d).remainingG ∪ path t) (rawGuard (own t)).finsetCells at hd
        rw [he] at hd
        simpa only [slotTrimmedInput, dif_pos hst, d] using hd
      · exact (hAgainstOther (own t) v he).mono_left
          ((hIIn t).trans (hRG (own t)).finsetCells_subset)
    apply Finset.disjoint_left.mpr
    intro x hx hz
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_left.mp (hSlot t) (Finset.mem_union_left _ ht) hz
    · rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
        exact Finset.disjoint_left.mp (hSlot t.val) (Finset.mem_union_right _ ht) hz
      · rcases Finset.mem_union.mp hx with hx | hx
        · have hSub := B.clippedGuard_in_receiverHalo (Fbox v.val) stationaryGuard (hRawIn v)
          have hx' := (((R v).guardNeighborhood (stationaryGuard : ℤ)).mem_finsetCells_iff x).mp (hSub hz)
          have hxHalo : x ∈ (paletteHalo (R v) (stationaryGuard + 1)).finsetCells := by
            apply ((paletteHalo (R v) (stationaryGuard + 1)).mem_finsetCells_iff x).mpr
            intro j
            have h := hx' j
            simp only [HalfOpenLatticeBox.guardNeighborhood, paletteHalo, Nat.cast_add, Nat.cast_one] at h ⊢
            exact ⟨by omega, by omega⟩
          exact Finset.disjoint_left.mp (hRHalo v) (hInner z hx) hxHalo
        · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
          have hSub : (lead t.val).finsetCells ⊆ (tube t.val).finsetCells :=
            ((nativeWideLead_shell _ _ _ _ (hLength t.val)).nested (Int.natCast_nonneg mesh)).finsetCells_subset
          by_cases he : own t.val = v
          · have hs := hLeadOwn t.val (he.symm ▸ hv)
            change (tube t.val).SeparatedBy (Fbox (own t.val).val) (stationaryGuard : ℤ) at hs
            rw [he] at hs
            exact Finset.disjoint_left.mp (B.disjoint_clippedGuard_of_separated (Fbox v.val) stationaryGuard hs)
              (hSub ht) hz
          · exact Finset.disjoint_left.mp (hAgainstOther (own t.val) v he)
              ((hTubeIn t.val).finsetCells_subset (hSub ht)) hz
  intro t p hp
  let v : ↥S := ⟨p, (Finset.mem_filter.mp hp).1⟩
  apply B.separatedBy_of_disjoint_clippedGuard (Fbox p) stationaryGuard (hPortBase t) (hPortPos t) (hRawPos v)
  rcases hSource t with ⟨z, i, _, _, _, _, hFit, _⟩ | ⟨d, k, _, _, _, hFit, hAside⟩
  · exact (hRegular z v hp).mono_left (hFit.trans Finset.sdiff_subset)
  · by_cases he : own d.val = v
    · rw [hCollarRaw d, he] at hAside
      exact B.disjoint_clippedGuard_of_separated (Fbox p) stationaryGuard
        (HalfOpenLatticeBox.SeparatedBy.lower_gap hAside (Int.ofNat_le.mpr hClearStation))
    · apply (hAgainstOther (own d.val) v he).mono_left
      apply hFit.trans
      intro x hx
      apply (hRG (own d.val)).finsetCells_subset
      apply (hStartFit d (hWingMin.trans (native d.val).native.span_min)).1
      rw [hStarting d]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))



end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedSelectedWallRealizedEvent_sourceCountsFirst_four_p2mProof_0e82c0834407 := @ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedSelectedWallRealizedEvent_sourceCountsFirst_four_p2mProof_0e82c0834407
