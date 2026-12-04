-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedWallActualGuardedEvent_sourceCountsFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:05:36.874934+00:00
-- url     : https://prove2.me/submissions/abc9ff11-0e9a-4bbc-86db-be2dd67bf8d6

import Mathlib.Logic.Equiv.Fin.Basic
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
import Definitions.hex_b1.hex_d4.Def_RectangleTilingsActualEventCountBudget
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_e8.hex_b6.Def_RectangleTilingsOrdinarySourceFarMargin
import Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_06.hex_0d.Def_RectangleTilingsTwoSidedPhysicalTransverse
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_f8.hex_43.Def_RectangleTilingsShoulderedUniformWallActualGuardedEvent
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_df.hex_48.Def_RectangleTilingsWallEventSourceOrder
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_b6.hex_b1.Def_RectangleTilingsCohortTerminalMatching
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_30.hex_27.Def_RectangleTilingsShoulderedUpperPrimitives
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_70.hex_f5.Def_RectangleTilingsEarlyWallReserveCompression
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Theorems.hex_6b.hex_05.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_shoulderedUpperPrimitives_splitMargins_four
import Theorems.hex_1a.hex_e5.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_shoulderedCompileWallGuardedActualEvent_withHeldRooms_four
import Theorems.hex_62.hex_32.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_shoulderedActualTwoSidedCohortPayload_uniformScale_four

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

/-! Periodic base pieces of the actual lower part of a cohort converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedArray



namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)}













end CohortCoreCover







theorem ProtectedNetworkLayout.roomCore_subset_innerNetwork {V E : Type} [Fintype V] [Fintype E]
    {g : ℤ} (L : ProtectedNetworkLayout V E g) (v : V) :
    (L.roomCore v).finsetCells ⊆ L.innerNetwork := by
  rw [L.innerNetwork_eq_biUnion]
  exact fun _ h => Finset.mem_biUnion.mpr ⟨L.roomCoreSlot v, Finset.mem_univ _, h⟩



end ContinuousRectangleTilings

end

/-! Choose and positively compile the actual outer cap with literal reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray





theorem exists_phaseOneScale_ge (M : ℕ+) (minimum : ℕ) :
    ∃ scale ≥ minimum, 0 < scale ∧ Nat.ModEq (M : ℕ) scale 1 := by
  let scale := (minimum + 1) * (M : ℕ) + 1
  have hh := Nat.mul_le_mul_left (minimum + 1) M.pos
  simp only [Nat.mul_one] at hh
  refine ⟨scale, by dsimp only [scale]; omega, by dsimp only [scale]; omega, ?_⟩
  show scale % (M : ℕ) = 1 % (M : ℕ)
  simp [scale, Nat.add_mod]



end ContinuousRectangleTilings

end

/-! Widen a fixed-aperture native exit onto an exact late regular mesh. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton









theorem wideNativeGridScale_period {M T : ℕ} (enlargement : ℕ) (hM : M ∣ T) :
    M ∣ wideNativeGridScale T enlargement :=
  hM.trans (dvd_mul_left T _)

theorem wideNativeGridWing_period {M T : ℕ} (enlargement : ℕ) (hM : M ∣ T) :
    M ∣ wideNativeGridWing T enlargement :=
  hM.trans (dvd_mul_left T _)











end ContinuousRectangleTilings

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

/-! The early literal aperture is selected independently of the late chart sizes. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- First choose the fine native mesh and the required physical
footprint aperture. After arbitrarily many late inequalities have
been combined into a lower bound, choose the coarse enlargement
without changing those native source requirements. -/
theorem exists_eventNativeMeshes (M period : ℕ+) (hPeriod : (M : ℕ) ∣ (period : ℕ))
    (baseFat basePad baseOpening : ℕ) :
    ∃ aperture pad T opening : ℕ, 2 ≤ aperture ∧ baseFat ≤ aperture ∧ basePad ≤ pad ∧
      aperture ≤ pad ∧ pad ≤ T ∧ (period : ℕ) ∣ T ∧ (M : ℕ) ∣ T ∧
      baseOpening ≤ opening ∧ 14 * T + 3 * pad ≤ opening ∧
      ∀ requested : ℕ, ∃ e : ℕ,
        requested ≤ wideNativeGridScale T e ∧ requested ≤ wideNativeGridWing T e ∧
        (period : ℕ) ∣ wideNativeGridScale T e ∧ (period : ℕ) ∣ wideNativeGridWing T e ∧
        (M : ℕ) ∣ wideNativeGridScale T e ∧ (M : ℕ) ∣ wideNativeGridWing T e := by
  let aperture := max 2 baseFat
  let pad := max aperture basePad
  let T := (period : ℕ) * pad
  let opening := max baseOpening (14 * T + 3 * pad)
  have hA : 2 ≤ aperture := le_max_left _ _
  have hP : 2 ≤ pad := hA.trans (le_max_left _ _)
  have hT : pad ≤ T := by
    have hOne : 1 ≤ (period : ℕ) := period.pos
    simpa only [one_mul] using Nat.mul_le_mul_right pad hOne
  have hPT : (period : ℕ) ∣ T := dvd_mul_right _ _
  refine ⟨aperture, pad, T, opening, hA, le_max_right _ _, le_max_right _ _, le_max_left _ _, hT,
    hPT, hPeriod.trans hPT, le_max_left _ _, le_max_right _ _, ?_⟩
  intro requested
  let e := requested
  have hOne : 1 ≤ T := (by omega : 1 ≤ pad).trans hT
  have hGrid : requested ≤ wideNativeGridScale T e := by
    have hLo : requested ≤ 8 * e + 1 := by dsimp only [e]; omega
    exact hLo.trans (by
      simpa only [wideNativeGridScale, mul_one] using Nat.mul_le_mul_left (8 * e + 1) hOne)
  have hWing : requested ≤ wideNativeGridWing T e := by
    have hLo : requested ≤ 4 * e := by dsimp only [e]; omega
    exact hLo.trans (by
      simpa only [wideNativeGridWing, mul_one] using Nat.mul_le_mul_left (4 * e) hOne)
  have hpGrid := wideNativeGridScale_period e hPT
  have hpWing := wideNativeGridWing_period e hPT
  exact ⟨e, hGrid, hWing, hpGrid, hpWing, hPeriod.trans hpGrid, hPeriod.trans hpWing⟩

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








end ContinuousRectangleTilings.TwoSidedCohortComb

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

theorem sigmaFamily_innerNetwork [Fintype Z] (L : ∀ z, ProtectedNetworkLayout (V z) (E z) g)
    (hSep : Pairwise fun z u => Disjoint (L z).arena (L u).arena) :
    (sigmaFamily L hSep).innerNetwork = Finset.univ.biUnion (fun z => (L z).innerNetwork) := by
  classical
  ext x
  simp only [innerNetwork, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨z, v⟩ | ⟨z, e⟩, hx⟩
    · exact ⟨z, .inl v, hx⟩
    · exact ⟨z, .inr e, hx⟩
  · rintro ⟨z, v | e, hx⟩
    · exact ⟨.inl ⟨z, v⟩, hx⟩
    · exact ⟨.inr ⟨z, e⟩, hx⟩

end ContinuousRectangleTilings.ProtectedNetworkLayout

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



















variable {S level len start top W order side}
  {q : Slot S level len start top → Site 3} {array : Cut S level len start top → Site 3}
  (hRead : ∀ z j, (W z).roomSite (terminal j) =
    reindexSite cohortRoutingAxes ((order z j).val.elim q array))

include hRead

private theorem cohortPlacedRoom_eq (T : ℕ) (hT : 0 < T) (z : Cut S level len start top)
    (j : Fin (CohortSize S level len start top z + 1)) :
    let L := twoSidedCohortLayout S level len start top W order side T hT z
    L.room (terminal j) = placedGridRoom T ((order z j).val.elim q array) ∧
      L.roomCore (terminal j) = placedGridCore T ((order z j).val.elim q array) := by
  intro L
  constructor
  · change (placedGridRoom T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hRead]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridRoom]
  · change (placedGridCore T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hRead]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridCore]

theorem commonTwoSidedCohortLayout_nativeRoom (T : ℕ) (hT : 0 < T)
    (hDisjoint : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (t : Slot S level len start top) :
    let L := commonTwoSidedCohortLayout S level len start top W order side T hT hDisjoint
    let v := cohortNativeRoom S level len start top order t
    L.room v = placedGridRoom T (q t) ∧ L.roomCore v = placedGridCore T (q t) ∧
      annularArmIndex 2 (side t) ∈ L.arms v := by
  intro L v
  let z := slotCohortCut S level len start top t
  let j := cohortNativeIndex S level len start top order t
  have hTag : (order z j).val = .inl t := by
    unfold j cohortNativeIndex
    rw [Equiv.apply_symm_apply]
  have hRoom := cohortPlacedRoom_eq (side := side) hRead T hT z j
  rw [hTag] at hRoom
  refine ⟨hRoom.1, hRoom.2, ?_⟩
  let ss (k : Fin (CohortSize S level len start top z + 1)) := (order z k).val.elim side (fun _ => false)
  have hArm := ((W z).physicalWithEntrances T hT (fun _ => cohortRoutingAxes.symm 2) ss).reindex_arm
    cohortRoutingAxes.symm ((W z).physicalWithEntrances_has_arm T hT (fun _ => cohortRoutingAxes.symm 2) ss j)
  have hSide : ss j = side t := by simp [ss, hTag]
  change annularArmIndex 2 (side t) ∈ ((W z).physicalTransverse T hT cohortRoutingAxes ss).arms (terminal j)
  simpa only [Equiv.symm_symm, Equiv.apply_symm_apply, hSide, TwoSidedCohortComb.physicalTransverse] using hArm



end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Literal cuts and positive lattice gaps for the regular cohort atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



theorem placedGridRoom_separated_of_distinct_sites (T : ℕ) (hT : 0 < T)
    {p q : Site 3} (h : p ≠ q) :
    (placedGridRoom T p).SeparatedBy (placedGridRoom T q) (T : ℤ) := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ q j := by
    by_contra! he
    exact h (funext he)
  have hp : 0 < gridPitch T := by unfold gridPitch; positivity
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have h := mul_le_mul_of_nonneg_right (show p j + 1 ≤ q j by omega) hp.le
    rw [add_mul, one_mul] at h
    exact ⟨j, Or.inl (by change p j * gridPitch T + 3 * (T : ℤ) + T ≤ q j * gridPitch T
                         linarith [show gridPitch T = 4 * (T : ℤ) from rfl])⟩
  · have h := mul_le_mul_of_nonneg_right (show q j + 1 ≤ p j by omega) hp.le
    rw [add_mul, one_mul] at h
    exact ⟨j, Or.inr (by change q j * gridPitch T + 3 * (T : ℤ) + T ≤ p j * gridPitch T
                         linarith [show gridPitch T = 4 * (T : ℤ) from rfl])⟩

theorem ProtectedNetworkLayout.rooms_separated_of_grid_sites {V E : Type} {T : ℕ}
    (L : ProtectedNetworkLayout V E (T : ℤ)) (hT : 0 < T)
    (p : V → Site 3) (hSites : ∀ v, L.room v = placedGridRoom T (p v)) :
    Pairwise fun v u => (L.room v).SeparatedBy (L.room u) (T : ℤ) := by
  intro v u hn
  rw [hSites v, hSites u]
  apply placedGridRoom_separated_of_distinct_sites T hT
  intro hp
  have hBox : L.room v = L.room u := by rw [hSites v, hSites u, hp]
  have hd := L.outer_disjoint (show (Sum.inl v : V ⊕ E) ≠ Sum.inl u from
    fun h => hn (Sum.inl.inj h))
  change Disjoint (L.room v).finsetCells (L.room u).finsetCells at hd
  have hAnchor : (L.room v).lower ∈ (L.room v).finsetCells := by
    apply ((L.room v).mem_finsetCells_iff _).mpr
    intro j
    refine ⟨le_rfl, ?_⟩
    rw [hSites v]
    have ht := Int.natCast_pos.mpr hT
    simp only [placedGridRoom]
    omega
  exact Finset.disjoint_left.mp hd hAnchor (by rw [← hBox]; exact hAnchor)

namespace LiteralCohortTags

open PrivateCohortComb

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
  (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)







theorem commonTwoSidedCohortLayout_roomSites (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (v : CohortRooms S level len start top) :
    (commonTwoSidedCohortLayout S level len start top W order side T hT hPair).room v =
      placedGridRoom T (reindexSite cohortRoutingAxes.symm ((W v.1).roomSite v.2)) := rfl

theorem commonTwoSidedCohortLayout_rooms_separated (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) :
    Pairwise fun v u => ((commonTwoSidedCohortLayout S level len start top W order side T hT hPair).room v).SeparatedBy
      ((commonTwoSidedCohortLayout S level len start top W order side T hT hPair).room u) (T : ℤ) :=
  (commonTwoSidedCohortLayout S level len start top W order side T hT hPair).rooms_separated_of_grid_sites hT
    (fun v => reindexSite cohortRoutingAxes.symm ((W v.1).roomSite v.2))
    (commonTwoSidedCohortLayout_roomSites W order side T hT hPair)

theorem commonTwoSidedCohortLayout_meshEndpoints (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) :
    let L := commonTwoSidedCohortLayout S level len start top W order side T hT hPair
    (∀ v j, ((T : ℤ) ∣ (L.room v).lower j) ∧ ((T : ℤ) ∣ (L.room v).upper j) ∧
      ((T : ℤ) ∣ (L.roomCore v).lower j) ∧ ((T : ℤ) ∣ (L.roomCore v).upper j)) ∧
    ∀ t j, ((T : ℤ) ∣ (L.corridor t).lower j) ∧ ((T : ℤ) ∣ (L.corridor t).upper j) ∧
      ((T : ℤ) ∣ (L.corridorCore t).lower j) ∧ ((T : ℤ) ∣ (L.corridorCore t).upper j) :=
  ⟨fun v j => (twoSidedCohortLayout_meshEndpoints W order side T hT v.1).1 v.2 j,
    fun t j => (twoSidedCohortLayout_meshEndpoints W order side T hT t.1).2 t.2 j⟩

end LiteralCohortTags

end ContinuousRectangleTilings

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









theorem twoSidedCohortLayout_outputRoom
    (q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
    (hRead : ∀ z j, (W z).roomSite (terminal j) =
      reindexSite cohortRoutingAxes ((order z j).val.elim q array))
    (T : ℕ) (hT : 0 < T) (z : Cut S level len start top) :
    let L := twoSidedCohortLayout S level len start top W order side T hT z
    let cap := localCohortOutputRoom order z
    L.room cap = placedGridRoom T (array z) ∧ L.roomCore cap = placedGridCore T (array z) := by
  intro L cap
  let j := cohortOutputIndex S level len start top order z
  have hTag : (order z j).val = .inr z := by unfold j cohortOutputIndex; rw [Equiv.apply_symm_apply]
  have hSite := hRead z j
  rw [hTag] at hSite
  constructor
  · change (placedGridRoom T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hSite]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridRoom]
  · change (placedGridCore T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hSite]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridCore]



end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Read back the complete core union of the physical two-sided event. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}

theorem cohortNativeCutUnion (f : Slot S level len start top → Finset (Site 3)) :
    (Finset.univ.biUnion fun z : Cut S level len start top =>
      Finset.univ.biUnion fun t : CohortNative z => f t.val) = Finset.univ.biUnion f := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨t.val, Finset.mem_univ _, ht⟩
  · intro hx
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨slotCohortCut S level len start top t, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨⟨t, (mem_groups S level len start top).mpr rfl⟩, Finset.mem_univ _, ht⟩⟩

private theorem biUnion_union_pointwise {J : Type} {R : Type} [DecidableEq R] (I : Finset J) (f g : J → Finset R) :
    (I.biUnion fun p => f p ∪ g p) = I.biUnion f ∪ I.biUnion g := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, h | h⟩
    · exact Or.inl ⟨i, hi, h⟩
    · exact Or.inr ⟨i, hi, h⟩
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi, Or.inl h⟩
    · exact ⟨i, hi, Or.inr h⟩

theorem actualTwoSidedCohortCores_cover
    (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
    (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
      ↥(cohortCombMembers S level len start top z))
    (side : Slot S level len start top → Bool)
    (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (R : Slot S level len start top → HalfOpenLatticeBox 3) (q : Slot S level len start top → Site 3)
    (path : Slot S level len start top → Finset (Site 3)) :
    let L := commonTwoSidedCohortLayout S level len start top W order side T hT hPair
    let localLayout := twoSidedCohortLayout S level len start top W order side T hT
    let leads (t : Slot S level len start top) := (nativeWideLeadTube (R t) T (q t) (side t) true).finsetCells
    let core (z : Cut S level len start top) :=
      (Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪
        ((localLayout z).innerNetwork ∪ Finset.univ.biUnion (fun t : CohortNative z => leads t.val))
    Finset.univ.biUnion core =
      (Finset.univ.biUnion path) ∪ (L.innerNetwork ∪ Finset.univ.biUnion leads) := by
  classical
  intro L localLayout leads core
  dsimp only [core]
  rw [biUnion_union_pointwise, biUnion_union_pointwise, cohortNativeCutUnion path, cohortNativeCutUnion leads]
  rw [show L.innerNetwork = Finset.univ.biUnion (fun z => (localLayout z).innerNetwork) from by
    exact ProtectedNetworkLayout.sigmaFamily_innerNetwork _ _]



end ContinuousRectangleTilings.LiteralCohortTags

end

/-! The quantitative event budgets use the original physical endpoint count. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open scoped BigOperators
open PrivateCohortComb

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)













theorem cohort_localPayload_count_le (z : Cut S level len start top) (maxPorts : ℕ)
    (hS : S.card ≤ maxPorts) :
    7 * Fintype.card (Room (CohortSize S level len start top z)) +
      Fintype.card (Link (CohortSize S level len start top z)) + Fintype.card (CohortNative z) ≤
        50 * maxPorts + 23 := by
  have h := (Finset.card_filter_le _ _ : (groups S level len start top z).card ≤
    (Finset.univ : Finset (Slot S level len start top)).card)
  rw [Finset.card_univ] at h
  have hM := (cohort_room_link_budgets S level len start top maxPorts hS).2.2.1
  have hGroup : (groups S level len start top z).card ≤ 2 * maxPorts := h.trans hM
  simp only [CohortNative, Fintype.card_coe, CohortSize, Room, Link, Fintype.card_sum, Fintype.card_fin]
  omega

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Keep the late room needed by a collector independent of early wall contact. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.normalFarMargin_of_width {d : ℕ}
    {A R : HalfOpenLatticeBox d} (j : Fin d) (far : ℤ)
    (hWidth : R.upper j - R.lower j + 2 * far ≤ A.upper j - A.lower j) :
    far ≤ R.lower j - A.lower j ∨ far ≤ A.upper j - R.upper j := by
  omega







namespace EventStreamFarMargin







end EventStreamFarMargin

namespace StartingColumnCollar



end StartingColumnCollar

end ContinuousRectangleTilings

end

/-! Extend the actual chart atlas by its two ambient walls and keep every eligible endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

theorem IsCoarseAtlasCut.eligible_for_reserve {B : HalfOpenLatticeBox 3} {phase : Site 3}
    {mesh fat : ℕ} {j : Fin 3} {x reserve : ℤ}
    (h : IsCoarseAtlasCut B phase mesh fat j x) (hReserve : reserve < (fat : ℤ)) :
    EarlyWallReserve.EligibleCut (B.lower j) (B.upper j) reserve x := by
  rcases h with h | h | ⟨_, hl, hu⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)



namespace EarlyWallReserve











end EarlyWallReserve

end ContinuousRectangleTilings

end

/-! The original and auxiliary event constructions share one early phase and one late mesh. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- Select the actual coprime auxiliary palette before its three-dimensional
threshold. After that threshold, enlarge its period, and choose a single
array scale congruent to one in both palettes. The native physical aperture
is fixed before any request for the regular chart mesh or wing. -/
theorem exists_eventSharedPhaseSchedule (M : ℕ+) (requiredWidth : ℕ) :
    ∃ c d : ℕ+, Nat.Coprime c d ∧ requiredWidth ≤ c ∧ requiredWidth ≤ d ∧
      (auxiliaryBarPalette M c d).card = 12 ∧
      ∀ auxiliaryThreshold : ℕ, ∃ period : ℕ+,
        auxiliaryThreshold ≤ (period : ℕ) ∧ (M : ℕ) ∣ (period : ℕ) ∧
        (∀ R ∈ auxiliaryBarPalette M c d, ∀ j,
          (R j : ℕ) ∣ (period : ℕ) ∧ (R j : ℕ) + requiredWidth + 1 ≤ (period : ℕ)) ∧
        ∀ scaleFloor : ℕ, ∃ a : ℕ,
          0 < a ∧ scaleFloor ≤ a ∧ Nat.ModEq (period : ℕ) a 1 ∧ Nat.ModEq (M : ℕ) a 1 ∧
          ∀ baseFat basePad baseOpening : ℕ, ∃ aperture pad T opening : ℕ,
            2 ≤ aperture ∧ baseFat ≤ aperture ∧ basePad ≤ pad ∧ aperture ≤ pad ∧ pad ≤ T ∧
            (period : ℕ) ∣ T ∧ (M : ℕ) ∣ T ∧ baseOpening ≤ opening ∧ 14 * T + 3 * pad ≤ opening ∧
            ∀ requested : ℕ, ∃ e : ℕ,
              requested ≤ wideNativeGridScale T e ∧ requested ≤ wideNativeGridWing T e ∧
              (period : ℕ) ∣ wideNativeGridScale T e ∧ (period : ℕ) ∣ wideNativeGridWing T e ∧
              (M : ℕ) ∣ wideNativeGridScale T e ∧ (M : ℕ) ∣ wideNativeGridWing T e := by
  obtain ⟨c, d, original, hCD, _, _, hC, hD, hCard, hOriginal, hSides⟩ :=
    exists_auxiliaryBarScales M requiredWidth
  refine ⟨c, d, hCD, hC, hD, hCard, ?_⟩
  intro auxiliaryThreshold
  let multiple := max 1 auxiliaryThreshold
  let period : ℕ+ := ⟨(original : ℕ) * multiple, Nat.mul_pos original.pos
    ((by decide : 0 < (1 : ℕ)).trans_le (le_max_left _ _))⟩
  have hDiv : (original : ℕ) ∣ (period : ℕ) := dvd_mul_right _ _
  have hLe : (original : ℕ) ≤ (period : ℕ) := Nat.le_of_dvd period.pos hDiv
  have hTh : auxiliaryThreshold ≤ (period : ℕ) := by
    change auxiliaryThreshold ≤ (original : ℕ) * multiple
    have hMul := Nat.mul_le_mul_right multiple (show 1 ≤ (original : ℕ) from original.pos)
    simp only [one_mul] at hMul
    exact (le_max_right 1 auxiliaryThreshold).trans hMul
  have hMP := hOriginal.trans hDiv
  refine ⟨period, hTh, hMP, fun R hR j => ⟨(hSides R hR j).1.trans hDiv, (hSides R hR j).2.trans hLe⟩, ?_⟩
  intro scaleFloor
  obtain ⟨a, ha, hPos, hPhase⟩ := exists_phaseOneScale_ge period scaleFloor
  exact ⟨a, hPos, ha,
    hPhase, hPhase.of_dvd hMP, fun p q r => exists_eventNativeMeshes M period hMP p q r⟩

end ContinuousRectangleTilings

end

/-! Uniform physical event construction from actual guarded native and regular geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 21000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton PrivateCohortComb
open scoped BigOperators







/-- The auxiliary palette and both microscopic phase parameters are chosen
before any event count. Both the projected and the upper auxiliary tilings
are constructed inside the actual positive event stage. -/
theorem exists_uniformShoulderedWallActualGuardedEvent_sourceCountsFirst_four_p2mProof_82ef05b6abe8 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : shoulderedWallActualGuardedStatement P movie true := by
  classical
  obtain ⟨Dq, hDq, compile⟩ := exists_shoulderedCompileWallGuardedActualEvent_withHeldRooms_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, compile⟩ := compile M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  obtain ⟨qMinimum, hQMin, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAper, hRadius, hTransWidth, hNeed, hNeedEq, compile⟩ := compile guard hg
  obtain ⟨collarCutoff, collarBuild⟩ := hP.exists_shoulderedUpperPrimitives_splitMargins_four M hM radius hRadius
  let paddedUpper := max upper collarCutoff
  refine ⟨qMinimum, hQMin, minimum, lower, paddedUpper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff,
    need, hMin, hLo, hUp.trans_le (le_max_left _ _), hOrd, hTransverse, hAper, hRadius, hTransWidth, hNeed, hNeedEq, ?_⟩
  obtain ⟨c, d, hCD, hc, hd, _, phases⟩ := exists_eventSharedPhaseSchedule M ordinaryTransverse
  obtain ⟨DH, _, upperFill⟩ := exists_shoulderedActualTwoSidedCohortPayload_uniformScale_four hP M c d movie ordinaryTransverse minimum
    hTransverse hc hd hCD hM
  obtain ⟨period, hDH, hMP, hPeriods, phases⟩ := phases DH
  have hAuxPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ) :=
    fun R hR j => (hPeriods R hR j).1
  refine ⟨c, d, period, hCD, hc, hd, hMP, hAuxPeriod, fun reserve hPeriodR hReserve scaleFloor => ?_⟩
  obtain ⟨hMinimum, _, upperFill⟩ := upperFill period hAuxPeriod hMP hDH reserve hPeriodR
  let scaleNeed := max hMinimum (max collarCutoff (2 * radius.toNat + (M : ℕ) + 1))
  obtain ⟨scale, hScale, hScaleBound, hPhase, hOriginalPhase, chooseMesh⟩ :=
    phases (max scaleFloor (max qMinimum scaleNeed))
  have hQScale : qMinimum ≤ scale := (le_max_left _ _).trans ((le_max_right _ _).trans hScaleBound)
  have hNeedScale : scaleNeed ≤ scale := (le_max_right _ _).trans ((le_max_right _ _).trans hScaleBound)
  have hHScale : hMinimum ≤ scale := (le_max_left _ _).trans hNeedScale
  have hCollarScale : collarCutoff ≤ scale := (le_max_left _ _).trans ((le_max_right _ _).trans hNeedScale)
  have hWidthScale : 2 * radius.toNat + (M : ℕ) + 1 ≤ scale := (le_max_right _ _).trans ((le_max_right _ _).trans hNeedScale)
  obtain ⟨KH, nativeFat, nativeClear, hNativeFat, hNativeClear, upperFill⟩ :=
    upperFill scale hHScale hPhase
  refine ⟨scale, hScale, (le_max_left _ _).trans hScaleBound, hQScale, hPhase, hOriginalPhase,
    KH, nativeFat, nativeClear, hNativeFat, hNativeClear, fun K baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPeriodT, hMT, hOpen, hOpenFit, chooseEnlargement⟩ := chooseMesh baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPeriodT, hMT, hOpen, hOpenFit, chooseEnlargement, fun maxPorts => ?_⟩
  obtain ⟨arrayBound, upperFill⟩ := upperFill maxPorts
  obtain ⟨regularFat, regularClear, hRegularFat, hRegularClear, upperFill⟩ :=
    upperFill (50 * maxPorts + 23) (2 * maxPorts)
  let sourceBound (gap depth : ℕ) : ℕ :=
    if h : nativeClear ≤ gap ∧ regularClear ≤ gap ∧ scale * (period : ℕ) + gap ≤ depth then
      Classical.choose (upperFill gap depth h.1 h.2.1 h.2.2) + 3 * arrayBound
    else 0
  refine ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, fun stationaryBound => ?_⟩
  let maximumNodes := 2 * (37 * maxPorts + stationaryBound) + 2
  let qCount := (maximumNodes * maximumNodes) ^ 3 + 26 * (12 * maxPorts)
  obtain ⟨qFat, qClear, hQFat, hQClear, compile⟩ := compile scale K qCount maxPorts hQScale
  refine ⟨qFat, qClear, hQFat, hQClear, ?_⟩
  intro packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep
  let bound := sourceBound nativeGap nativeDepth
  let rawBound := Classical.choose (upperFill nativeGap nativeDepth hgN hgR hDep)
  have hBound : bound = rawBound + 3 * arrayBound := by
    exact dif_pos ⟨hgN, hgR, hDep⟩
  have upperFill := @Classical.choose_spec _ _ (upperFill nativeGap nativeDepth hgN hgR hDep)
  intro ι σ _ S B start height level len anchor side f L stationaryBoxes stationaryActual clear collarMargin arrayGap arraySpace
    top stationary T D A F carrier parked physical hMax hStatCount
    hMeet hParts hCarrier hCarrierFit hStat hStatClear hPer hMargins hHeight hClear
    C path omitted R guardBoxes enlargement W order fine q arrivalSide plane array mesh wing hMesh hPairLayout receive
    localLayout layout remote room own tube lead late lateAt core input arena direct Q slotInput raw
    hRead hDirectFit hFoot hSizes hCut hApart hInside hPair hOmit hFinal hRaw
    hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan
    hGuard hSS hRS hArena hRHalo hSHalo hOwn hFit hLength hTubeIn hLeadApart hLeadStat
    hLeadPair hOmitFit hSep hDepth hRequired hFar
    hLabels hCoreWide hMeshPer hPath hNative hNativeCut hInputCut hWidthR hFatR hCollarR hFine hPlane hTang hNativeDepth hWindow
    hWideLength hRegularMesh hArrayGap hIDis hIPair hIIn hLate hRawCore hPackWidth hShoulderMesh hFarRoom hCarrierRead
    hActual hInterior hGuardGeom
  obtain ⟨hRooms, hLinks, hSlots, hCuts⟩ := cohort_room_link_budgets S level len start top maxPorts hMax
  let n := 2 * (Fintype.card ↥S + Fintype.card σ + Fintype.card (CohortRooms S level len start top) +
    (Fintype.card (CohortLinks S level len start top) + Fintype.card (Slot S level len start top)) +
    Fintype.card (CohortRooms S level len start top)) + 2
  have hNativeCount : Fintype.card ↥S ≤ maxPorts := by simpa only [Fintype.card_coe] using hMax
  have hNodes : n ≤ maximumNodes := by
    dsimp only [n, maximumNodes]
    omega
  have hQCount : (n * n) ^ 3 + 26 * Fintype.card (CohortRooms S level len start top) ≤ qCount :=
    Nat.add_le_add (Nat.pow_le_pow_left (Nat.mul_le_mul hNodes hNodes) _) (Nat.mul_le_mul_left _ hRooms)
  have hY (t : D) : (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1 :=
    ((hSizes t 1).2.2).trans' (Nat.le_add_right _ _)
  have hZ (t : D) : (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2 :=
    ((hSizes t 2).2.2).trans' (Nat.le_add_right _ _)
  have hCollar (t : D) (j : Fin 2) : (M : ℕ) ∣ (C t).collarWidth j := by
    fin_cases j
    · exact (hSizes t 1).2.1
    · exact (hSizes t 2).2.1
  have roomFit (z : T) : (room z).finsetCells ⊆ core z := by
    intro x hx
    apply Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_biUnion.mpr ⟨Sum.inl (localCohortOutputRoom order z), Finset.mem_univ _,
      Finset.mem_union_left _ hx⟩
  have localInLayout (z : T) : (localLayout z).innerNetwork ⊆ layout.arena := by
    have hn : (localLayout z).innerNetwork ⊆ (localLayout z).arena := by
      rw [← ((localLayout z).partition (Int.natCast_pos.mpr hMesh)).2]
      exact Finset.subset_union_right
    intro x hx
    have h := ProtectedNetworkLayout.sigmaFamily_arena localLayout
      (twoSidedCohortLayout_pairwise S level len start top W order arrivalSide mesh hMesh hPairLayout)
    change layout.arena = _ at h
    rw [h]
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hn hx⟩
  have leadInTube (t : Slot S level len start top) : (lead t).finsetCells ⊆ (tube t).finsetCells :=
    ((nativeWideLead_shell _ _ _ _ (hLength t)).nested (Int.natCast_nonneg mesh)).finsetCells_subset
  have hCohortNative (z : T) : Fintype.card (CohortNative z) ≤ 2 * maxPorts := by
    simp only [CohortNative, Fintype.card_coe]
    exact (show (groups S level len start top z).card ≤ Fintype.card (Slot S level len start top) from
      Finset.card_le_univ _).trans hSlots
  have hWallRoom (j : Fin 3) : 4 * (reserve : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j :=
    (by exact_mod_cast hWidthR : 4 * (reserve : ℤ) + (M : ℤ) ≤ chartFat).trans (hAmbient j)
  have hRWall (p : ↥S) : EarlyWallReserve.EligibleBox B (R p) reserve :=
    fun j => ⟨((hRCut p j).1).eligible_for_reserve (Int.ofNat_lt.mpr hFatR),
      ((hRCut p j).2).eligible_for_reserve (Int.ofNat_lt.mpr hFatR)⟩
  have hRoomR (j : Fin 3) : B.lower j + 2 * (reserve : ℤ) < B.upper j := by
    have h := hWallRoom j
    have hm := Int.ofNat_lt.mpr M.pos
    omega
  have hRInside (p : ↥S) : (R p).IsNestedIn B := fun j =>
    ⟨((hGB p j).1).trans (hRG p j).1, (hRG p j).2.1, ((hRG p j).2.2).trans (hGB p j).2.2⟩
  have hRNormal (t : Slot S level len start top) : (reserve : ℤ) < (R (own t)).upper 2 - (R (own t)).lower 2 := by
    have h := hNativeDepth t
    have hp := hPlane t
    have hNN := Int.natCast_nonneg (scale * (period : ℕ) + nativeGap)
    have hr := Int.natCast_pos.mpr hReserve
    cases hS : arrivalSide t <;> simp only [hS, Bool.false_eq_true, if_true, if_false] at h <;> omega
  have hLocalArena (z : T) : (localLayout z).arena ⊆ (⟨fun j => B.lower j + (reserve : ℤ) + 1,
      fun j => B.upper j - (reserve : ℤ) - 1⟩ : HalfOpenLatticeBox 3).finsetCells := by
    have h := ProtectedNetworkLayout.sigmaFamily_arena localLayout
      (twoSidedCohortLayout_pairwise S level len start top W order arrivalSide mesh hMesh hPairLayout)
    change layout.arena = _ at h
    intro x hx
    have hz : x ∈ layout.arena := by
      rw [h]
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hx⟩
    have hx' := (HalfOpenLatticeBox.mem_finsetCells_iff _ x).mp (hArena hz)
    apply (HalfOpenLatticeBox.mem_finsetCells_iff _ x).mpr
    intro j
    have he := hx' j
    have hC := Int.ofNat_lt.mpr hFatR
    change B.lower j + (chartFat : ℤ) ≤ x j ∧ x j < B.upper j - (chartFat : ℤ) at he
    change B.lower j + (reserve : ℤ) + 1 ≤ x j ∧ x j < B.upper j - (reserve : ℤ) - 1
    omega
  let shoulder := ordinaryCohortShoulderWidth period radius M collarCutoff arraySpace
  let WFloor := arraySpace + 2 * radius.toNat + (M : ℕ) + collarCutoff + 2
  have hWF : WFloor ≤ shoulder := Nat.le_mul_of_pos_right _ period.pos
  have hWS : (period : ℕ) ≤ shoulder := Nat.le_mul_of_pos_left _ (by omega)
  have hWP : (period : ℕ) ∣ shoulder := dvd_mul_left _ _
  have hWPM : (M : ℕ) ∣ shoulder := hMP.trans hWP
  have hWCut : (collarCutoff : ℤ) ≤ (shoulder : ℤ) :=
    Int.ofNat_le.mpr ((show collarCutoff ≤ WFloor from by dsimp only [WFloor]; omega).trans hWF)
  have hWideShoulder : (arraySpace : ℤ) + 2 * radius + (M : ℤ) < (shoulder : ℤ) := by
    have h : (WFloor : ℤ) ≤ (shoulder : ℤ) := Int.ofNat_le.mpr hWF
    dsimp only [WFloor] at h
    push_cast at h
    rw [Int.toNat_of_nonneg hRadius.le] at h
    have := Int.natCast_nonneg collarCutoff
    omega
  have hCutOld (z : T) : start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top := by
    have h := hCut z
    have hp : (upper : ℤ) ≤ (paddedUpper : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
    exact ⟨h.1, by omega⟩
  have hTime (z : T) : collarCutoff ≤ (top - z.val).toNat := by
    have h := (hCut z).2
    have hCut : (collarCutoff : ℤ) ≤ (paddedUpper : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
    omega
  have choosePayload (z : T) : ∃ (_core : CohortCoreCover M minimum (core z))
      (X : PhysicalCohortArrayPattern P M movie (input z) (room z) scale arrayGap (z.val - start).toNat arrayBound),
      ∃ H : ShoulderedUpperPrimitives P M movie B z.val (top - z.val).toNat reserve
        (2 * bound) radius arraySpace (arena z) (fun p => arrayFootprint movie (X.array p) scale),
      ∀ p, let j := H.normal p
        ((max reserve arraySpace : ℕ) : ℤ) ≤ (H.box p).lower j - B.lower j ∨
        ((max reserve arraySpace : ℕ) : ℤ) ≤ B.upper j - (H.box p).upper j := by
    have hCap : room z = placedGridCore mesh (array z) :=
      (twoSidedCohortLayout_outputRoom W order arrivalSide q array hLabels mesh hMesh z).2
    have hSize (j : Fin 3) : (footprintPackingWidth (M : ℕ) scale arrayGap arrayBound : ℤ) ≤
        (room z).upper j - (room z).lower j := by
      rw [hCap]
      have h := Int.ofNat_le.mpr hPackWidth
      change (footprintPackingWidth (M : ℕ) scale arrayGap arrayBound : ℤ) ≤
        (array z j * gridPitch mesh + 2 * (mesh : ℤ)) -
          (array z j * gridPitch mesh + mesh)
      omega
    have hRoomSize (j : Fin 3) : (room z).upper j - (room z).lower j = mesh := by
      rw [hCap]
      change array z j * gridPitch mesh + 2 * (mesh : ℤ) - (array z j * gridPitch mesh + mesh) = mesh
      omega
    have hShoulderSize (j : Fin 3) : (ordinaryCohortShoulderMesh M period radius collarCutoff arraySpace maxPorts
        arrayBound reserve scale KH nativeFat regularFat regularClear nativeGap nativeDepth arrayGap : ℤ) ≤
        (room z).upper j - (room z).lower j := by
      rw [hRoomSize]
      exact Int.ofNat_le.mpr hShoulderMesh
    obtain ⟨coreCover, Y, aux, hHoles, hHolePair, hAux⟩ :=
      upperFill shoulder hWS hWP S hMax B A level len start top C W order (R ∘ own) fine q array arrivalSide plane path fineT enlargement
      arrayGap hMesh z hParts hCarrier hRead hCollar hY hZ (hRaw z) hLabels hCoreWide hMeshPer
      (fun t => hPath t.val) (fun t => hNative t.val) hRoomR (hLocalArena z)
      (fun t => hRInside (own t.val)) (fun t => hFit t.val) (fun t => hRNormal t.val)
      (by omega) (fun t => hFine t.val) (fun t => hPlane t.val)
      (fun t => hTang t.val) (fun t => hNativeDepth t.val) hWindow (fun t => hWideLength t.val)
      hRegularMesh (fun t => (hLeadApart t.val).mono (localInLayout z) (leadInTube t.val))
      (fun t u h => (hLeadPair (fun e => h (Subtype.ext e))).mono (leadInTube t.val) (leadInTube u.val))
      (cohort_localPayload_count_le S level len start top z maxPorts hMax) (hCohortNative z)
      (fun t => hIDis t.val) (fun t u h => hIPair (fun e => h (Subtype.ext e))) (fun t => hIIn t.val)
        (fun t => hLate z (own t.val)) (fun t => hRP (own t.val)) (hRawCore z) hSize
      (fun t => hNativeCut t.val) (fun t => hInputCut t.val) (fun t => hRWall (own t.val))
      ((hInside (.inl z)).trans Finset.sdiff_subset) hShoulderSize
    let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) scale
    let out (p : Fin Y.count) := paletteHalo (atom p) shoulder
    have hAtomScale (p : Fin Y.count) (j : Fin 3) : (scale : ℤ) ≤ (atom p).upper j - (atom p).lower j := by
      change (scale : ℤ) ≤ (arrayFootprint movie (Y.array p) scale).upper j - (arrayFootprint movie (Y.array p) scale).lower j
      rw [arrayFootprint_width]
      exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ (deleteAxisBox movie (Y.array p).tile.val j).pos)
    have hAtomWidth (p : Fin Y.count) (j : Fin 3) : 2 * radius + (M : ℤ) < (atom p).upper j - (atom p).lower j := by
      have h := Int.ofNat_le.mpr hWidthScale
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Int.toNat_of_nonneg hRadius.le] at h
      exact (by omega : 2 * radius + (M : ℤ) < (scale : ℤ)).trans_le (hAtomScale p j)
    have hAtomCut (p : Fin Y.count) (j : Fin 3) : (collarCutoff : ℤ) ≤ (atom p).upper j - (atom p).lower j :=
      (Int.ofNat_le.mpr hCollarScale).trans (hAtomScale p j)
    have hOutSub (p : Fin Y.count) : (out p).finsetCells ⊆ arena z :=
      (hHoles p).finsetCells_subset.trans ((roomFit z).trans Finset.subset_union_right)
    have hOutPos (p : Fin Y.count) (j : Fin 3) : (out p).lower j < (out p).upper j := by
      have h := (Int.natCast_pos.mpr hScale).trans_le (hAtomScale p j)
      have hn := Int.natCast_nonneg shoulder
      change (atom p).lower j - (shoulder : ℤ) < (atom p).upper j + (shoulder : ℤ)
      omega
    have hRoomLocal : (room z).finsetCells ⊆ (localLayout z).arena := by
      apply ((localLayout z).roomCore_subset_innerNetwork (localCohortOutputRoom order z)).trans
      rw [← ((localLayout z).partition (Int.natCast_pos.mpr hMesh)).2]
      exact Finset.subset_union_right
    have hOutInset (p : Fin Y.count) (j : Fin 3) : B.lower j + (reserve : ℤ) ≤ (out p).lower j ∧
        (out p).upper j + (reserve : ℤ) ≤ B.upper j := by
      have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hOutPos p)
        (((hHoles p).finsetCells_subset.trans hRoomLocal).trans (hLocalArena z)) j
      change B.lower j + (reserve : ℤ) + 1 ≤ (out p).lower j ∧ (out p).upper j ≤ B.upper j - (reserve : ℤ) - 1 at h
      exact ⟨by omega, by omega⟩
    let far := max reserve arraySpace
    have hFarReserve : reserve ≤ far := le_max_left _ _
    have hFarSplit (j : Fin 3) :
        2 * (far : ℤ) + 2 * ((max reserve far : ℕ) : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j := by
      rw [max_eq_right hFarReserve]
      have h := hFarRoom.splitRoom j
      change 4 * (far : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j at h
      omega
    have hHaloFar (p : Fin Y.count) (j : Fin 3) :
        (far : ℤ) ≤ (out p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (out p).upper j := by
      apply HalfOpenLatticeBox.normalFarMargin_of_width
      have hNested := hHoles p j
      change (room z).lower j ≤ (out p).lower j ∧
        (out p).lower j ≤ (out p).upper j ∧ (out p).upper j ≤ (room z).upper j at hNested
      have hWidth := hRoomSize j
      have hAmbient := hFarRoom.haloRoom j
      change (mesh : ℤ) + 2 * (far : ℤ) ≤ _ at hAmbient
      omega
    obtain ⟨H, hFar⟩ := collarBuild B movie z.val (top - z.val).toNat reserve far rawBound ordinaryTransverse shoulder
      arraySpace (arena z) atom aux ((hInside (.inl z)).trans Finset.sdiff_subset) hOutSub hOutInset hHolePair
      hAtomCut hAtomWidth (Int.natCast_nonneg _) hWideShoulder hWCut hWPM (hTime z) hTransverse
      hTransWidth hReserve hFarReserve hFarSplit hHaloFar hAux
    have hHCount : H.count ≤ 2 * bound := by
      have hCard : Fintype.card (Fin Y.count) ≤ arrayBound := by simpa only [Fintype.card_fin] using Y.count_le
      calc
        H.count ≤ 2 * rawBound + 6 * Fintype.card (Fin Y.count) := H.count_le
        _ ≤ 2 * rawBound + 6 * arrayBound := Nat.add_le_add_left (Nat.mul_le_mul_left _ hCard) _
        _ = 2 * bound := by rw [hBound]; omega
    let X := Y.weakenGap (le_max_left arrayGap _)
    exact ⟨coreCover, X, {H with count_le := hHCount}, hFar⟩
  choose hCore X H hPrimFar using choosePayload
  have hDirectFar (d : D) (k : Fin 2) :
      ((C d).collarWidth k : ℤ) + 2 * ((max reserve arraySpace : ℕ) : ℤ) ≤
        B.upper (StartingColumnCollar.normal k) - B.lower (StartingColumnCollar.normal k) := by
    have hOwner : (own d.val).val ∈ S := (own d.val).property
    have hRoom := hFarRoom.carrierRoom _ hOwner (StartingColumnCollar.normal k)
    have hWidth : (C d).collarWidth k ≤ (C d).carrierWidth (StartingColumnCollar.normal k) := by
      fin_cases k
      · have h := (hSizes d 1).2.2
        change (C d).footprintWidth 1 + (C d).collarWidth 0 + collarMargin ≤ (C d).carrierWidth 1 at h
        exact by simpa only [StartingColumnCollar.normal] using
          (show (C d).collarWidth 0 ≤ (C d).carrierWidth 1 by omega)
      · have h := (hSizes d 2).2.2
        change (C d).footprintWidth 2 + (C d).collarWidth 1 + collarMargin ≤ (C d).carrierWidth 2 at h
        exact by simpa only [StartingColumnCollar.normal] using
          (show (C d).collarWidth 1 ≤ (C d).carrierWidth 2 by omega)
    rw [hCarrierRead] at hWidth
    have hw := Int.ofNat_le.mpr hWidth
    omega
  have hCoreUnion : Finset.univ.biUnion core = (Finset.univ.biUnion path) ∪ late :=
    actualTwoSidedCohortCores_cover W order arrivalSide mesh hMesh hPairLayout (R ∘ own) q path
  obtain ⟨hRoomDiv, hLinkDiv⟩ := commonTwoSidedCohortLayout_meshEndpoints W order arrivalSide mesh hMesh hPairLayout
  have hSeparated := commonTwoSidedCohortLayout_rooms_separated W order arrivalSide mesh hMesh hPairLayout
  have hReadRemote (t : Slot S level len start top) :
      layout.room (remote t) = placedGridRoom mesh (q t) ∧ layout.roomCore (remote t) = placedGridCore mesh (q t) := by
    have h := commonTwoSidedCohortLayout_nativeRoom (side := arrivalSide) hLabels mesh hMesh hPairLayout t
    exact ⟨h.1, h.2.1⟩
  obtain ⟨ports, inventory, streams, hWidth, hStreamPair, hAtoms, hAllAtoms, hProvenance, hProtected, hSource, hClearPhysical, hPositive⟩ :=
    compile packetGap receiverDepth chartFat hgQ hfQ S B start height level len anchor side f L
    stationaryBoxes stationaryActual bound clear collarMargin reserve arrayBound arrayGap arraySpace hMeet hParts hCarrier hCarrierFit
    hStat hStatClear hPer hMargins hScale hHeight hClear C core path omitted room R guardBoxes mesh hMesh layout q
    arrivalSide remote receive X hRead hDirectFit hFoot hSizes hCutOld hApart roomFit hCore H hPrimFar hDirectFar hCollarR hInside hPair
    hCoreUnion hOmit hFinal hRaw hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan
    hGuard hSS hRS hArena hRoomDiv (fun e j => (hLinkDiv e j).2.2) hRHalo hSHalo hSeparated hOwn hReadRemote hFit
    hLength hTubeIn hLeadApart hLeadStat hLeadPair hQCount hNativeCount hOmitFit hSep hDepth hRequired hFar
    hActual hInterior hGuardGeom
  have hDirectCount : Fintype.card D ≤ Fintype.card (Slot S level len start top) := by
    change Fintype.card ↥(startingCollarSlots S level len start top) ≤ _
    simpa only [Fintype.card_coe, Finset.card_univ, startingCollarSlots] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (Slot S level len start top)))
        (p := fun t => t.val.2 = false ∧ eventMode S level len start top t.val.1 = .startingParked))
  have hPortCount : streams.count ≤ 4 * maxPorts * max (2 * bound) 2 := by
    have hC : Fintype.card T ≤ 2 * maxPorts := hCuts
    have hD : Fintype.card D ≤ 2 * maxPorts := hDirectCount.trans hSlots
    have hSum : Fintype.card (T ⊕ D) ≤ 4 * maxPorts := by
      rw [Fintype.card_sum]
      exact (Nat.add_le_add hC hD).trans (by omega)
    exact streams.count_le.trans (Nat.mul_le_mul_right _ hSum)
  let keys (z : T) : Finset (ArrayCarrier P) := Finset.univ.image
    (fun j => (((X z).array j).tile, ((X z).array j).anchor))
  have hKeys : inventory.carriers ⊆ Finset.univ.biUnion keys := by
    intro p hp
    obtain ⟨z, j, h⟩ := hAllAtoms p hp
    refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩
    exact (congrArg (fun a : Atom P => (a.tile, a.anchor)) h).symm
  have hEachCount (z : T) : (keys z).card ≤ arrayBound := by
    calc
      _ ≤ Fintype.card (Fin (X z).count) := by
        simpa only [keys, Finset.card_univ] using (Finset.card_image_le
          (s := (Finset.univ : Finset (Fin (X z).count)))
          (f := fun j => (((X z).array j).tile, ((X z).array j).anchor)))
      _ ≤ _ := by simpa only [Fintype.card_fin] using (X z).count_le
  have hArrayCount : inventory.carriers.card ≤ 2 * maxPorts * arrayBound := calc
    _ ≤ (Finset.univ.biUnion keys).card := Finset.card_le_card hKeys
    _ ≤ ∑ z : T, (keys z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z : T, arrayBound := Finset.sum_le_sum fun z _ => hEachCount z
    _ = Fintype.card T * arrayBound := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hCuts
  exact ⟨X, H, ports, inventory, streams, hPortCount, hArrayCount, hWidth, hStreamPair, hAtoms,
    hAllAtoms, hProvenance, hProtected, hSource, hClearPhysical, hPositive⟩

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedWallActualGuardedEvent_sourceCountsFirst_four_p2mProof_82ef05b6abe8 := @ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedWallActualGuardedEvent_sourceCountsFirst_four_p2mProof_82ef05b6abe8
