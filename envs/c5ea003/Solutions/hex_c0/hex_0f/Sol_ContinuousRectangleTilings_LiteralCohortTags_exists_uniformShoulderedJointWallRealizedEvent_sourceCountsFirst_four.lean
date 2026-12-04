-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedJointWallRealizedEvent_sourceCountsFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:24:38.693706+00:00
-- url     : https://prove2.me/submissions/de59c699-2c66-41ca-9255-950b2d04b605

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_82.hex_bf.Def_RectangleTilingsJointNativeOwnerReceivers
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_3b.hex_c5.Def_RectangleTilingsShoulderedJointSelectedWallEvent
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_df.hex_48.Def_RectangleTilingsWallEventSourceOrder
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_30.hex_27.Def_RectangleTilingsShoulderedUpperPrimitives
import Definitions.hex_f8.hex_43.Def_RectangleTilingsShoulderedUniformWallActualGuardedEvent
import Definitions.hex_af.hex_d6.Def_RectangleTilingsShoulderedSelectedPreparedWallEvent
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_e8.hex_b6.Def_RectangleTilingsOrdinarySourceFarMargin
import Definitions.hex_59.hex_d1.Def_RectangleTilingsOrdinaryNativeOwnerNode
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_07.hex_50.Def_RectangleTilingsEventStationaryGuardBox
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Theorems.hex_0c.hex_f0.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_uniformShoulderedSelectedWallRealizedEvent_sourceCountsFirst_four
import Theorems.hex_60.hex_9d.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_jointNativeOwnerReceivers_withStartingNear_three
import Theorems.hex_fa.hex_5b.Thm_ContinuousRectangleTilings_nativeInnerEnclosure_atlasCuts_zero

/-! Uniformly fill literal event-free slabs of an actual directional problem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule





theorem DirectionalHoleKind.base_gap_of_not_run {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (hKind : kind.isBaseRun = false) (g₀ G : ℕ) (j : Fin 3) :
    kind.requiredGap g₀ G (movie.succAbove j) = G := by
  rw [DirectionalHoleKind.requiredGap.eq_def, if_neg (Fin.succAbove_ne _ _)]
  cases kind <;> first | rfl | cases hKind



end ContinuousRectangleTilings

end

/-! Widen a fixed-aperture native exit onto an exact late regular mesh. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton







theorem wideNativeGridScale_ge (T enlargement : ℕ) : T ≤ wideNativeGridScale T enlargement := by
  simpa [wideNativeGridScale] using Nat.mul_le_mul_right T (Nat.le_add_left 1 (8 * enlargement))





/-- Each widened native cross section is exactly one coarse core
cross section, including the endpoint phases on both tangent axes. -/
theorem nativeLandingRoom_wideGrid_tangent (R : HalfOpenLatticeBox 3)
    (T enlargement : ℕ) (fine coarse : Site 3) (reflected : Bool) (cut : ℤ)
    (j : Fin 3) (hj : j ≠ 2) (hLabel : fine j = wideNativeFineLabel enlargement (coarse j)) :
    let B := nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected cut
    let C := placedGridCore (wideNativeGridScale T enlargement) coarse
    B.lower j = C.lower j ∧ B.upper j = C.upper j := by
  intro B C
  constructor <;>
    simp only [B, C, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
      placedGridCore, hLabel, wideNativeFineLabel, wideNativeGridWing, wideNativeGridScale, gridPitch,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] <;> ring









end ContinuousRectangleTilings

end

/-! Upgrade literal native cuts to the late atlas fatness from the physical margins. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

/-- A node containing the actual physical footprint inherits its literal
wall contacts. Any other endpoint remains fat by the physical clearance
minus the actual enlargement, with no new phase requirement. -/
theorem coarseAtlasCuts_strengthen_of_raw_growth
    (B F R : HalfOpenLatticeBox 3) (phase : Site 3)
    (mesh oldFat fat : ℕ) (growth : ℤ) (hFat : 0 < fat)
    (hFR : F.IsNestedIn R) (hRB : R.IsNestedIn B)
    (hWidth : ∀ j, (fat : ℤ) ≤ R.upper j - R.lower j)
    (hGrowth : ∀ j, F.lower j - R.lower j ≤ growth ∧ R.upper j - F.upper j ≤ growth)
    (hRaw : ∀ j, (F.lower j = B.lower j ∨ growth + (fat : ℤ) ≤ F.lower j - B.lower j) ∧
      (F.upper j = B.upper j ∨ growth + (fat : ℤ) ≤ B.upper j - F.upper j))
    (hCut : ∀ j, IsCoarseAtlasCut B phase mesh oldFat j (R.lower j) ∧
      IsCoarseAtlasCut B phase mesh oldFat j (R.upper j)) :
    ∀ j, IsCoarseAtlasCut B phase mesh fat j (R.lower j) ∧
      IsCoarseAtlasCut B phase mesh fat j (R.upper j) := by
  intro j
  have hPos := Int.natCast_pos.mpr hFat
  have hR := hRB j
  have hF := hFR j
  have hW := hWidth j
  have hg := hGrowth j
  have hl : R.lower j = B.lower j ∨ B.lower j + (fat : ℤ) ≤ R.lower j := by
    rcases (hRaw j).1 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hu : R.upper j = B.upper j ∨ R.upper j + (fat : ℤ) ≤ B.upper j := by
    rcases (hRaw j).2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  constructor
  · rcases hl with h | h
    · exact Or.inl h
    · rcases (hCut j).1 with hwall | hwall | hphase
      · exact Or.inl hwall
      · omega
      · exact Or.inr (Or.inr ⟨hphase.1, h, by omega⟩)
  · rcases hu with h | h
    · exact Or.inr (Or.inl h)
    · rcases (hCut j).2 with hwall | hwall | hphase
      · omega
      · exact Or.inr (Or.inl hwall)
      · exact Or.inr (Or.inr ⟨hphase.1, by omega, h⟩)



end ContinuousRectangleTilings

end

/-! Read the coarse atlas cuts from the same rounded native nodes selected for positivity. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.NativeOwnerReceiver

theorem atlas_readback {Q : Finset (Box 3)} {M a K gap height T mesh outerDepth : ℕ}
    {anchor : Site 3} {side : Fin 3 → Bool} {guard : HalfOpenLatticeBox 3}
    (N : NativeOwnerReceiver Q M a K gap height T mesh outerDepth anchor side guard)
    (B : HalfOpenLatticeBox 3) (fat : ℕ) (hFat : 0 < fat)
    (hGuard : guard.IsNestedIn B)
    (hCuts : ∀ j, IsCoarseAtlasCut B 0 mesh fat j (guard.lower j) ∧
      IsCoarseAtlasCut B 0 mesh fat j (guard.upper j))
    (hAway : ∀ j, if side j then B.lower j + (fat : ℤ) ≤ guard.lower j
      else guard.upper j + (fat : ℤ) ≤ B.upper j)
    (hWall : ∀ j, (if side j then guard.upper j = B.upper j else guard.lower j = B.lower j) →
      openCornerAmbientLo anchor side guard j = 0)
    (hTangent : ∀ j ≠ (2 : Fin 3), (fat : ℤ) ≤ N.hi j)
    (hNormal : if side 2 then (fat : ℤ) ≤ N.cut - N.box.lower 2 else (fat : ℤ) ≤ N.box.upper 2 - N.cut) :
    N.box.IsNestedIn B ∧
    (∀ j, (fat : ℤ) ≤ N.box.upper j - N.box.lower j) ∧
    (∀ j, IsCoarseAtlasCut B 0 mesh fat j (N.box.lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j (N.box.upper j)) ∧
    (if N.site.side then B.lower N.site.axis + (fat : ℤ) ≤ N.box.lower N.site.axis
      else N.box.upper N.site.axis + (fat : ℤ) ≤ B.upper N.site.axis) := by
  have hWidth (j : Fin 3) : (fat : ℤ) ≤ N.box.upper j - N.box.lower j := by
    by_cases hj : j = 2
    · subst j
      obtain ⟨hLo, hHi⟩ := N.cut_inside
      change N.box.lower 2 < N.cut at hLo
      change N.cut < N.box.upper 2 at hHi
      cases hs : side 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hNormal <;> omega
    · have hl := N.lo_nonpos j
      have hh := hTangent j hj
      have hw : N.box.upper j - N.box.lower j = N.hi j - N.lo j :=
        openCornerBox_width anchor side N.lo N.hi j
      omega
  have hWidth' (j : Fin 3) : (fat : ℤ) ≤ N.hi j - N.lo j :=
    (openCornerBox_width anchor side N.lo N.hi j) ▸ hWidth j
  have hInside : N.box.IsNestedIn B := fun j =>
    ⟨(hGuard j).1.trans (N.nested j).1, (N.nested j).2.1, (N.nested j).2.2.trans (hGuard j).2.2⟩
  refine ⟨hInside, hWidth,
    nativeInnerEnclosure_atlasCuts_zero B guard anchor side N.lo N.hi mesh fat hFat hGuard hCuts hAway hWall
      N.lo_nonpos hWidth' N.high_grid N.low_grid N.nested, ?_⟩
  rw [N.axis_eq, N.side_eq]
  have h := hAway 2
  have hn := N.nested 2
  change guard.lower 2 ≤ N.box.lower 2 ∧ N.box.lower 2 ≤ N.box.upper 2 ∧ N.box.upper 2 ≤ guard.upper 2 at hn
  cases hs : side 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega

end ContinuousRectangleTilings.NativeOwnerReceiver

/-! Late atlas clearance is paid by the actual raw physical spacing. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings.NativeOwnerReceiver

/-- The original fixed-aperture selection keeps its fine scale.
After the late atlas fatness is known, the literal physical wall
margins of the raw rectangle upgrade the same selected guard and
receiver cuts to that late fatness. -/
theorem atlas_from_physical_wallMargins
    {Q : Finset (Box 3)} {M a K gap height T mesh outerDepth : ℕ}
    {anchor : Site 3} {side : Fin 3 → Bool} {guard : HalfOpenLatticeBox 3}
    (N : NativeOwnerReceiver Q M a K gap height T mesh outerDepth anchor side guard)
    (B raw : HalfOpenLatticeBox 3) (early late : ℕ) (growth : ℤ)
    (hEarly : 0 < early) (hLate : 0 < late) (hRaw : raw.IsNestedIn guard) (hGuard : guard.IsNestedIn B)
    (hEarlyCut : ∀ j, IsCoarseAtlasCut B 0 mesh early j (guard.lower j) ∧
      IsCoarseAtlasCut B 0 mesh early j (guard.upper j))
    (hEarlyAway : ∀ j, if side j then B.lower j + (early : ℤ) ≤ guard.lower j
      else guard.upper j + (early : ℤ) ≤ B.upper j)
    (hCopy : ∀ j, (if side j then guard.upper j = B.upper j else guard.lower j = B.lower j) →
      openCornerAmbientLo anchor side guard j = 0)
    (hGrowth : ∀ j, raw.lower j - guard.lower j ≤ growth ∧ guard.upper j - raw.upper j ≤ growth)
    (hWall : ∀ j, (raw.lower j = B.lower j ∨ growth + (late : ℤ) ≤ raw.lower j - B.lower j) ∧
      (raw.upper j = B.upper j ∨ growth + (late : ℤ) ≤ B.upper j - raw.upper j))
    (hTang : ∀ j ≠ (2 : Fin 3), (late : ℤ) ≤ N.hi j)
    (hNormal : if side 2 then (late : ℤ) ≤ N.cut - N.box.lower 2 else (late : ℤ) ≤ N.box.upper 2 - N.cut) :
    (∀ j, if side j then B.lower j + (late : ℤ) ≤ guard.lower j
      else guard.upper j + (late : ℤ) ≤ B.upper j) ∧
    N.box.IsNestedIn B ∧
    (∀ j, N.box.lower j < N.box.upper j) ∧
    (∀ j, IsCoarseAtlasCut B 0 mesh late j (N.box.lower j) ∧ IsCoarseAtlasCut B 0 mesh late j (N.box.upper j)) ∧
    ProjectedRodExterior.NonspanningTwo B N.box := by
  have hP : (0 : ℤ) < late := Int.ofNat_lt.mpr hLate
  have hEarly' : (0 : ℤ) < early := Int.ofNat_lt.mpr hEarly
  have hAway (j : Fin 3) : if side j then B.lower j + (late : ℤ) ≤ guard.lower j
      else guard.upper j + (late : ℤ) ≤ B.upper j := by
    have ha := hEarlyAway j
    have hr := hRaw j
    have hg := hGrowth j
    have hw := hWall j
    cases hs : side j
    · simp only [hs, Bool.false_eq_true, if_false] at ha ⊢
      rcases hw.2 with h | h <;> omega
    · simp only [hs, if_true] at ha ⊢
      rcases hw.1 with h | h <;> omega
  have hWidth (j : Fin 3) : (late : ℤ) ≤ N.box.upper j - N.box.lower j := by
    by_cases h : j = 2
    · subst j
      have hh := N.cut_inside
      change N.box.lower 2 < N.cut ∧ N.cut < N.box.upper 2 at hh
      cases hs : side 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hNormal <;> omega
    · rw [show N.box.upper j - N.box.lower j = N.hi j - N.lo j from openCornerBox_width anchor side N.lo N.hi j]
      have hh := hTang j h
      have hl := N.lo_nonpos j
      omega
  have hGwidth (j : Fin 3) : (late : ℤ) ≤ guard.upper j - guard.lower j := by
    have hw := hWidth j
    have h := N.nested j
    change guard.lower j ≤ N.box.lower j ∧ N.box.lower j ≤ N.box.upper j ∧ N.box.upper j ≤ guard.upper j at h
    omega
  have hCuts := coarseAtlasCuts_strengthen_of_raw_growth B raw guard 0 mesh early late growth
    hLate hRaw hGuard hGwidth hGrowth hWall hEarlyCut
  obtain ⟨hRB, hWidths, hRCuts, _⟩ := N.atlas_readback B late hLate hGuard hCuts hAway hCopy hTang hNormal
  have hSide (j : Fin 3) : B.lower j < N.box.lower j ∨ N.box.upper j < B.upper j := by
    have ha := hAway j
    have hn := N.nested j
    change guard.lower j ≤ N.box.lower j ∧ N.box.lower j ≤ N.box.upper j ∧ N.box.upper j ≤ guard.upper j at hn
    cases hs : side j
    · simp only [hs, Bool.false_eq_true, if_false] at ha
      exact Or.inr (by omega)
    · simp only [hs, if_true] at ha
      exact Or.inl (by omega)
  exact ⟨hAway, hRB, fun j => by have h := hWidths j; omega, hRCuts,
    ⟨0, 1, by decide, hSide 0, hSide 1⟩⟩

end ContinuousRectangleTilings.NativeOwnerReceiver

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
theorem exists_uniformShoulderedJointWallRealizedEvent_sourceCountsFirst_four_p2mProof_a2a3bcb3722f {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : jointWallStatement P movie true := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedSelectedWallRealizedEvent_sourceCountsFirst_four hP movie
  obtain ⟨Dn, _, selectNative⟩ := (hP.deleteAxisPalette movie).exists_jointNativeOwnerReceivers_withStartingNear_three
  refine ⟨max Dq Dn, hDq.trans_le (le_max_left _ _), fun M hM hD floor => ?_⟩
  have hMQ : ∀ R ∈ deleteAxisPalette P movie, ∀ j, (R j : ℕ) ∣ (M : ℕ) := by
    intro R hR j
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hR
    exact hM V hV (movie.succAbove j)
  obtain ⟨nativeMinimum, periodicFat, _, selectNative⟩ := selectNative M hMQ ((le_max_right _ _).trans hD)
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM ((le_max_left _ _).trans hD) floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve guard hg
  refine ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq, c, d, period, hCD, hc, hd, hMP, hPeriod,
    fun reserve hR hr scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase,
    KH, nativeFat, nativeClear, hNativeFat, hNativeClear, solve⟩ := solve reserve hR hr (max scaleFloor nativeMinimum)
  obtain ⟨K, receiverAperture, receiverClear, hRAp, hRClear, selectNative⟩ := selectNative scale
    ((le_max_right _ _).trans hScaleFloor) hMPhase
  refine ⟨scale, hScale, (le_max_left _ _).trans hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear,
    hNativeFat, hNativeClear, periodicFat, K, receiverAperture, receiverClear, hRAp, hRClear, fun baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPT, hMT, hOpening, hOpenFit, enlarge, solve⟩ := solve K baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening,
    hOpenFit, enlarge, fun maxPorts => ?_⟩
  obtain ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, solve⟩ := solve maxPorts
  refine ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, fun stationaryBound => ?_⟩
  obtain ⟨qFat, qClear, hQFat, hQClear, solve⟩ := solve stationaryBound
  refine ⟨qFat, qClear, hQFat, hQClear, ?_⟩
  intro packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgRec hdRec hgN hgR hDep
  let bound := sourceBound nativeGap nativeDepth
  have solve := @solve packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep
  intro ι σ κ J _ _ _ ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hRawPhysical hGlobal
    held clipIndex clips side L stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
    S B start height top center len level Fbox f anchor lanes stationary T D A F carrier physical
    hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hCarrier hCarrierFit hStat hStatClear hPer hMargins
    hHeight hClear hClearStation hPhysicalPos guardBoxes enlargement outerDepth nodeAperture slack landingDepth margin growth coarse banned minSpan turnMargin extra cut
    own dir mesh wing travel required native hNodeAp hNodeFine hNodePad hMinSpan hTurnPos hNodeF hNodeSpan hBend hWindowLocal
    hCoarse hInj hBanned hRequiredMargin hRequiredChart hLandRec hLandMargin hMarginMesh hMarginReach hNear hReachGuard
    hStartMin hStartRoom hStartFoot hSlackCollar hSlackNative hGuardAp hGuardSlack hWingMin hWallFat hTurn hTurnCut hLandBudget
    hLateMargin hPhysicalGrowth hFG hGB hInitialCuts hInitialAway hCopy hGrowth
  have hSize (v : ↥S) (j : Fin 3) : (Fbox v.val).upper j - (Fbox v.val).lower j = (f v.val j : ℤ) := by
    have hi : v.val ∈ I :=
      ((mem_regularPhysicalMovieBandInventory I original movie kind sub v.val).mp v.property).1.1
    have h := ((hGeom v.val hi).nested (movie.succAbove j)).2.1
    exact (Int.toNat_of_nonneg (sub_nonneg.mpr h)).symm
  have hZeroNear (v : ↥S) (j : Fin 3) : openCornerAmbientLo (anchor v.val) (side v.val) (guardBoxes v) j = 0 →
      openCornerAmbientLo (anchor v.val) (side v.val) B j = 0 := by
    intro h
    rcases hNear v j with hh | hh
    · exact hh.2
    · have ht : (0 : ℤ) < nodeAperture := Int.ofNat_lt.mpr (by omega)
      have hm := Int.natCast_nonneg mesh
      change openCornerAmbientLo (anchor v.val) (side v.val) (guardBoxes v) j ≤ -(nodeAperture : ℤ) - mesh at hh
      omega
  obtain ⟨N, C, hRequired, hReach, hGrow, hLand, hReady, hFit, hOrdinary, hStarting, hCEq, hSame, hWidths,
    hNearSel, hOrdFit, hStartFit⟩ :=
    selectNative packetGap receiverDepth hgRec hdRec S level len start top (fun v => Fbox v.val)
      guardBoxes (fun v => f v.val) (fun v => L v.val) (fun v => side v.val) banned fineT pad minSpan turnMargin extra cut
      native coarse enlargement nodeAperture landingDepth outerDepth margin
      (fun j => max stationaryGuard (max periodicFat (need clear j))) slack
      hNodeAp hNodeFine hNodePad hMinSpan hTurnPos hNodeF hSize hNodeSpan hBend hWindowLocal
      hCoarse hInj hBanned hRequiredMargin hLandRec hLandMargin hMarginMesh hMarginReach
      (fun v j => (hNear v j).imp_left And.left) hReachGuard
      (fun i j => ⟨hStartMin i j, (le_max_left _ _).trans (le_max_right _ _)⟩) hStartRoom
  let R (v : ↥S) := (N v).box
  have hRawMargin (v : ↥S) (j : Fin 3) :
      ((Fbox v.val).lower j = B.lower j ∨ growth + (chartFat : ℤ) ≤ (Fbox v.val).lower j - B.lower j) ∧
      ((Fbox v.val).upper j = B.upper j ∨ growth + (chartFat : ℤ) ≤ B.upper j - (Fbox v.val).upper j) := by
    obtain ⟨⟨hp, _⟩, hk⟩ := (mem_regularPhysicalMovieBandInventory I original movie kind sub v.val).mp v.property
    have h := (hGeom v.val hp).boundary_gaps (movie.succAbove j)
    rw [(kind v.val).base_gap_of_not_run hk physicalMinimum physicalClearance j] at h
    exact ⟨h.1.imp_right hPhysicalGrowth.trans, h.2.imp_right hPhysicalGrowth.trans⟩
  have hLatePos : 0 < chartFat := hQFat.trans_le hfQ
  have hAtlas (v : ↥S) :
      (∀ j, if side v.val j then B.lower j + (chartFat : ℤ) ≤ (guardBoxes v).lower j
        else (guardBoxes v).upper j + (chartFat : ℤ) ≤ B.upper j) ∧
      (R v).IsNestedIn B ∧ (∀ j, (R v).lower j < (R v).upper j) ∧
      (∀ j, IsCoarseAtlasCut B 0 mesh chartFat j ((R v).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((R v).upper j)) ∧
      ProjectedRodExterior.NonspanningTwo B (R v) := by
    apply (N v).atlas_from_physical_wallMargins B (Fbox v.val) nodeAperture chartFat growth (by omega) hLatePos
      (hFG v) (hGB v) (hInitialCuts v) (hInitialAway v) (hCopy v) (hGrowth v) (hRawMargin v)
    · intro j hj
      have h := hReach v j
      have hh := hMarginReach v j hj
      have hb := Int.ofNat_le.mpr hLateMargin
      change (openCornerReach (f v.val) (L v.val) j : ℤ) + 1 ≤ (N v).hi j at h
      omega
    · have h : if side v.val 2 then (landingDepth : ℤ) ≤ (N v).cut - (R v).lower 2
          else (landingDepth : ℤ) ≤ (R v).upper 2 - (N v).cut := hLand v
      have hb := Int.ofNat_le.mpr (hLateMargin.trans hLandMargin)
      cases hs : side v.val 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> exact hb.trans h
  refine ⟨C, N, hFit, hGrow, hAtlas, ?_⟩
  let fine (t : Slot S level len start top) := (native t).far
  let arrivalSide (t : Slot S level len start top) := side (own t).val 2
  let plane (t : Slot S level len start top) := (N (own t)).cut
  intro W order q array hMesh hPairLayout hQSame
    localLayout layout remote room path tube lead late lateAt core input arena direct Q
    hCut hMeshFat hAmbient hSCut hStatIn hSP hSNonspan hGuard hSS hRS hArena hRHalo hSHalo
    hLength hTubeIn hLeadApart hLeadStat hLeadPair hSep hDepth hLabels hCoreWide hMeshPer hWidthR hFatR hCollarR
    hWindow hWideLength hRegularMesh hArrayGap hPackWidth hShoulderMesh hFarRoom hActual hInterior
  have hFoot (i : D) (j : Fin 3) : max aperture collarMargin ≤ (C i).footprintWidth j := by
    have h := congrArg (fun C : StartingColumnCollar => C.footprintWidth j) (hCEq i)
    change (C i).footprintWidth j = f (own i.val).val j at h
    exact h.symm ▸ hStartFoot i j
  have hSizeC (i : D) (j : Fin 3) :
      let w := (![ (C i).extensionWidth 0, (C i).collarWidth 0, (C i).collarWidth 1] : Fin 3 → ℕ) j
      max stationaryGuard (need clear j) ≤ w ∧ (M : ℕ) ∣ w ∧
        (C i).footprintWidth j + w + slack ≤ (C i).carrierWidth j := by
    have hf := congrArg (fun C : StartingColumnCollar => C.footprintWidth j) (hCEq i)
    have hl := congrArg (fun C : StartingColumnCollar => C.carrierWidth j) (hCEq i)
    change (C i).footprintWidth j = f (own i.val).val j at hf
    change (C i).carrierWidth j = L (own i.val).val j at hl
    rw [hf, hl]
    have h := hWidths i j
    exact ⟨max_le ((le_max_left _ _).trans h.1)
      ((le_max_right _ _).trans ((le_max_right _ _).trans h.1)), h.2⟩
  have hFitQ (t : Slot S level len start top) (j : Fin 3) (hj : j ≠ 2) :
      (R (own t)).lower j ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j ≤ (R (own t)).upper j := by
    simpa only [placedGridRoom, hQSame t j hj] using hFit t j hj
  have hFine (t : Slot S level len start top) (j : Fin 3) (hj : j ≠ 2) :
      fine t j = wideNativeFineLabel enlargement (q t j) := by
    rw [hQSame t j hj]
    exact (hCoarse t j hj).1
  have hTang (t : Slot S level len start top) (j : Fin 3) (hj : j ≠ 2) :
      let land := nativeLandingRoom (R (own t)) fineT wing (fine t) (arrivalSide t) (plane t)
      (R (own t)).lower j ≤ land.lower j ∧ land.upper j ≤ (R (own t)).upper j := by
    intro land
    obtain ⟨hl, hu⟩ := nativeLandingRoom_wideGrid_tangent (R (own t)) fineT enlargement (fine t) (q t)
      (arrivalSide t) (plane t) j hj (hFine t j hj)
    change land.lower j = (placedGridCore mesh (q t)).lower j at hl
    change land.upper j = (placedGridCore mesh (q t)).upper j at hu
    rw [hl, hu]
    have ht := hFitQ t j hj
    have hm := Int.natCast_nonneg mesh
    simp only [placedGridRoom, placedGridCore] at ht ⊢
    omega
  have hWeakLand (v : ↥S) :
      if side v.val 2 then ((max (nativeFat + 2 * reserve) minimum : ℕ) : ℤ) ≤ (N v).cut - (R v).lower 2
      else ((max (nativeFat + 2 * reserve) minimum : ℕ) : ℤ) ≤ (R v).upper 2 - (N v).cut := by
    have h : if side v.val 2 then (landingDepth : ℤ) ≤ (N v).cut - (R v).lower 2
        else (landingDepth : ℤ) ≤ (R v).upper 2 - (N v).cut := hLand v
    have hDepthFine : fineT ≤ landingDepth := (wideNativeGridScale_ge fineT enlargement).trans
      (hMarginMesh.trans hLandMargin)
    have hSmall : ((max (nativeFat + 2 * reserve) minimum : ℕ) : ℤ) ≤ landingDepth :=
      Int.ofNat_le.mpr (hWallFat.trans (hNodeFine.trans hDepthFine))
    cases hs : side v.val 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega
  have hStrongLand (t : Slot S level len start top) :
      ((scale * period + nativeGap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤
        (if arrivalSide t then plane t - (R (own t)).lower 2 else (R (own t)).upper 2 - plane t) := by
    have hh : ((scale * period + nativeGap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (landingDepth : ℤ) := by exact_mod_cast hLandBudget
    have h : if arrivalSide t then (landingDepth : ℤ) ≤ plane t - (R (own t)).lower 2
        else (landingDepth : ℤ) ≤ (R (own t)).upper 2 - plane t := hLand (own t)
    cases hs : arrivalSide t <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> exact hh.trans h
  exact solve ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hRawPhysical hGlobal
    held clipIndex clips side L stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
    hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hCarrier hCarrierFit hStat hStatClear hPer hMargins
    hHeight hClear hClearStation hPhysicalPos C guardBoxes enlargement W order q array banned minSpan turnMargin extra cut native hMesh hPairLayout
    outerDepth nodeAperture slack N hFoot hSame hSizeC hSlackCollar hSlackNative hGuardAp hGuardSlack hWingMin
    hOrdinary hStarting hOrdFit hStartFit hNearSel hZeroNear (fun v j => by
      have h : (openCornerReach (f v.val) (L v.val) j : ℤ) + 1 ≤ (N v).hi j := hReach v j
      exact (le_add_of_nonneg_right (by decide)).trans h) hCut
    hMeshFat hAmbient (fun v => (hAtlas v).2.2.2.1) hSCut hGB hStatIn (fun v => (hAtlas v).2.2.1) hSP
    (fun v => (hAtlas v).2.2.2.2) hSNonspan hGuard hSS hRS hArena hRHalo hSHalo
    hFitQ hLength hTubeIn hLeadApart hLeadStat hLeadPair hSep hDepth (fun v => (hRequired v).trans_lt hRequiredChart)
    hLabels hCoreWide hMeshPer hWidthR hFatR hCollarR (fun v => (hAtlas v).1) hTurnCut hCEq (hWallFat.trans hNodePad) hTurn
    (fun v j => ⟨hWallFat.trans (hNodeF v j).1, (Nat.add_le_add_left hWallFat _).trans (hNodeF v j).2⟩)
    (fun t => hWallFat.trans (hNodeSpan t))
    (by
      intro v x hx
      have h := (hReady v).1 x hx
      change if side v.val 2 then (N v).cut + 1 ≤ x 2 else x 2 + 1 < (N v).cut at h
      change if side v.val 2 then (N v).cut ≤ x 2 else x 2 < (N v).cut
      cases hs : side v.val 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega)
    (fun v t => (hReady v).2.2 t)
    (by
      intro v t
      exact (Int.ofNat_le.mpr (hWallFat.trans hNodeFine)).trans ((hReady v).2.1 t))
    hWeakLand hFine hTang hStrongLand hWindow hWideLength hRegularMesh hArrayGap hPackWidth hShoulderMesh hFarRoom hActual hInterior



end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedJointWallRealizedEvent_sourceCountsFirst_four_p2mProof_a2a3bcb3722f := @ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedJointWallRealizedEvent_sourceCountsFirst_four_p2mProof_a2a3bcb3722f
