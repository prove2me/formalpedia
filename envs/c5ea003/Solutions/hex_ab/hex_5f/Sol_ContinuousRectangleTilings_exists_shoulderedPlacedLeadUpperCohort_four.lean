-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_shoulderedPlacedLeadUpperCohort_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:06:51.044617+00:00
-- url     : https://prove2.me/submissions/edd41f5c-40ac-4517-baff-458ef11f0e3d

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_2f.hex_62.Def_RectangleTilingsRegularLeadCohortCore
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
import Definitions.hex_b2.hex_ea.Def_RectangleTilingsWallReserveCharts
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_63.hex_c7.Def_RectangleTilingsTrimmedCohortArrays
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_52.hex_f7.Def_RectangleTilingsNetworkPeriodNeutral
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Theorems.hex_08.hex_f2.Thm_ContinuousRectangleTilings_exists_wallProtectedAuxiliaryCover_of_shoulderedRegularLeadCohort_four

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







theorem ProtectedNetworkLayout.roomCore_subset_innerNetwork {V E : Type} [Fintype V] [Fintype E]
    {g : ℤ} (L : ProtectedNetworkLayout V E g) (v : V) :
    (L.roomCore v).finsetCells ⊆ L.innerNetwork := by
  rw [L.innerNetwork_eq_biUnion]
  exact fun _ h => Finset.mem_biUnion.mpr ⟨L.roomCoreSlot v, Finset.mem_univ _, h⟩



end ContinuousRectangleTilings

end

/-!
# The auxiliary palette for upper base bands

Every auxiliary bar has one original-period side. The other two sides
are picked independently from two coprime lengths. Its charge ideal is
the original-period rod ideal, and every coordinate projection is positive
on sufficiently large rectangles.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators













































theorem auxiliaryBarPalette_zeroCharge_iff (M c d : ℕ+) (hcd : Nat.Coprime c d)
    (U : Finset (Site 3)) :
    finiteRegionCharge (auxiliaryBarPalette M c d) U = 0 ↔
      finiteRegionCharge (ProjectedArray.periodPalette M) U = 0 := by
  simp only [finiteRegionCharge, ← map_sum, Ideal.Quotient.eq_zero_iff_mem,
    auxiliaryBarPalette_chargeIdeal M c d hcd]









open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages









end ContinuousRectangleTilings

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

theorem complement_periodCharge_zero (A : PhysicalCohortArrayPattern P M i input O scale gap front bound)
    {N : Finset (Site 3)} (hON : O.finsetCells ⊆ N)
    (hDisj : Disjoint input N) (hCharge : finiteRegionCharge (periodPalette M) N = 0) :
    finiteRegionCharge (periodPalette M) ((input ∪ N) \ A.region) = 0 := by
  apply networkOutput_complement_charge_zero M i A.array (hON.trans Finset.subset_union_right)
  · intro t j
    have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
    have h := A.clearance t j
    omega
  · rw [finiteRegionCharge_union _ _ _ hDisj, hCharge, add_zero]
    exact A.periodCharge

theorem complement_auxiliaryCharge_zero (A : PhysicalCohortArrayPattern P M i input O scale gap front bound)
    {N : Finset (Site 3)} {width : ℕ} (core : CohortCoreCover M width N)
    (c d : ℕ+) (hcd : Nat.Coprime c d) (hON : O.finsetCells ⊆ N) (hDisj : Disjoint input N) :
    finiteRegionCharge (auxiliaryBarPalette M c d) ((input ∪ N) \ A.region) = 0 :=
  (auxiliaryBarPalette_zeroCharge_iff M c d hcd _).mpr
    (A.complement_periodCharge_zero hON hDisj (core.periodTiling M).charge_eq_zero)

end PhysicalCohortArrayPattern







end ContinuousRectangleTilings.ProjectedArray

end

/-! Widen a fixed-aperture native exit onto an exact late regular mesh. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton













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

/-! A real coarse tube keeps the native and regular nodes separated. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton







theorem nativeWideLead_roomProfile (R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3) (reflected : Bool) :
    CorridorRoomProfile (nativeWideLeadTube R T coarse reflected false) (nativeWideLeadTube R T coarse reflected true)
      (placedGridRoom T coarse) (placedGridCore T coarse) 2 reflected := by
  constructor
  · cases reflected <;> simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]
  · intro j hj
    simp [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]











end ContinuousRectangleTilings

end

/-! Literal enclosure bounds of the prepared path and delivery rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton





theorem nativeLandingRoom_nested (R : HalfOpenLatticeBox 3)
    (T wing : ℕ) (p : Site 3) (side : Bool) (plane : ℤ)
    (hLo : R.lower 2 ≤ plane) (hHi : plane ≤ R.upper 2)
    (hTangent : ∀ j ≠ (2 : Fin 3), R.lower j ≤ (nativeLandingRoom R T wing p side plane).lower j ∧
      (nativeLandingRoom R T wing p side plane).upper j ≤ R.upper j) :
    (nativeLandingRoom R T wing p side plane).IsNestedIn R := by
  intro j
  by_cases hj : j = 2
  · subst j
    cases side <;> simp [nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hLo, hHi]
  · exact ⟨(hTangent j hj).1, sub_nonneg.mp (by
      rw [nativeLandingRoom_tangent_width _ _ _ _ _ _ j hj]
      positivity), (hTangent j hj).2⟩





end ContinuousRectangleTilings

end

/-! The exact lower-core and upper-charge ledger of a regular lead cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



/-- The same actual upper complement can be expressed either by the
auxiliary receiver split or by the physical cohort and its fixed row. -/
theorem regularLeadCohort_active_eq {κ : Type} [Fintype κ]
    (input path : κ → Finset (Site 3)) (late arrays : Finset (Site 3))
    (hArray : arrays ⊆ late) (hDis : ∀ i, Disjoint (input i ∪ path i) late) :
    ((late \ arrays) ∪ Finset.univ.biUnion (fun i => input i ∪ path i)) =
      ((Finset.univ.biUnion input ∪ (Finset.univ.biUnion path ∪ late)) \ arrays) := by
  classical
  have hRead : Finset.univ.biUnion (fun i => input i ∪ path i) =
      Finset.univ.biUnion input ∪ Finset.univ.biUnion path := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, h | h⟩
      · exact Or.inl ⟨i, h⟩
      · exact Or.inr ⟨i, h⟩
    · rintro (⟨i, h⟩ | ⟨i, h⟩)
      · exact ⟨i, Or.inl h⟩
      · exact ⟨i, Or.inr h⟩
  ext x
  have hm (i : κ) (hi : x ∈ input i ∪ path i) : x ∉ arrays :=
    fun h => Finset.disjoint_left.mp (hDis i) hi (hArray h)
  simp only [← Finset.union_assoc, ← hRead, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨hl, ha⟩ | ⟨i, hi⟩)
    · exact ⟨Or.inr hl, ha⟩
    · exact ⟨Or.inl ⟨i, hi⟩, hm i (Finset.mem_union.mpr hi)⟩
  · rintro ⟨(⟨i, hi⟩ | hl), ha⟩
    · exact Or.inr ⟨i, hi⟩
    · exact Or.inl ⟨hl, ha⟩

/-- The actual array inventory cancels the upper auxiliary charge
in the physical receiver split. No new arithmetic certificate for the
network is needed after the lower periodic cover has been produced. -/
theorem ProjectedArray.PhysicalCohortArrayPattern.regularLeadActive_charge_zero
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {κ : Type} [Fintype κ]
    (input path : κ → Finset (Site 3)) (late : Finset (Site 3))
    {O : HalfOpenLatticeBox 3} {scale gap front bound width : ℕ}
    (A : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) O scale gap front bound)
    (C : CohortCoreCover M width (Finset.univ.biUnion path ∪ late))
    (c d : ℕ+) (hcd : Nat.Coprime c d) (hO : O.finsetCells ⊆ late)
    (hCore : Disjoint (Finset.univ.biUnion input) (Finset.univ.biUnion path ∪ late))
    (hDis : ∀ i, Disjoint (input i ∪ path i) late) :
    finiteRegionCharge (auxiliaryBarPalette M c d)
      ((late \ A.region) ∪ Finset.univ.biUnion (fun i => input i ∪ path i)) = 0 := by
  rw [regularLeadCohort_active_eq input path late A.region (A.region_subset_room.trans hO) hDis]
  exact A.complement_auxiliaryCharge_zero C c d hcd (hO.trans Finset.subset_union_right) hCore

end ContinuousRectangleTilings

end

/-! Actual late regular cells and native lead cores keep their early wall reserve. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve RectilinearNetworkSkeleton

theorem nativeWideLeadCore_inset
    (A R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3) (side : Bool) (reserve : ℤ)
    (hT : reserve < (T : ℤ)) (hR : R.IsNestedIn A)
    (hRoom : ∀ j, A.lower j + reserve < (placedGridRoom T coarse).lower j ∧
      (placedGridRoom T coarse).upper j < A.upper j - reserve)
    (hTang : ∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom T coarse).lower j ∧
      (placedGridRoom T coarse).upper j ≤ R.upper j)
    (hRWidth : reserve < R.upper 2 - R.lower 2)
    (hDepth : (nativeWideLeadEnds R T coarse side).1 ≤ (nativeWideLeadEnds R T coarse side).2) :
    let C := nativeWideLeadTube R T coarse side true
    ∀ j, A.lower j + reserve < C.lower j ∧ C.lower j ≤ C.upper j ∧ C.upper j < A.upper j - reserve := by
  intro C j
  have ht := Int.natCast_nonneg T
  by_cases hj : j = (2 : Fin 3)
  · subst j
    have h := hRoom 2
    have hR2 := hR 2
    have hOrder : (placedGridRoom T coarse).lower 2 ≤ (placedGridRoom T coarse).upper 2 := by
      change coarse 2 * gridPitch T ≤ coarse 2 * gridPitch T + 3 * (T : ℤ)
      omega
    cases hs : side <;>
      simp [C, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, hs] at hDepth ⊢ <;> omega
  · have he := hR j
    have hf := hTang j hj
    simp [C, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore,
      placedGridRoom] at hf ⊢
    omega





end ContinuousRectangleTilings

end

/-! The chosen physical array and literal cohort produce the wall-protected H cap. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem exists_shoulderedActualCohortAuxiliaryCap_four {P : Finset (Box 4)} (movie : Fin 4)
    (M c d : ℕ+) (width : ℕ) (hWide : 0 < width) (hc : width ≤ c) (hd : width ≤ d) (hcd : Nat.Coprime c d)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ)),
      (M : ℕ) ∣ (period : ℕ) → D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount nativeCount : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ W : ℕ, (period : ℕ) ≤ W → (period : ℕ) ∣ W →
      ∀ {κ V E : Type} [Fintype κ] [Fintype V] [Fintype E] {g : ℤ}
        (B : HalfOpenLatticeBox 3) (L : ProtectedNetworkLayout V E g) (root cap : V)
        (outer lead : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3)
        (side : κ → Bool) (into : κ → V)
        (input path : κ → Finset (Site 3)) (R landing : κ → HalfOpenLatticeBox 3)
        (_C : ∀ i, NativeAuxiliaryBranch (nativeFat + 2 * reserve) (input i) (path i) (landing i))
        (front clearance coreWidth : ℕ)
        (X : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) (L.roomCore cap)
          a clearance front arrayCount),
      let region := L.innerNetwork ∪ Finset.univ.biUnion fun i => (lead i).finsetCells
      let core := Finset.univ.biUnion path ∪ region
      let out := L.roomCore cap
      let paddingGap := max clearance (regularClear + 2 * reserve + 2 * (period : ℕ) + 1)
      let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
      let floor := nativeFat + regularFat + depth + span + 10 * reserve + 3
      let keep := max floor (footprintPackingWidth (M : ℕ) a paddingGap arrayCount)
      let count := 2 * (N + 11 * nativeCount) + 2
      (∀ j, B.lower j + 2 * (reserve : ℤ) < B.upper j) →
      L.arena ⊆ (⟨fun j => B.lower j + (reserve : ℤ) + 1,
        fun j => B.upper j - (reserve : ℤ) - 1⟩ : HalfOpenLatticeBox 3).finsetCells →
      (∀ i j, B.lower j + (reserve : ℤ) < (lead i).lower j ∧ (lead i).lower j ≤ (lead i).upper j ∧
        (lead i).upper j < B.upper j - (reserve : ℤ)) →
      (regularFat : ℤ) + 2 * (reserve : ℤ) ≤ g →
      (∀ v, Relation.ReflTransGen L.roomAdjacent root v) →
      (∀ i, StraightCorridorShell (outer i) (lead i) (axis i) g) →
      (∀ i, CorridorRoomProfile (outer i) (lead i) (L.room (into i)) (L.roomCore (into i)) (axis i) (side i)) →
      (∀ i, annularArmIndex (axis i) (side i) ∈ L.arms (into i)) →
      (∀ i, Disjoint L.innerNetwork (lead i).finsetCells) →
      (Pairwise fun i j => Disjoint (lead i).finsetCells (lead j).finsetCells) →
      7 * Fintype.card V + Fintype.card E + Fintype.card κ ≤ N → Fintype.card κ ≤ nativeCount →
      (∀ i, Disjoint (input i) (path i)) → (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) → (∀ i, Disjoint region (R i).finsetCells) →
      (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, (landing i).IsNestedIn (R i)) →
      (∀ i, if side i then (landing i).lower (axis i) = (R i).lower (axis i)
        else (landing i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (landing i).upper (axis i) - (landing i).lower (axis i)) →
      (∀ i j, j ≠ axis i → (projectedOutletWindowWidth period a K gap : ℤ) + 2 * (reserve : ℤ) ≤
        (landing i).upper j - (landing i).lower j) →
      (∀ i, (depth : ℤ) + 2 * (reserve : ℤ) ≤ (lead i).upper (axis i) - (lead i).lower (axis i)) →
      (∀ i j, j ≠ axis i → (lead i).lower j = (landing i).lower j ∧ (lead i).upper j = (landing i).upper j) →
      (∀ i, if side i then (lead i).upper (axis i) = (R i).lower (axis i)
        else (lead i).lower (axis i) = (R i).upper (axis i)) →
      CohortCoreCover M coreWidth core → Disjoint (Finset.univ.biUnion input) core →
      (∀ i v, EarlyWallReserve.EligibleBox B ((_C i).chart.cell v) reserve) →
      (∀ i v, EarlyWallReserve.EligibleBox B ((_C i).inputChart.box v) reserve) →
      (∀ i, EarlyWallReserve.EligibleBox B (R i) reserve ∧ EarlyWallReserve.EligibleBox B (landing i) reserve) →
      Finset.univ.biUnion input ∪ core ⊆ B.finsetCells →
      (∀ j, (capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (W - (period : ℕ))) : ℤ)
        ≤ out.upper j - out.lower j) →
      ∃ Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) out a paddingGap front arrayCount,
      let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) a
      let collars (p : Fin Y.count) := paletteHalo (atom p) W
      let holes := Finset.univ.biUnion fun p => (collars p).finsetCells
      ∃ H : AuxiliaryBasePrimitiveCover M width bound ((Finset.univ.biUnion input ∪ core) \ holes),
        (∀ p, (collars p).IsNestedIn out) ∧
        (Pairwise fun p q => Disjoint (collars p).finsetCells (collars q).finsetCells) ∧
        (∀ p, (H.box p).NormalWallMargins B (H.normal p) reserve ∧
          (H.box p).NormalContactWidth B (H.normal p) reserve) := by
  classical
  obtain ⟨D, hD, solve⟩ := exists_wallProtectedAuxiliaryCover_of_shoulderedRegularLeadCohort_four movie M c d width hWide hc hd hcd hM
  refine ⟨D, hD, fun period hPeriod hMP hD' reserve hr => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hPeriod hMP hD' reserve hr
  refine ⟨minimum, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hFat, hClear, solve⟩ := solve a ha hPhase
  refine ⟨K, nativeFat, nativeClear, hFat, hClear, fun N arrayCount nativeCount => ?_⟩
  obtain ⟨regularFat, regularClear, hRFat, hRClear, solve⟩ := solve N arrayCount nativeCount
  refine ⟨regularFat, regularClear, hRFat, hRClear, fun gap depth hGap hGap' hDepth => ?_⟩
  obtain ⟨bound, solve⟩ := solve gap depth hGap hGap' hDepth
  refine ⟨bound, ?_⟩
  intro W hW hWP κ V E _ _ _ g B L root cap outer lead axis side into input path R landing C front clearance coreWidth X
    region core out paddingGap span floor keep count hRoom hArena hLeadIn hFatL hConn hShell hProfiles hArms hLead hLeadPair
    hN hN' hLocal hPair hInside hDisj hPos hNest hFace hLD hLW hDepth' hTang hMouth hCore hCoreDis hCCut hFCut hRSCut hSub hSize
  have hR (i : κ) : Disjoint (input i ∪ path i) region := (hDisj i).symm.mono_left (hInside i)
  have hCap : out.finsetCells ⊆ region := (L.roomCore_subset_innerNetwork cap).trans Finset.subset_union_left
  have hRegionUnion : region ∪ Finset.univ.biUnion (fun i => input i ∪ path i) = Finset.univ.biUnion input ∪ core := by
    simpa only [Finset.sdiff_empty] using
      (regularLeadCohort_active_eq input path region ∅ (Finset.empty_subset _) hR)
  obtain ⟨Y, H, hNestH, hPairH, hWall⟩ := solve W hW hWP B L root outer lead axis side into cap
    input path (fun i => (C i).chart) (fun i => (C i).first) (fun i => (C i).last)
    (fun i => (C i).inputChart) R landing front clearance X
    hRoom hArena hLeadIn hFatL hConn hShell hProfiles hArms hLead hLeadPair hN hN'
    (fun i => (C i).count_le) hLocal hPair hInside hDisj hPos
    (fun i => ⟨(C i).last_eq.symm ▸ hNest i, (C i).last_eq.symm ▸ fun j => ⟨le_rfl, (hNest i j).2.1, le_rfl⟩⟩)
    hFace hLD (fun i j hj => by
      simpa only [projectedOutletWindowWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hLW i j hj)
    hDepth' (fun i j hj => ⟨(hTang i j hj).1.le, (hTang i j hj).2.ge⟩)
    (fun i j hj => ⟨(hTang i j hj).1 ▸ (hNest i j).1, (hTang i j hj).2 ▸ (hNest i j).2.2⟩)
    hMouth hCCut hFCut hRSCut hSize (hRegionUnion ▸ hSub)
    (fun Y => Y.regularLeadActive_charge_zero input path region hCore c d hcd hCap hCoreDis hR)
  let holes := Finset.univ.biUnion (fun p : Fin Y.count => (paletteHalo (arrayFootprint movie (Y.array p) a) W).finsetCells)
  have hHoles : holes ⊆ region := Finset.biUnion_subset.mpr (fun p _ => (hNestH p).finsetCells_subset.trans hCap)
  have hActive := regularLeadCohort_active_eq input path region holes hHoles hR
  exact ⟨Y, H.castRegion hActive, hNestH, hPairH, hWall⟩

end ContinuousRectangleTilings

end

/-! The placed leads and chosen array give the wall-protected positive upper cover. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray RectilinearNetworkSkeleton

theorem exists_shoulderedPlacedLeadUpperCohort_four_p2mProof_88807d326ad2 {P : Finset (Box 4)} (movie : Fin 4)
    (M c d : ℕ+) (width : ℕ) (hWide : 0 < width) (hc : width ≤ c) (hd : width ≤ d) (hcd : Nat.Coprime c d)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ)),
      (M : ℕ) ∣ (period : ℕ) → D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount nativeCount : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ W : ℕ, (period : ℕ) ≤ W → (period : ℕ) ∣ W →
      ∀ {κ V E : Type} [Fintype κ] [Fintype V] [Fintype E]
        (T enlargement : ℕ),
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      ∀ (B : HalfOpenLatticeBox 3) (L : ProtectedNetworkLayout V E (mesh : ℤ)) (root cap : V)
        (R : κ → HalfOpenLatticeBox 3) (fine coarse : κ → Site 3) (side : κ → Bool) (plane : κ → ℤ)
        (into : κ → V) (input path : κ → Finset (Site 3))
        (front clearance coreWidth : ℕ)
        (X : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) (L.roomCore cap)
          a clearance front arrayCount),
      let landing (i : κ) := nativeLandingRoom (R i) T wing (fine i) (side i) (plane i)
      let _outer (i : κ) := nativeWideLeadTube (R i) mesh (coarse i) (side i) false
      let lead (i : κ) := nativeWideLeadTube (R i) mesh (coarse i) (side i) true
      let region := L.innerNetwork ∪ Finset.univ.biUnion fun i => (lead i).finsetCells
      let core := Finset.univ.biUnion path ∪ region
      let out := L.roomCore cap
      let paddingGap := max clearance (regularClear + 2 * reserve + 2 * (period : ℕ) + 1)
      let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
      let floor := nativeFat + regularFat + depth + span + 10 * reserve + 3
      let keep := max floor (footprintPackingWidth (M : ℕ) a paddingGap arrayCount)
      let count := 2 * (N + 11 * nativeCount) + 2
      ∀ (branch : ∀ i, NativeAuxiliaryBranch (nativeFat + 2 * reserve) (input i) (path i) (landing i)),
      (∀ j, B.lower j + 2 * (reserve : ℤ) < B.upper j) →
      L.arena ⊆ (⟨fun j => B.lower j + (reserve : ℤ) + 1,
        fun j => B.upper j - (reserve : ℤ) - 1⟩ : HalfOpenLatticeBox 3).finsetCells →
      (∀ i, (R i).IsNestedIn B) →
      (∀ i j, j ≠ (2 : Fin 3) → (R i).lower j ≤ (placedGridRoom mesh (coarse i)).lower j ∧
        (placedGridRoom mesh (coarse i)).upper j ≤ (R i).upper j) →
      (∀ i, (reserve : ℤ) < (R i).upper 2 - (R i).lower 2) →
      reserve < mesh →
      (∀ i, L.room (into i) = placedGridRoom mesh (coarse i) ∧
        L.roomCore (into i) = placedGridCore mesh (coarse i)) →
      (∀ i j, j ≠ (2 : Fin 3) → fine i j = wideNativeFineLabel enlargement (coarse i j)) →
      (∀ i, (R i).lower 2 ≤ plane i ∧ plane i ≤ (R i).upper 2) →
      (∀ i j, j ≠ (2 : Fin 3) → (R i).lower j ≤ (landing i).lower j ∧ (landing i).upper j ≤ (R i).upper j) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (if side i then plane i - (R i).lower 2 else (R i).upper 2 - plane i)) →
      (projectedOutletWindowWidth period a K gap : ℤ) + 2 * (reserve : ℤ) ≤ mesh →
      (∀ i, (max mesh (depth + 2 * reserve) : ℤ) ≤ (nativeWideLeadEnds (R i) mesh (coarse i) (side i)).2 -
        (nativeWideLeadEnds (R i) mesh (coarse i) (side i)).1) →
      regularFat + 2 * reserve ≤ mesh →
      (∀ v, Relation.ReflTransGen L.roomAdjacent root v) →
      (∀ i, annularArmIndex 2 (side i) ∈ L.arms (into i)) →
      (∀ i, Disjoint L.innerNetwork (lead i).finsetCells) →
      (Pairwise fun i j => Disjoint (lead i).finsetCells (lead j).finsetCells) →
      7 * Fintype.card V + Fintype.card E + Fintype.card κ ≤ N → Fintype.card κ ≤ nativeCount →
      (∀ i, Disjoint (input i) (path i)) → (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) → (∀ i, Disjoint region (R i).finsetCells) →
      (∀ i j, (R i).lower j < (R i).upper j) →
      CohortCoreCover M coreWidth core → Disjoint (Finset.univ.biUnion input) core →
      (∀ i v, EarlyWallReserve.EligibleBox B ((branch i).chart.cell v) reserve) →
      (∀ i v, EarlyWallReserve.EligibleBox B ((branch i).inputChart.box v) reserve) →
      (∀ i, EarlyWallReserve.EligibleBox B (R i) reserve) →
      Finset.univ.biUnion input ∪ core ⊆ B.finsetCells →
      (∀ j, (capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (W - (period : ℕ))) : ℤ)
        ≤ out.upper j - out.lower j) →
      ∃ Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) out a paddingGap front arrayCount,
      let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) a
      let collars (p : Fin Y.count) := paletteHalo (atom p) W
      let holes := Finset.univ.biUnion fun p => (collars p).finsetCells
      ∃ H : AuxiliaryBasePrimitiveCover M width bound ((Finset.univ.biUnion input ∪ core) \ holes),
        (∀ p, (collars p).IsNestedIn out) ∧
        (Pairwise fun p q => Disjoint (collars p).finsetCells (collars q).finsetCells) ∧
        (∀ p, (H.box p).NormalWallMargins B (H.normal p) reserve ∧
          (H.box p).NormalContactWidth B (H.normal p) reserve) := by
  obtain ⟨D, hD, solve⟩ := exists_shoulderedActualCohortAuxiliaryCap_four movie M c d width hWide hc hd hcd hM
  refine ⟨D, hD, fun period hPeriod hMP hDM reserve hr => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hPeriod hMP hDM reserve hr
  refine ⟨minimum, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hFat, hClear, solve⟩ := solve a ha hPhase
  refine ⟨K, nativeFat, nativeClear, hFat, hClear, fun N arrayCount nativeCount => ?_⟩
  obtain ⟨regularFat, regularClear, hrFat, hrClear, solve⟩ := solve N arrayCount nativeCount
  refine ⟨regularFat, regularClear, hrFat, hrClear, fun gap depth hG hRG hDepth => ?_⟩
  obtain ⟨bound, solve⟩ := solve gap depth hG hRG hDepth
  refine ⟨bound, ?_⟩
  intro W hW hWP κ V E _ _ _ T enlargement wing mesh B L root cap R fine coarse side plane into input path front clearance
    coreWidth X landing outer lead region core out paddingGap span floor keep count branch hReserveRoom hArena hRN hRoomTang hRWidth hMeshR hRoom hLabel hPlane hTang hLandDepth hWide hLength
    hRF hConnected hArms hDisj hPair hN hCount hNativeDisj hNativePair hInput hRegion hPos cover hCoreDisj hCCut hFCut hRCut hSub hSize
  have hDepthMesh := le_max_left (mesh : ℤ) ((depth : ℤ) + 2 * (reserve : ℤ))
  have hDepthLead := le_max_right (mesh : ℤ) ((depth : ℤ) + 2 * (reserve : ℤ))
  have hShell (i : κ) : StraightCorridorShell (outer i) (lead i) 2 (mesh : ℤ) :=
    nativeWideLead_shell (R i) mesh (coarse i) (side i) (hDepthMesh.trans (hLength i))
  have hProfile (i : κ) :
      CorridorRoomProfile (outer i) (lead i) (L.room (into i)) (L.roomCore (into i)) 2 (side i) := by
    rw [(hRoom i).1, (hRoom i).2]
    exact nativeWideLead_roomProfile (R i) mesh (coarse i) (side i)
  have hLateral (i : κ) (j : Fin 3) (hj : j ≠ 2) :
      (landing i).lower j = (placedGridCore mesh (coarse i)).lower j ∧
        (landing i).upper j = (placedGridCore mesh (coarse i)).upper j :=
    nativeLandingRoom_wideGrid_tangent (R i) T enlargement (fine i) (coarse i) (side i) (plane i) j hj (hLabel i j hj)
  have hLeadIn (i : κ) : ∀ j, B.lower j + (reserve : ℤ) < (lead i).lower j ∧
      (lead i).lower j ≤ (lead i).upper j ∧ (lead i).upper j < B.upper j - (reserve : ℤ) := by
    refine nativeWideLeadCore_inset B (R i) mesh (coarse i) (side i) reserve (Int.ofNat_lt.mpr hMeshR) (hRN i)
      ?_ (hRoomTang i) (hRWidth i) ?_
    · intro j
      have hSub : (L.room (into i)).finsetCells ⊆ L.arena := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨(Sum.inl (into i) : V ⊕ E), Finset.mem_univ _, hx⟩
      have hp (k : Fin 3) : (L.room (into i)).lower k < (L.room (into i)).upper k := by
        rw [(hRoom i).1]
        have he := Int.ofNat_lt.mpr (Nat.zero_le reserve |>.trans_lt hMeshR)
        change coarse i k * gridPitch mesh < coarse i k * gridPitch mesh + 3 * (mesh : ℤ)
        omega
      have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hp (hSub.trans hArena) j
      rw [(hRoom i).1] at h
      change B.lower j + (reserve : ℤ) + 1 ≤ (placedGridRoom mesh (coarse i)).lower j ∧
        (placedGridRoom mesh (coarse i)).upper j ≤ B.upper j - (reserve : ℤ) - 1 at h
      omega
    · have he := hDepthMesh.trans (hLength i)
      have hm := Int.natCast_nonneg mesh
      omega
  exact solve W hW hWP B L root cap outer lead (fun _ => 2) side into input path R landing branch front clearance coreWidth X
    hReserveRoom hArena hLeadIn (by exact_mod_cast hRF) hConnected hShell hProfile hArms hDisj hPair hN hCount
    hNativeDisj hNativePair hInput hRegion hPos
    (fun i => nativeLandingRoom_nested (R i) T wing (fine i) (side i) (plane i) (hPlane i).1 (hPlane i).2 (hTang i))
    (fun i => by cases hi : side i <;> simp [landing, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hi])
    (fun i => by
      have h := hLandDepth i
      cases hi : side i <;> simpa [landing, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hi] using h)
    (fun i j hj => by
      rw [(hLateral i j hj).1, (hLateral i j hj).2]
      simp only [placedGridCore]
      omega)
    (fun i => by
      have h := hDepthLead.trans (hLength i)
      simpa [lead, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Nat.cast_add, Nat.cast_mul] using h)
    (fun i j hj => by
      rw [(hLateral i j hj).1, (hLateral i j hj).2]
      simp [lead, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj])
    (fun i => by cases hi : side i <;> simp [lead, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, hi])
    cover hCoreDisj hCCut hFCut (fun i => ⟨hRCut i, (branch i).last_eq ▸ hCCut i (branch i).last⟩) hSub hSize

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_shoulderedPlacedLeadUpperCohort_four_p2mProof_88807d326ad2 := @ContinuousRectangleTilings.exists_shoulderedPlacedLeadUpperCohort_four_p2mProof_88807d326ad2
