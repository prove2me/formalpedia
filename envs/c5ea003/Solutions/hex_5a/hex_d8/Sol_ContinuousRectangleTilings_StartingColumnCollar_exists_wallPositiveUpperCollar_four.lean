-- Prove2me | solution 1 for ContinuousRectangleTilings.StartingColumnCollar.exists_wallPositiveUpperCollar_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:12:26.627534+00:00
-- url     : https://prove2.me/submissions/7a4da09f-e6c7-4deb-bca4-fc27c055e451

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_39.hex_e9.Def_RectangleTilingsStartingColumnCollarCore
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Theorems.hex_b0.hex_e4.Thm_ContinuousRectangleTilings_StartingColumnCollar_exists_wallProtectedFaceExports_four_with_x

/-!
# Positive pieces of the network prefix converter

The network and room cells use two periodic base sides. The exterior
uses a positive projected tiling through the whole periodic height.
All overlays preserve the literal prefix, tail, and export sets.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- One threshold works for all transport and unrestricted base axes.
The literal prefix height need only exceed the threshold. -/
theorem TwoAxisCondition.exists_networkPrefixPrism_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
      (i : Fin 4) (free : Fin 3) (B : HalfOpenLatticeBox 3) (start : ℤ) (front : ℕ),
      C ≤ front → (C : ℤ) ≤ B.upper free - B.lower free →
      (∀ j, B.lower j ≤ B.upper j) →
      (∀ j ≠ free, (M : ℤ) ∣ B.upper j - B.lower j) →
      FiniteRegionTiling P (extrudedRegion i start front B.finsetCells) := by
  classical
  have hLocal (s : Fin 4 × Fin 3) := hP.exists_twoAxisBandTiling_threshold
    (i := s.1) (j := s.1.succAbove s.2) (Fin.succAbove_ne _ _).symm
  choose cut hFill using hLocal
  let C := (Finset.univ.sup cut) + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro M hM i free B start front hFront hFree hB hPeriodic
  have hc : cut (i, free) ≤ C :=
    (Finset.le_sup (f := cut) (Finset.mem_univ (i, free))).trans (Nat.le_add_right _ _)
  rw [extrudedRegion_box]
  apply hFill (i, free) (extrudedBox i start front B)
  · simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.ofNat_le.mpr (hc.trans hFront)
  · simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
      (Int.ofNat_le.mpr hc).trans hFree
  · exact extrudedBox_ordered i start front B hB
  · intro R hR k hki hkj
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
    have hj : j ≠ free := fun h => hkj (congrArg i.succAbove h)
    rw [extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    exact (Int.natCast_dvd_natCast.mpr (hM R hR (i.succAbove j))).trans (hPeriodic j hj)

/-- The actual disjoint network and room cells tile positively below
the literal event, even if different cells use different periodic axes. -/
theorem TwoAxisCondition.exists_networkPrefixCells_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (M : ℕ) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
      (i : Fin 4) (cells : Finset ι) (B : ι → HalfOpenLatticeBox 3) (start : ℤ) (front : ℕ),
      C ≤ front → (cells : Set ι).PairwiseDisjoint (fun c => (B c).finsetCells) →
      (∀ c ∈ cells, ∀ j, (C : ℤ) ≤ (B c).upper j - (B c).lower j) →
      (∀ c ∈ cells, ∃ free : Fin 3, ∀ j ≠ free, (M : ℤ) ∣ (B c).upper j - (B c).lower j) →
      FiniteRegionTiling P (extrudedRegion i start front (cells.biUnion fun c => (B c).finsetCells)) := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixPrism_threshold_four
  refine ⟨C, hC, fun M hM i cells B start front hFront hDisj hWide hPeriod => ?_⟩
  rw [extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro c hc d hd hcd
    exact extrudedRegion_disjoint i start front (hDisj hc hd hcd)
  · intro c hc
    obtain ⟨free, hFree⟩ := hPeriod c hc
    exact hFill M hM i free (B c) start front hFront (hWide c hc free)
      (fun j => sub_nonneg.mp ((Int.natCast_nonneg C).trans (hWide c hc j))) hFree





















end ContinuousRectangleTilings

/-! Periodic base pieces of the actual lower part of a cohort converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedArray



namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)}











theorem exists_originalPrefix_threshold {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
      (U : Finset (Site 3)) (_cert : CohortCoreCover M C U) (i : Fin 4) (start : ℤ) (front : ℕ),
      C ≤ front → FiniteRegionTiling P (extrudedRegion i start front U) := by
  obtain ⟨C, hC, fill⟩ := hP.exists_networkPrefixCells_threshold_four
  refine ⟨C, hC, ?_⟩
  intro M hM U cert i start front hf
  rw [← cert.cover]
  exact fill M hM i Finset.univ cert.box start front hf
    (fun _ _ _ _ h => cert.disjoint h) (fun t _ => cert.fat t) (fun t _ => cert.periodic t)

end CohortCoreCover











end ContinuousRectangleTilings

end

/-! Restore selected parts of positively filled long physical wrappers. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem FiniteRegionTiling.biUnion_relative {d : ℕ} {P : Finset (Box d)} {ι : Type*}
    (I : Finset ι) (outer inner : ι → Finset (Site d))
    (hOuter : (I : Set ι).PairwiseDisjoint outer)
    (hSub : ∀ p ∈ I, inner p ⊆ outer p)
    (hTile : ∀ p ∈ I, FiniteRegionTiling P (outer p \ inner p)) :
    FiniteRegionTiling P (I.biUnion outer \ I.biUnion inner) := by
  have hExact : I.biUnion (fun p => outer p \ inner p) = I.biUnion outer \ I.biUnion inner := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨p, hp, hv, hn⟩
      refine ⟨⟨p, hp, hv⟩, ?_⟩
      rintro ⟨q, hq, hu⟩
      by_cases h : p = q
      · subst q
        exact hn hu
      · exact Finset.disjoint_left.mp (hOuter hp hq h) hv (hSub q hq hu)
    · rintro ⟨⟨p, hp, hv⟩, hn⟩
      exact ⟨p, hp, hv, fun h => hn ⟨p, hp, h⟩⟩
  rw [← hExact]
  exact FiniteRegionTiling.biUnion I _ (fun _ hp _ hq hn =>
    (hOuter hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset) hTile

namespace ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}





end ProjectedArray.PositiveArrayStage
end ContinuousRectangleTilings

end

/-! The positive literal starting-column collar, including its directly tiled corner. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray

private theorem upperExtrudedUnion (movie : Fin 4) (start : ℤ) (height : ℕ)
    (A B : Finset (Site 3)) :
    extrudedRegion movie start height (A ∪ B) =
      extrudedRegion movie start height A ∪ extrudedRegion movie start height B := by
  ext x
  simp only [Finset.mem_union, mem_extrudedRegion]
  tauto

/-- The two collar prisms and the periodic corner form one exact
positive upper patch with just the two protected outgoing streams.
The corner contributes no stream. -/
theorem exists_wallPositiveUpperCollar_four_p2mProof_3d7001123cdf {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (width : ℕ) (hWidth : 0 < width) (retile : PrimitiveWindowRetiler P M width) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ minimum : ℕ, ∃ radius : ℤ, 0 < minimum ∧ 0 < radius ∧
      ∀ (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3) (clearance margin : ℤ)
        (movie : Fin 4) (start : ℤ) (height : ℕ),
      0 ≤ clearance → C.original.carrier.IsNestedIn B → (∀ k, (C.face k).IsNestedIn B) →
      (∀ k, margin ≤ (C.footprintWidth (normal k) : ℤ)) →
      (∀ k, margin ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k) →
      (∀ k, 0 < C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k) →
      (∀ k, 2 * (clearance + radius + 1) + (M : ℤ) ≤ (C.extensionWidth k : ℤ)) →
      (∀ j ≠ (0 : Fin 3), 2 * (radius + 1) + (M : ℤ) ≤ (C.footprintWidth j : ℤ)) →
      (∀ j, (minimum : ℤ) ≤ C.corner.upper j - C.corner.lower j) →
      max minimum (2 * width + (M : ℕ)) ≤ height →
      let full := extrudedRegion movie start height (((C.face 0).finsetCells ∪ (C.face 1).finsetCells) ∪ C.corner.finsetCells)
      ∃ (ports : Finset (Site 4)) (S : LiteralMoviePorts M movie (start + (height : ℤ)) (width + M) 2 true ports),
        S.count = 2 ∧
        (∀ t j, j ≠ S.normal t → (width : ℤ) ≤ (S.box t).upper j - (S.box t).lower j) ∧
        (∀ t, ∃ k : Fin 2, S.normal t = movie.succAbove (normal k) ∧
          (S.box t).lower (S.normal t) = (C.face k).lower (normal k) ∧
          (S.box t).upper (S.normal t) = (C.face k).upper (normal k) ∧
          B.lower (normal k) + margin ≤ (S.box t).lower (S.normal t) ∧
          (S.box t).upper (S.normal t) + margin ≤ B.upper (normal k)) ∧
        (∀ t, (S.footprint t).SeparatedBy C.original.footprint clearance) ∧
        (Pairwise fun t u => (S.footprint t).SeparatedBy (S.footprint u) guard) ∧
        ports ⊆ full ∧ FiniteRegionTiling P (full \ ports) ∧
         finiteRegionCharge P ports = finiteRegionCharge P full ∧
         (∀ t, if C.reflected 0 then (S.footprint t).upper 0 + clearance ≤ C.original.footprint.lower 0
           else C.original.footprint.upper 0 + clearance ≤ (S.footprint t).lower 0) ∧
         (∀ t j, movie.succAbove j ≠ S.normal t →
           guard ≤ (S.box t).lower (movie.succAbove j) - B.lower j ∧
           guard ≤ B.upper j - (S.box t).upper (movie.succAbove j)) := by
  obtain ⟨minimum, hMin, fillCore⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨radius, hRad, fillFace⟩ := exists_wallProtectedFaceExports_four_with_x M width hWidth retile guard hGuard
  refine ⟨minimum, radius, hMin, hRad, ?_⟩
  intro C B clearance margin movie start height hClear hNest hFaceNest hNear hFar hPeriod hExt hFoot hCorner hHeight full
  obtain ⟨Q, hQ, hApart, hX, hInset⟩ := fillFace C B clearance margin movie start height hClear hNest hFaceNest hNear hFar
    hPeriod hExt hFoot ((le_max_right _ _).trans hHeight)
  let face (k : Fin 2) := extrudedRegion movie start height (C.face k).finsetCells
  let patch := extrudedRegion movie start height C.corner.finsetCells
  let ports := Finset.univ.biUnion fun k => (Q k).finsetCells
  have hFaceDisj : Pairwise fun k l => Disjoint (face k) (face l) :=
    fun _ _ h => extrudedRegion_disjoint movie start height (C.faces_disjoint h)
  have hSub (k : Fin 2) : (Q k).finsetCells ⊆ face k := (hQ k).2.2.2.2.2.2.2.1
  have hTile (k : Fin 2) : FiniteRegionTiling P (face k \ (Q k).finsetCells) := (hQ k).2.2.2.2.2.2.2.2.1
  have hFaces : FiniteRegionTiling P ((Finset.univ.biUnion face) \ ports) := by
    exact FiniteRegionTiling.biUnion_relative Finset.univ face (fun k => (Q k).finsetCells)
      (fun _ _ _ _ h => hFaceDisj h) (fun k _ => hSub k) (fun k _ => hTile k)
  have hFillCorner : FiniteRegionTiling P patch :=
    fillCore M hM _ (C.cornerCoreCover M minimum (fun k => (hPeriod k).2) hCorner)
      movie start height ((le_max_left _ _).trans hHeight)
  have hD (k : Fin 2) : Disjoint (face k) patch := by
    exact extrudedRegion_disjoint movie start height (C.face_corner_disjoint k)
  have hPatch : Disjoint (Finset.univ.biUnion face) patch := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨k, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp (hD k) hu hv
  have hAll : (Finset.univ.biUnion face) ∪ patch = full := by
    have hTwo : Finset.univ.biUnion face = face 0 ∪ face 1 := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨k, hk⟩
        fin_cases k
        · exact Or.inl hk
        · exact Or.inr hk
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    rw [hTwo]
    change (extrudedRegion movie start height (C.face 0).finsetCells ∪
      extrudedRegion movie start height (C.face 1).finsetCells) ∪
      extrudedRegion movie start height C.corner.finsetCells =
      extrudedRegion movie start height (((C.face 0).finsetCells ∪ (C.face 1).finsetCells) ∪ C.corner.finsetCells)
    exact ((upperExtrudedUnion movie start height _ _).trans
      (congrArg (fun p => p ∪ patch) (upperExtrudedUnion movie start height _ _))).symm
  have hPortSub : ports ⊆ Finset.univ.biUnion face := by
    intro u hu
    obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨k, hk, hSub k hu⟩
  have hPortFull : ports ⊆ full := hPortSub.trans (hAll ▸ Finset.subset_union_left)
  have hActual := hFaces.union hFillCorner (hPatch.mono_left Finset.sdiff_subset)
  have hExact : ((Finset.univ.biUnion face) \ ports) ∪ patch = full \ ports := by
    rw [← hAll]
    ext u
    have hn : u ∈ patch → u ∉ ports := fun hu hv => Finset.disjoint_left.mp hPatch (hPortSub hv) hu
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hExact] at hActual
  let S : LiteralMoviePorts M movie (start + (height : ℤ)) (width + M) 2 true ports :=
    { count := 2
      count_le := le_rfl
      box := Q
      normal := fun k => movie.succAbove (normal k)
      normal_ne := fun k => Fin.succAbove_ne _ _
      normal_pos := by
        intro k
        rw [(hQ k).1, (hQ k).2.1, ← sub_pos, C.face_normal_width]
        exact Int.natCast_pos.mpr (hPeriod k).1
      periodic := by
        intro k
        rw [(hQ k).1, (hQ k).2.1, C.face_normal_width]
        exact Int.natCast_dvd_natCast.mpr (hPeriod k).2
      transverse := by
        intro k j hj
        obtain ⟨hl, hu⟩ := (hQ k).2.2.2.1 j hj
        exact ⟨(Int.natCast_pos.mpr hWidth).trans_le hl, by simpa only [Nat.cast_add] using hu.le⟩
      on_face := fun k => (hQ k).2.2.1
      disjoint := fun k l h => (hFaceDisj h).mono (hSub k) (hSub l)
      cover := rfl }
  refine ⟨ports, S, rfl, fun k j hj => ((hQ k).2.2.2.1 j hj).1, ?_,
    fun k => (hQ k).2.2.2.2.2.2.1, hApart, hPortFull, hActual, ?_, hX, ?_⟩
  · intro k
    exact ⟨k, rfl, (hQ k).1, (hQ k).2.1, (hQ k).2.2.2.2.1, (hQ k).2.2.2.2.2.1⟩
  · have hCharge := finiteRegionCharge_sdiff_of_subset P full ports hPortFull
    rw [hActual.charge_eq_zero] at hCharge
    exact (sub_eq_zero.mp hCharge.symm).symm
  · intro k j hj
    exact hInset k j (fun h => hj (congrArg movie.succAbove h))

end ContinuousRectangleTilings.StartingColumnCollar

end

theorem solution : type_of% @ContinuousRectangleTilings.StartingColumnCollar.exists_wallPositiveUpperCollar_four_p2mProof_3d7001123cdf := @ContinuousRectangleTilings.StartingColumnCollar.exists_wallPositiveUpperCollar_four_p2mProof_3d7001123cdf
