-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_guardedNeutralRowTail_countFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:26:15.684587+00:00
-- url     : https://prove2.me/submissions/5f6f802c-5ab4-4442-885d-bbd4ca9b32ca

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
import Definitions.hex_50.hex_d0.Def_RectangleTilingsFlexibleCapCollarPrimitives
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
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
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Theorems.hex_a6.hex_83.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_guardedStationaryColumnExports_widthFirst_four
import Theorems.hex_b6.hex_d8.Thm_ContinuousRectangleTilings_exists_countedFixedTrackCore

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

/-! Positive collars with individual periodic widths on each face. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings.StationaryColumnCollar



end ContinuousRectangleTilings.StationaryColumnCollar

namespace ContinuousRectangleTilings.StationaryColumnCollar

open ProjectedArray



end ContinuousRectangleTilings.StationaryColumnCollar

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_flexibleCapCollarPrimitives_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (radius : ℤ) (hR : 0 ≤ radius) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3) (W space : ℤ)
      (movie : Fin 4) (start : ℤ) (height : ℕ),
      inner.IsNestedIn outer →
      (∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j, 2 * radius + (M : ℤ) < inner.upper j - inner.lower j) →
      (∀ j b, let a := annularGridInterval outer inner j (some b)
        a.2 - a.1 = 0 ∨ W ≤ a.2 - a.1 ∧ (M : ℤ) ∣ a.2 - a.1) →
      (∀ j, ∃ b : Bool, (j, b) ∈ StationaryColumnCollar.availableFaces outer inner) →
      0 ≤ space → space + 2 * radius + (M : ℤ) < W → (cutoff : ℤ) ≤ W →
      cutoff ≤ height →
      Nonempty (CapCollarPrimitives P M movie start height radius space outer inner) := by
  classical
  obtain ⟨cutoff, build⟩ := StationaryColumnCollar.exists_rawFlexibleCapCollar_four hP M hM radius hR
  refine ⟨cutoff, ?_⟩
  intro outer inner W space movie start height hNested hCut hInner hGap hAvail hSpace hW hWC hHeight
  obtain ⟨selected, labels, direct, _, hCount, hRaw, hDis, hDirectDis, hCover, hTile, hZero⟩ :=
    build outer inner W space movie start height hNested hCut hInner hGap hAvail hSpace hW hWC hHeight
  let faces := StationaryColumnCollar.availableFaces outer inner
  let index : Fin faces.card ≃ ↥faces := faces.equivFin.symm
  let patch (p : Fin faces.card) := StationaryColumnCollar.facePatch outer inner selected (index p).val
  let portBase := fun p => labels (index p)
  have hEq : (Finset.univ : Finset (Fin faces.card)).biUnion (fun p => (patch p).finsetCells) =
      (Finset.univ : Finset ↥faces).biUnion
        (fun f => (StationaryColumnCollar.facePatch outer inner selected f.val).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp⟩ => ⟨index p, hp⟩, fun ⟨f, hf⟩ => ⟨index.symm f, by simpa [patch] using hf⟩⟩
  exact ⟨{
    count := faces.card
    count_le := hCount
    box := patch
    normal := fun p => (index p).val.1
    side := fun p => (index p).val.2
    side_available := fun p => (index p).property
    normal_bounds := fun p => StationaryColumnCollar.facePatch_support outer inner selected (index p).val
    baseline := portBase
    normal_pos := fun p => (hRaw (index p)).1
    periodic := fun p => (hRaw (index p)).2.1
    baselines := fun p => (hRaw (index p)).2.2.1
    clear := fun p => (hRaw (index p)).2.2.2
    disjoint := fun _ _ h => hDis (fun he => h (index.injective he))
    direct := direct
    directDisjoint := hEq.symm ▸ hDirectDis
    cover := hEq.symm ▸ hCover
    positive := hTile
    charge := hZero }⟩

end ContinuousRectangleTilings

end

/-! Guarded row tails with an export bound fixed before the late track
clearance. All prescribed raw track cut coordinates are preserved. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StationaryColumnCollar
open scoped Classical

theorem TwoAxisCondition.exists_guardedNeutralRowTail_countFirst_four_p2mProof_d5ff66c35ba1 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minSide minHeight : ℕ, 0 < minSide ∧ 0 < minHeight ∧
    ∀ countBound bound : ℕ, ∃ portBound : ℕ,
    ∀ space : ℕ, ∃ gap room : ℕ,
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (F : ι → HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height : ℕ), I.card ≤ countBound → minHeight ≤ height →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ I, (F p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minSide : ℤ) ≤ (F p).upper j - (F p).lower j ∧ (F p).upper j - (F p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ I, ∀ j, B.lower j + (gap : ℤ) ≤ (F p).lower j ∧ (F p).upper j + (gap : ℤ) ≤ B.upper j) →
      ((I : Set ι).Pairwise fun p q => (F p).SeparatedBy (F q) (gap : ℤ)) →
      let free := B.finsetCells \ I.biUnion (fun p => (F p).finsetCells)
      finiteRegionCharge (periodPalette M) free = 0 →
      ∃ U : Finset (Site 4), ∃ S : LiteralMoviePorts M movie (start + (height : ℤ))
        (C + (M : ℕ)) portBound true U,
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, q ∈ I → (S.footprint p).SeparatedBy (F q) (space : ℤ)) ∧
        U ⊆ extrudedRegion movie start height free ∧
        FiniteRegionTiling P (extrudedRegion movie start height free \ U) := by
  obtain ⟨C, hC, hFloor, ports⟩ := hP.exists_guardedStationaryColumnExports_widthFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨ht, width, radius, hRadius, ports⟩ := ports guard hGuard
  obtain ⟨cutoff, collars⟩ := hP.exists_flexibleCapCollarPrimitives_four M hM radius hRadius.le
  let need := (2 * radius + (M : ℤ)).toNat + 1
  let minSide := max cutoff need
  let minHeight := max ht (max cutoff 1)
  have hNeed : 2 * radius + (M : ℤ) < need := by
    have hNonneg : 0 ≤ 2 * radius + (M : ℤ) := by positivity
    dsimp only [need]
    rw [Nat.cast_add, Int.toNat_of_nonneg hNonneg]
    omega
  obtain ⟨c, d, _, hcd, _, _, hc, hd, _, _, _⟩ := exists_auxiliaryBarScales M (width + 1)
  refine ⟨minSide, minHeight, (Nat.succ_pos _).trans_le (le_max_right _ _),
    Nat.zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro countBound bound
  obtain ⟨limit, core⟩ := exists_countedFixedTrackCore M c d hcd (width + 1) (Nat.succ_pos _) hc hd countBound bound
  refine ⟨limit + 6 * countBound, ?_⟩
  intro space
  let W := space + minSide
  have hW : (cutoff : ℤ) ≤ W := Int.ofNat_le.mpr ((le_max_left _ _).trans (Nat.le_add_left _ _))
  have hWide : (space : ℤ) + 2 * radius + (M : ℤ) < W := by
    have hMin : (need : ℤ) ≤ minSide := Int.ofNat_le.mpr (le_max_right _ _)
    dsimp only [W]
    push_cast
    omega
  have hWpos : 0 < (W : ℤ) := by
    have hSpace : (0 : ℤ) ≤ space := Int.natCast_nonneg _
    have hPeriod : (0 : ℤ) ≤ M := Int.natCast_nonneg _
    omega
  obtain ⟨gap, core⟩ := core W
  refine ⟨gap, gap, ?_⟩
  intro ι I B F movie start height hCount hHeight hRoom hNested hSize hWall hSep free hZero
  obtain ⟨E, hNest, hPair, hGrow, fill⟩ := core B I F hCount hRoom hNested (fun p hp j => (hSize p hp j).2) hWall hSep
  have hPos (p : ι) (hp : p ∈ I) (j : Fin 3) : (E p).lower j < (E p).upper j := by
    have h := hGrow p hp j
    have hN := (hNest p hp).1 j
    omega
  have hCollars (p : ↥I) : Nonempty (CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)) := by
    apply collars (E p.val) (F p.val) W space movie start height (hNest p.val p.property).1
      (fun j => (Int.ofNat_le.mpr (le_max_left _ _)).trans (hSize p.val p.property j).1)
      (fun j => hNeed.trans_le ((Int.ofNat_le.mpr (le_max_right _ _)).trans (hSize p.val p.property j).1))
      _ _ (Int.natCast_nonneg _) hWide hW ((le_max_left _ _).trans ((le_max_right _ _).trans hHeight))
    · intro j b
      cases b
      · exact Or.inr (hGrow p.val p.property j).1
      · exact Or.inr (hGrow p.val p.property j).2
    · intro j
      refine ⟨false, ?_⟩
      simp only [availableFaces, Finset.mem_filter, Finset.mem_univ, true_and, annularGridInterval]
      exact sub_pos.mp (hWpos.trans_le (hGrow p.val p.property j).1.1)
  let collar (p : ↥I) := Classical.choice (hCollars p)
  have hCoreZero : finiteRegionCharge (periodPalette M) (B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)) = 0 :=
    cap_core_projected_zero_of_neutral_collars (periodPalette_twoAxisCondition M) M (periodPalette_side_dvd M) I B.finsetCells
      (fun p => (E p).finsetCells) (fun p => (F p).finsetCells) (fun p hp => (hNest p hp).1.finsetCells_subset)
      (fun p hp => (hNest p hp).2.finsetCells_subset) hPair (fun p hp => (collar ⟨p, hp⟩).charge) hZero
  obtain ⟨cover⟩ := fill hCoreZero
  let cover' : AuxiliaryBasePrimitiveCover M width limit (B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)) :=
    { cover with geometry := fun p => ⟨(cover.geometry p).supportPositive, (cover.geometry p).supportPeriod, fun j hj =>
      (Int.ofNat_le.mpr (Nat.le_succ width)).trans ((cover.geometry p).transverseFat j hj)⟩ }
  have hProtect (p : ι) (hp : p ∈ I) (Q : HalfOpenLatticeBox 3) (_ : Q.IsNestedIn B)
      (_ : ∀ j, Q.lower j < Q.upper j) (hQ : Q.SeparatedBy (E p) 0) : Q.SeparatedBy (F p) (space : ℤ) := by
    obtain ⟨j, h⟩ := hQ
    have h' := hGrow p hp j
    dsimp only [W] at h'
    push_cast at h'
    rcases h with h | h
    · exact ⟨j, Or.inl (by change Q.upper j + 0 ≤ (E p).lower j at h; change Q.upper j + (space : ℤ) ≤ _; omega)⟩
    · exact ⟨j, Or.inr (by change (E p).upper j + 0 ≤ Q.lower j at h; change (F p).upper j + (space : ℤ) ≤ _; omega)⟩
  obtain ⟨U, S, hWidths, hApart, hSafe, hSub, hTile⟩ := ports I B F E movie start height limit (space : ℤ)
    ((le_max_left _ _).trans hHeight) (fun p hp => (hNest p hp).1) (fun p hp => (hNest p hp).2) hPos hPair hProtect
    cover' collar
  let T : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ)) (limit + 6 * countBound) true U :=
    { S with count_le := S.count_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 6 hCount) limit) }
  exact ⟨U, T, hWidths, hApart, hSafe, hSub, hTile⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_guardedNeutralRowTail_countFirst_four_p2mProof_d5ff66c35ba1 := @ContinuousRectangleTilings.TwoAxisCondition.exists_guardedNeutralRowTail_countFirst_four_p2mProof_d5ff66c35ba1
