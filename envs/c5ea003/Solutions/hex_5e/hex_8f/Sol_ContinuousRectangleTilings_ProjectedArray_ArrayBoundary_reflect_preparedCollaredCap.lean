-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.ArrayBoundary.reflect_preparedCollaredCap
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:02:11.216201+00:00
-- url     : https://prove2.me/submissions/44b4741d-1dc8-4ada-9600-93d6b5206c75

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_ea.hex_51.Def_RectangleTilingsProtectedFinalArrayCapStage
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins

/-! Positively export a non-transport long hole on its literal support. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem extrudedRegion_sdiff_set (i : Fin 4) (start : ℤ) (length : ℕ) (S T : Finset (Site 3)) :
    extrudedRegion i start length (S \ T) =
      extrudedRegion i start length S \ extrudedRegion i start length T := by
  ext u
  simp only [mem_extrudedRegion, Finset.mem_sdiff]
  tauto



end ContinuousRectangleTilings

end

/-! Place the compiled inward cap on its actual array boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

/-- The final cap retains the supplied array boundary and its literal anchors. -/
theorem PositiveArrayStage.final_of_compiledBoundary
    (A : ArrayBoundary P movie scale) (base physical : Finset (Site 3))
    (start : ℤ) (height : ℕ) (ports : Finset (Site 4))
    (hFit : A.Fits base height) (hPhysical : physical ⊆ base)
    (hDis : Disjoint (A.below start) ports)
    (hSub : A.below start ∪ ports ⊆ extrudedRegion movie start height (base \ physical))
    (hFill : FiniteRegionTiling P
      (extrudedRegion movie start height (base \ physical) \ (A.below start ∪ ports))) :
    PositiveArrayStage base A (ArrayBoundary.empty P movie scale)
      (extrudedRegion movie start height physical ∪ ports) start height := by
  let full := extrudedRegion movie start height base
  let raw := extrudedRegion movie start height physical
  let body := extrudedRegion movie start height (base \ physical)
  have hBody : body = full \ raw := extrudedRegion_sdiff_set movie start height base physical
  have hR : raw ⊆ full := by
    intro u hu
    obtain ⟨hl, hh, hv⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhysical hv⟩
  have hA : A.below start ⊆ body := Finset.subset_union_left.trans hSub
  have hP : ports ⊆ body := Finset.subset_union_right.trans hSub
  have hEnd : (ArrayBoundary.empty P movie scale).above start height = ∅ := by
    simp [ArrayBoundary.above, ArrayBoundary.empty, arrayOutputTail]
  refine ⟨hFit, by simp [ArrayBoundary.Fits, ArrayBoundary.empty], ?_, ?_, ?_, ?_⟩
  · rw [hBody] at hP
    exact Finset.union_subset hR (hP.trans Finset.sdiff_subset)
  · rw [hEnd]
    exact Finset.disjoint_empty_right _
  · rw [hEnd, Finset.union_empty, hBody] at *
    exact Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint.symm.mono_right hA, hDis.symm⟩
  · rw [hEnd, Finset.union_empty]
    have he : full \ ((raw ∪ ports) ∪ A.below start) = body \ (A.below start ∪ ports) := by
      rw [hBody]
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [he]
    exact hFill

namespace LiteralMoviePorts

variable {M : ℕ+} {face : ℤ} {upper bound : ℕ} {U : Finset (Site 4)}

theorem reflect_footprint
    (S : LiteralMoviePorts M movie face upper bound true U) (center : ℤ) (p : Fin S.count) :
    (S.reflect center).footprint p = S.footprint p := by
  apply HalfOpenLatticeBox.ext <;> funext j
  · change ((S.box p).reflect movie center).lower (movie.succAbove j) = (S.box p).lower (movie.succAbove j)
    simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne (Fin.succAbove_ne _ _)]
  · change ((S.box p).reflect movie center).upper (movie.succAbove j) = (S.box p).upper (movie.succAbove j)
    simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne (Fin.succAbove_ne _ _)]

end LiteralMoviePorts

end ContinuousRectangleTilings.ProjectedArray

end

/-! Reflect a collared cap without reselecting any array carrier or height. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

open scoped Classical

theorem reflect_preparedCollaredCap_p2mProof_767a6213f2f5 {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    (A : ArrayBoundary P movie scale) (base physical : Finset (Site 3))
    (start : ℤ) (height upper bound : ℕ) (U : Finset (Site 4))
    (S : LiteralMoviePorts M movie (start + (height : ℤ)) upper bound true U)
    (hHeight : ∀ p ∈ A.carriers, A.height p = height)
    (hArray : A.footprintSupport ⊆ base) (hPhysical : physical ⊆ base)
    (hApart : Disjoint A.footprintSupport physical) :
    let patched := extrudedRegion movie start height (base \ (physical ∪ A.footprintSupport))
    let center := start + (start + (height : ℤ))
    let channels := reflectRegion movie center U
    U ⊆ patched → FiniteRegionTiling P (patched \ U) →
    ∃ T : LiteralMoviePorts M movie start upper bound false channels,
    ∃ e : Fin T.count ≃ Fin S.count,
      (∀ p, T.footprint p = S.footprint (e p) ∧ T.normal p = S.normal (e p) ∧
        ∀ j, (T.box p).upper j - (T.box p).lower j = (S.box (e p)).upper j - (S.box (e p)).lower j) ∧
      PositiveArrayStage base A (ArrayBoundary.empty P movie scale)
        (extrudedRegion movie start height physical ∪ channels) start height := by
  intro patched center channels hSub hTile
  have hFace : center - (start + (height : ℤ)) = start := by dsimp only [center]; omega
  let T := (S.reflect center).atEqualFace hFace
  have hRead : A.below start = extrudedRegion movie start height A.footprintSupport := by
    rw [ArrayBoundary.footprintSupport, extrudedRegion_biUnion]
    unfold below arrayInputPrefix
    exact Finset.biUnion_congr rfl fun p hp => by
      change extrudedRegion movie start (A.height p) (arrayFootprint movie (A.atom p) scale).finsetCells = _
      rw [hHeight p hp]
  have hFit : A.Fits base height := fun p hp =>
    ⟨(hHeight p hp).le, (Finset.subset_biUnion_of_mem _ hp).trans hArray⟩
  have hReflect : reflectRegion movie center patched = patched := by
    change reflectRegion movie center (extrudedRegion movie start height _) = _
    rw [reflectRegion_movie_extruded, hFace]
  have hChannels : channels ⊆ patched := by
    intro u hu
    rw [← hReflect]
    exact (mem_reflectRegion _ _ _ _).mpr (hSub ((mem_reflectRegion _ _ _ _).mp hu))
  have hNewTile : FiniteRegionTiling P (patched \ channels) := by
    have h := hTile.reflect movie center
    rwa [reflectRegion_sdiff, hReflect] at h
  refine ⟨T, Equiv.refl _, ?_, ?_⟩
  · intro p
    refine ⟨S.reflect_footprint center p, rfl, ?_⟩
    intro j
    change ((S.box p).reflect movie center).upper j - ((S.box p).reflect movie center).lower j =
      (S.box p).upper j - (S.box p).lower j
    by_cases he : j = movie
    · subst j
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      ring
    · simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne he]
  · apply PositiveArrayStage.final_of_compiledBoundary A base physical start height channels hFit hPhysical
    · rw [hRead]
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact (Finset.mem_sdiff.mp ((mem_extrudedRegion _ _ _ _ _).mp (hChannels hv)).2.2).2
        (Finset.mem_union_right _ ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2)
    · rw [hRead]
      apply Finset.union_subset
      · intro u hu
        obtain ⟨hl, hi, hArray⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
        exact (mem_extrudedRegion _ _ _ _ _).mpr
          ⟨hl, hi, Finset.mem_sdiff.mpr ⟨‹A.footprintSupport ⊆ base› hArray, fun hP =>
            Finset.disjoint_left.mp hApart hArray hP⟩⟩
      · exact hChannels.trans (by
          intro u hu
          obtain ⟨hl, hi, hBase⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
          exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hi, Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hBase).1, fun hP => (Finset.mem_sdiff.mp hBase).2 (Finset.mem_union_left _ hP)⟩⟩)
    · rw [hRead]
      have hCut : extrudedRegion movie start height (base \ physical) \
          (extrudedRegion movie start height A.footprintSupport ∪ channels) = patched \ channels := by
        ext u
        simp only [patched, Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
        tauto
      exact hCut.symm ▸ hNewTile

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.ArrayBoundary.reflect_preparedCollaredCap_p2mProof_767a6213f2f5 := @ContinuousRectangleTilings.ProjectedArray.ArrayBoundary.reflect_preparedCollaredCap_p2mProof_767a6213f2f5
