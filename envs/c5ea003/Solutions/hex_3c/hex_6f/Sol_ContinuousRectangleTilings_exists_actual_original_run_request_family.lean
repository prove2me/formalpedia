-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_actual_original_run_request_family
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:23:26.383763+00:00
-- url     : https://prove2.me/submissions/1f9c5dee-a6c4-4bed-bd5c-b9bce59fd57a

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_d1.hex_20.Def_RectangleTilingsWholeClassLocalCodes
import Definitions.hex_9e.hex_f8.Def_RectangleTilingsOriginalRunSourceTargets
import Definitions.hex_5e.hex_6c.Def_RectangleTilingsActualRequestCurrent
import Definitions.hex_d3.hex_fd.Def_RectangleTilingsActualSelectedCorePadding
import Definitions.hex_c8.hex_fd.Def_RectangleTilingsMacroFatness
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_06.hex_19.Def_RectangleTilingsActualFamilyEndpointPadding
import Definitions.hex_2c.hex_d8.Def_RectangleTilingsActualJointPrivateSlots
import Definitions.hex_9d.hex_fe.Def_RectangleTilingsActualRequestWindows
import Definitions.hex_0f.hex_83.Def_RectangleTilingsChargeTranslationCatalogue
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_e1.hex_01.Def_RectangleTilingsRunRequestEdgeEquiv
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_b1.hex_79.Def_RectangleTilingsProtectedFamilySelection
import Definitions.hex_81.hex_89.Def_RectangleTilingsProtectedFamilyDirectionalSelection
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_96.hex_ca.Def_RectangleTilingsActualWholeClassSelection
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_47.hex_55.Def_RectangleTilingsActualCarrierClasses
import Definitions.hex_e3.hex_96.Def_RectangleTilingsActualMarkProfiles
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_b6.hex_21.Def_RectangleTilingsActualAlignedFiberTransport
import Definitions.hex_d0.hex_81.Def_RectangleTilingsSelectedCompleteEdgeCurrent
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_52.hex_cd.Def_RectangleTilingsActualGlobalPaletteSeparation
import Definitions.hex_3a.hex_1b.Def_RectangleTilingsActualCompactRequests
import Theorems.hex_2c.hex_fe.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_normalized_original_run_family

/-!
# Fat intersections of completed macrogrid carriers

The marking rule reads adjacent coarse-box sites within physical reach.
A completed cluster cannot have a marked edge leading to an outside cell.
For a cluster with at most two cells per axis, reach `3*M` suffices to
detect each coarse face strictly inside its physical carrier and near an
outer parallel endpoint. Here `M` bounds every macrogrid side.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings







private theorem macro_edge_contains_lower {d : ℕ} (u : Site d) (i : Fin d) :
    (MacroIndexBlock.edge u i).Contains u := by
  intro j
  change u j ≤ u j ∧ u j ≤ Function.update u i (u i + 1) j
  by_cases hji : j = i
  · subst j; simp
  · simp [Function.update_of_ne hji]

private theorem macro_edge_contains_upper {d : ℕ} (u : Site d) (i : Fin d) :
    (MacroIndexBlock.edge u i).Contains (Function.update u i (u i + 1)) := by
  intro j
  change u j ≤ Function.update u i (u i + 1) j ∧
    Function.update u i (u i + 1) j ≤ Function.update u i (u i + 1) j
  by_cases hji : j = i
  · subst j; simp
  · simp [Function.update_of_ne hji]

private theorem macro_block_valid {d : ℕ} {mark : Site d → Fin d → Prop}
    {center : Site d} {B : MacroIndexBlock d}
    (hclass : ∀ u, B.Contains u ↔ MacroMergeEquivalent mark center u) :
    ∀ i, B.lower i ≤ B.upper i := by
  have hc := (hclass center).mpr (MacroMergeEquivalent.refl mark center)
  intro i
  exact (hc i).1.trans (hc i).2

theorem macro_final_block_lower_boundary_unmarked {d : ℕ}
    {mark : Site d → Fin d → Prop} {center : Site d} {B : MacroIndexBlock d}
    (hclass : ∀ u, B.Contains u ↔ MacroMergeEquivalent mark center u) (i : Fin d) :
    ¬ mark (macroLowerBoundaryOrigin B i) i := by
  intro hm
  let u := macroLowerBoundaryOrigin B i
  have hnext : Function.update u i (u i + 1) = B.lower := by
    funext j
    by_cases hji : j = i
    · subst j; simp [u, macroLowerBoundaryOrigin]
    · simp [u, macroLowerBoundaryOrigin, Function.update_of_ne hji]
  have hedge : MacroMergeEquivalent mark u B.lower := by
    rw [← hnext]
    exact ⟨.edge u i, .edge u i hm, macro_edge_contains_lower u i, macro_edge_contains_upper u i⟩
  have hlo : B.Contains B.lower := fun j => ⟨le_rfl, macro_block_valid hclass j⟩
  have hu := (hclass u).mpr (((hclass B.lower).mp hlo).trans hedge.symm)
  have hi := (hu i).1
  change B.lower i ≤ Function.update B.lower i (B.lower i - 1) i at hi
  simp only [Function.update_self] at hi
  omega

theorem macro_final_block_upper_boundary_unmarked {d : ℕ}
    {mark : Site d → Fin d → Prop} {center : Site d} {B : MacroIndexBlock d}
    (hclass : ∀ u, B.Contains u ↔ MacroMergeEquivalent mark center u) (i : Fin d) :
    ¬ mark (macroUpperBoundaryOrigin B i) i := by
  intro hm
  let u := macroUpperBoundaryOrigin B i
  have hu : B.Contains u := by
    intro j
    by_cases hji : j = i
    · subst j; simp [u, macroUpperBoundaryOrigin, macro_block_valid hclass]
    · simp [u, macroUpperBoundaryOrigin, Function.update_of_ne hji, macro_block_valid hclass]
  have hedge : MacroMergeEquivalent mark u (Function.update u i (u i + 1)) :=
    ⟨.edge u i, .edge u i hm, macro_edge_contains_lower u i, macro_edge_contains_upper u i⟩
  have hnext := (hclass _).mpr (((hclass u).mp hu).trans hedge)
  have hi := (hnext i).2
  simp only [Function.update_self] at hi
  change Function.update B.lower i (B.upper i) i + 1 ≤ B.upper i at hi
  simp only [Function.update_self] at hi
  omega











theorem macro_lower_boundary_plane {d : ℕ} (R : Box d) (phase : Offset R)
    (B : MacroIndexBlock d) (i : Fin d) :
    offsetVector phase i + (macroLowerBoundaryOrigin B i i + 1) * (R i : ℤ) =
      (macroCarrierBox R phase B).lower i := by
  simp [macroLowerBoundaryOrigin, macroCarrierBox, periodicGridAnchor]

theorem macro_upper_boundary_plane {d : ℕ} (R : Box d) (phase : Offset R)
    (B : MacroIndexBlock d) (i : Fin d) :
    offsetVector phase i + (macroUpperBoundaryOrigin B i i + 1) * (R i : ℤ) =
      (macroCarrierBox R phase B).upper i := by
  simp [macroUpperBoundaryOrigin, macroCarrierBox]









end ContinuousRectangleTilings

/-!
# Finite translation-orbit catalogues for normalized actual run weights

The projected charge quotient has a common coordinate period. Closing a
finite alphabet under the finitely many residue-vector translations
therefore absorbs arbitrary anchor normalization and physical face phase
correction without reference to a coarse scale.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical









theorem TwoAxisCondition.translationCatalogue_closed {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing P)) (g : Site 3) {c : RectangleChargeRing P}
    (hc : c ∈ chargeTranslationCatalogue P M W) :
    chargeShift P g c ∈ chargeTranslationCatalogue P M W := by
  obtain ⟨phase, _, hc⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
  rw [chargeShift_add]
  exact hP.chargeShift_mem_translationCatalogue M hMpos hM W _ hw











theorem TwoAxisCondition.normalized_run_catalogue_closed {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (M A : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) (g : Site 3)
    {c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i)} (hc : c ∈ normalizedActualRunWeightCatalogue P i M A) :
    chargeShift (ContinuousRectangleTilings.deleteAxisPalette P i) g c ∈ normalizedActualRunWeightCatalogue P i M A :=
  (hP.deleteAxisPalette i).translationCatalogue_closed M hMpos (projected_common_period i M hM)
    (signedActualRunWeightCatalogue P i M A) g hc



theorem signedActualRunWeightCatalogue_neg_closed (P : Finset (Box 4)) (i : Fin 4) (M A : ℕ)
    {c : RectangleChargeRing (deleteAxisPalette P i)} (hc : c ∈ signedActualRunWeightCatalogue P i M A) :
    -c ∈ signedActualRunWeightCatalogue P i M A := by
  unfold signedActualRunWeightCatalogue at hc ⊢
  rcases Finset.mem_union.mp hc with hc | hc
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_union_left _ (by simpa only [neg_neg] using hw)

theorem normalizedActualRunWeightCatalogue_neg_closed (P : Finset (Box 4)) (i : Fin 4) (M A : ℕ)
    {c : RectangleChargeRing (deleteAxisPalette P i)} (hc : c ∈ normalizedActualRunWeightCatalogue P i M A) :
    -c ∈ normalizedActualRunWeightCatalogue P i M A := by
  obtain ⟨phase, hphase, hc⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_biUnion.mpr ⟨phase, hphase, Finset.mem_image.mpr
    ⟨-w, signedActualRunWeightCatalogue_neg_closed P i M A hw, map_neg _ _⟩⟩

theorem signed_normalizedActualRunWeightCatalogue_mem (P : Finset (Box 4)) (i : Fin 4) (M A : ℕ)
    {c : RectangleChargeRing (deleteAxisPalette P i)} (hc : c ∈ normalizedActualRunWeightCatalogue P i M A) (negative : Bool) :
    signedRunTransfer negative c ∈ normalizedActualRunWeightCatalogue P i M A := by
  cases negative with
  | false => exact hc
  | true => exact normalizedActualRunWeightCatalogue_neg_closed P i M A hc











end ContinuousRectangleTilings

end

/-!
# Genuine compact endpoint padding from merging and incidence refinement

Unmarked grid boundary faces avoid every coarse endpoint whose witness is
in the marking neighborhood. In a variable aligned direction the incidence
profile excludes every chart endpoint from the entire assembled interval.
The bounded core therefore inherits padding at both old endpoints.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

/-- Projection of an actual coarse site onto one of its own faces supplies
a physical marking witness, even when the two boxes do not intersect. -/
theorem actual_unmarked_grid_plane_far {d nearFactor gap A C reach margin meshBound : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (u anchor : Site d) (i : Fin d)
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound)
    (hanchor : CoordinateDistLE (C * F.scale) (periodicGridAnchor R phase u) anchor)
    (hreach : (A + C) * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach)
    (hunmarked : ¬ MacroGridFaceMarked (F.boxAt x) R phase reach margin u i)
    {level : ℤ} (hlevel : level ∈ actualEndpointLevels F x A anchor i) :
    (margin : ℤ) < |level - (offsetVector phase i + (u i + 1) * (R i : ℤ))| := by
  by_contra hclose
  have hc : |level - (offsetVector phase i + (u i + 1) * (R i : ℤ))| ≤ (margin : ℤ) := by omega
  obtain ⟨B, hB, he⟩ := (mem_actualEndpointLevels F x A anchor i level).mp hlevel
  obtain ⟨s, hs, hsa⟩ := nearbyAssignedBoxes_site_witness F x A anchor hB
  have hsnear : CoordinateDistLE reach s (periodicGridAnchor R phase u) :=
    (hsa.triangle hanchor.symm).mono (by nlinarith)
  have hBoxPos := (F.boxAt_width x s i).1
  have hGap0 : (0 : ℤ) ≤ gap := Nat.cast_nonneg _
  have make (upper : Bool) (hl : coarseFaceLevel (F.boxAt x) s i upper = level) :
      MacroGridFaceMarked (F.boxAt x) R phase reach margin u i := by
    let q : ℤ := if upper then (F.boxAt x s).upper i - 1 else (F.boxAt x s).lower i
    let w : Site d := Function.update s i q
    have hwBox : w ∈ (F.boxAt x s).cells := by
      intro j
      by_cases hj : j = i
      · subst j
        cases upper <;> simp only [w, q, Function.update_self, Bool.false_eq_true, if_false, if_true] <;>
          constructor <;> omega
      · simpa only [w, Function.update_of_ne hj] using F.boxAt_contains x s j
    have hwAssign : F.boxAt x w = F.boxAt x s := F.boxAt_agrees_on_box x hwBox
    have hwAdj : CoarseFaceAdjacent (F.boxAt x) w i upper := by
      refine ⟨by simpa only [hwAssign] using hwBox, ?_⟩
      rw [hwAssign]
      cases upper <;> simp [w, q]
    have hwLevel : coarseFaceLevel (F.boxAt x) w i upper = level := by
      simpa only [coarseFaceLevel, hwAssign] using hl
    refine ⟨w, upper, hwAdj, ?_, by simpa only [hwLevel] using hc⟩
    intro j
    by_cases hj : j = i
    · subst j
      have hq : level - 1 ≤ q ∧ q ≤ level := by
        cases upper <;> simp only [coarseFaceLevel, Bool.false_eq_true, if_false, if_true] at hl <;>
          simp only [q, Bool.false_eq_true, if_false, if_true] <;> omega
      have hdist := abs_le.mp hc
      have hm : (R i : ℤ) ≤ (meshBound : ℤ) := by exact_mod_cast hmesh i
      have hn : (margin : ℤ) + (meshBound : ℤ) + 1 ≤ (reach : ℤ) := by exact_mod_cast hnormal
      simp only [w, Function.update_self]
      rw [abs_le]
      simp only [periodicGridAnchor]
      constructor <;> nlinarith
    · simpa only [w, Function.update_of_ne hj] using hsnear j
  rcases he with he | he
  · apply hunmarked
    apply make false
    simpa only [coarseFaceLevel, Bool.false_eq_true, if_false, hs] using he.symm
  · apply hunmarked
    apply make true
    simpa only [coarseFaceLevel, if_true, hs] using he.symm

/-- An incidence-refined nonsingleton interval cannot contain any endpoint
of a listed box, irrespective of its tangential position. -/
theorem AlignedAnchorClass.variable_axis_endpoint_outside {d : ℕ}
    (C : AlignedAnchorClass d) (D : HalfOpenLatticeBox d) (hrefine : C.RefinesIncidence D)
    (i : Fin d) (hcount : 1 < (C.count i : ℕ)) (upper : Bool) :
    let level := if upper then D.upper i else D.lower i
    level < C.origin i ∨ C.assembledBox.upper i ≤ level := by
  let level := if upper then D.upper i else D.lower i
  let mesh : ℤ := (C.step i : ℤ)
  let q : ℤ := (level - C.origin i) / mesh
  let last : Offset C.count := Function.update C.zeroIndex i
    ⟨(C.count i : ℕ) - 1, by have h := (C.count i).property; omega⟩
  have hrank := C.incidence_rank_eq hrefine last i
  have hq : q ∈ C.incidenceCuts D i := by
    cases upper <;> simp [q, level, mesh, AlignedAnchorClass.incidenceCuts, carrierEndpointCuts]
  have hq1 : q + 1 ∈ C.incidenceCuts D i := by
    cases upper <;> simp [q, level, mesh, AlignedAnchorClass.incidenceCuts, carrierEndpointCuts]
  have h₁ := anchorIntervalRank_compare (C.incidenceCuts D i) hrank hq
  have h₂ := anchorIntervalRank_compare (C.incidenceCuts D i) hrank hq1
  simp only [last, Function.update_self] at h₁ h₂
  have hcountZ : 1 < (C.count i : ℤ) := by exact_mod_cast hcount
  have hlast : (((C.count i : ℕ) - 1 : ℕ) : ℤ) = (C.count i : ℤ) - 1 := by
    have h := (C.count i).property
    omega
  rw [hlast] at h₁ h₂
  have hout : q < 0 ∨ (C.count i : ℤ) ≤ q := by omega
  have hm : 0 < mesh := by dsimp only [mesh]; exact_mod_cast (C.step i).property
  have hb := grid_floor_bounds (C.origin i) mesh level hm
  change C.origin i + q * mesh ≤ level ∧ level < C.origin i + (q + 1) * mesh at hb
  have hfull : C.fringe i = C.step i := by
    rcases C.stationary_or_full i with h | h
    · omega
    · exact h
  change level < C.origin i ∨ C.assembledBox.upper i ≤ level
  rcases hout with h | h
  · left
    have hqm := mul_le_mul_of_nonneg_right (show q + 1 ≤ 0 by omega) hm.le
    omega
  · right
    have hqm := mul_le_mul_of_nonneg_right h hm.le
    change C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) ≤ level
    rw [Nat.cast_mul, hfull]
    dsimp only [mesh] at hqm
    nlinarith

/-- Long-tail endpoints are protected by the literal full assembled
interval; short sides retain its already protected outer endpoint. -/
theorem VariableRunTemplate.core_endpoint_avoidance {d M base h0 padding : ℕ}
    {C : AlignedAnchorClass d} (T : VariableRunTemplate C M base h0)
    (levels : Fin d → Finset ℤ) (hpad : padding ≤ h0)
    (hlower : ∀ i level, level ∈ levels i → (padding : ℤ) ≤ |C.origin i - level|)
    (hupper : ∀ i, T.tails i = 0 → ∀ level, level ∈ levels i →
      (padding : ℤ) ≤ |C.assembledBox.upper i - level|)
    (houtside : ∀ i, T.tails i ≠ 0 → ∀ level, level ∈ levels i →
      level ≤ C.origin i ∨ C.assembledBox.upper i ≤ level) :
    ∀ i level, level ∈ levels i →
      (padding : ℤ) ≤ |(runGeometryBox C.origin T.core).lower i - level| ∧
      (padding : ℤ) ≤ |(runGeometryBox C.origin T.core).upper i - level| := by
  intro i level hlevel
  refine ⟨hlower i level hlevel, ?_⟩
  by_cases ht : T.tails i = 0
  · have hside := T.side_eq i
    rw [ht, Nat.mul_zero, Nat.add_zero] at hside
    have he : (runGeometryBox C.origin T.core).upper i = C.assembledBox.upper i := by
      change C.origin i + (T.core i : ℤ) = C.origin i + _
      rw [← hside]
    rw [he]
    exact hupper i ht level hlevel
  · have hc : (padding : ℤ) ≤ (T.core i : ℤ) := by exact_mod_cast hpad.trans (T.bounds i).1
    have htail : padding ≤ M * T.tails i := by
      rcases (T.bounds i).2.2 with h | h
      · exact False.elim (ht h)
      · exact hpad.trans h
    have htailZ : (padding : ℤ) ≤ (M : ℤ) * (T.tails i : ℤ) := by exact_mod_cast htail
    have hside := congrArg (fun n : ℕ => (n : ℤ)) (T.side_eq i)
    simp only [Nat.cast_mul, Nat.cast_add] at hside
    have hout := houtside i ht level hlevel
    change (padding : ℤ) ≤ |C.origin i + (T.core i : ℤ) - level|
    rcases hout with h | h
    · rw [abs_of_nonneg (by omega)]
      omega
    · change C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) ≤ level at h
      simp only [Nat.cast_mul] at h
      rw [abs_of_nonpos (by omega)]
      omega



end ContinuousRectangleTilings

end

/-!
# Actual endpoint padding of compressed aligned families

Both outer endpoints of an aligned family come from completed grid-class
boundaries. Their witnesses are controlled by the real common owner domain.
Incidence refinement then protects the internal bounded-core endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem AlignedAnchorClass.lastAxisIndex_upper {d : ℕ} (C : AlignedAnchorClass d) (i : Fin d) :
    (C.copyBox (C.lastAxisIndex i)).upper i = C.assembledBox.upper i := by
  have he := C.indexStep_eq_fringe (C.lastAxisIndex i) i
  change C.origin i + (((C.lastAxisIndex i) i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) =
    C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ)
  rw [he]
  simp only [lastAxisIndex, Function.update_self, Nat.cast_mul]
  have hn : (((C.count i : ℕ) - 1 : ℕ) : ℤ) = (C.count i : ℤ) - 1 := by
    have hp : 0 < (C.count i : ℕ) := (C.count i).property
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) (Nat.sub_add_cancel (show 1 ≤ (C.count i : ℕ) by omega))
    simp only [Nat.cast_add, Nat.cast_one] at hcast
    omega
  rw [hn]
  ring

theorem ActualAlignedFiber.grid_anchors_near_origin {d nearFactor gap reach margin : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site d)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (t : Offset T.family.count) :
    CoordinateDistLE (3 * F.scale) (periodicGridAnchor R phase (T.lower + offsetVector t)) T.family.origin := by
  have hzero := howner T.family.zeroIndex
  have horigin : periodicGridAnchor R phase (T.lower + offsetVector T.family.zeroIndex) = T.family.origin := by
    rw [T.origin_eq]
    congr 1
    funext i
    simp [offsetVector, AlignedAnchorClass.zeroIndex]
  rw [horigin] at hzero
  intro i
  have ht := howner t i
  have hz := hzero i
  have hw := (F.boxAt_width x owner i).2
  rw [abs_le]
  change -(3 * (F.scale : ℤ)) ≤ _ ∧ _ ≤ 3 * (F.scale : ℤ)
  constructor <;> omega

theorem ActualAlignedFiber.boundary_grid_anchor_near_origin {d nearFactor gap reach margin meshBound : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site d)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (t : Offset T.family.count) (i : Fin d) (upper : Bool) :
    let B := macroIndexBlockTranslate (T.lower + offsetVector t) T.shape
    let u := if upper then macroUpperBoundaryOrigin B i else macroLowerBoundaryOrigin B i
    CoordinateDistLE (4 * F.scale) (periodicGridAnchor R phase u) T.family.origin := by
  dsimp only
  let B := macroIndexBlockTranslate (T.lower + offsetVector t) T.shape
  let u := if upper then macroUpperBoundaryOrigin B i else macroLowerBoundaryOrigin B i
  have hvalid := (T.copy_class t (T.lower + offsetVector t)).mpr (MacroMergeEquivalent.refl _ _)
  have hindex : CoordinateDistLE 1 u (T.lower + offsetVector t) := by
    intro j
    have hs := T.shape_width j
    have hl : T.shape.lower j = 0 := by simpa only [Pi.zero_apply] using congrFun T.shape_lower j
    have hv := hvalid j
    simp only [macroIndexBlockTranslate, Pi.add_apply] at hv
    rw [hl] at hs hv
    by_cases hj : j = i
    · subst j
      cases upper <;>
        simp only [u, B, Bool.false_eq_true, if_false, if_true, macroUpperBoundaryOrigin,
          macroLowerBoundaryOrigin, Function.update_self, macroIndexBlockTranslate] at * <;>
        simp only [Pi.add_apply, hl, add_zero] at * <;>
        rw [abs_le] <;> constructor <;> omega
    · cases upper <;>
        simp only [u, B, Bool.false_eq_true, if_false, if_true, macroUpperBoundaryOrigin,
          macroLowerBoundaryOrigin, Function.update_of_ne hj, macroIndexBlockTranslate] <;>
        simp only [Pi.add_apply, hl, add_zero] <;>
        rw [abs_le] <;> constructor <;> omega
  have hphysical := periodicGridAnchor_distance R phase hmesh hindex
  have hnear := hphysical.triangle (T.grid_anchors_near_origin owner howner t)
  exact hnear.mono (by nlinarith)

theorem ActualAlignedFiber.assembled_endpoints_avoid_actual_levels
    {d nearFactor gap reach margin meshBound : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site d)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : 7 * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach) :
    ∀ i level, level ∈ actualEndpointLevels F x 3 T.family.origin i →
      (margin : ℤ) < |T.family.origin i - level| ∧
        (margin : ℤ) < |T.family.assembledBox.upper i - level| := by
  intro i level hlevel
  have boundary (t : Offset T.family.count) (upper : Bool) :
      (margin : ℤ) < |level - (if upper then (T.family.copyBox t).upper i else (T.family.copyBox t).lower i)| := by
    let B := macroIndexBlockTranslate (T.lower + offsetVector t) T.shape
    let u := if upper then macroUpperBoundaryOrigin B i else macroLowerBoundaryOrigin B i
    have hunmarked : ¬ MacroGridFaceMarked (F.boxAt x) R phase reach margin u i := by
      cases upper
      · exact macro_final_block_lower_boundary_unmarked (T.copy_class t) i
      · exact macro_final_block_upper_boundary_unmarked (T.copy_class t) i
    have hanchor := T.boundary_grid_anchor_near_origin owner howner hmesh hscale t i upper
    have hfar := actual_unmarked_grid_plane_far F x R phase u T.family.origin i hmesh
      hanchor hreach hnormal hunmarked hlevel
    rw [T.copy_box t]
    cases upper
    · simpa only [u, B, Bool.false_eq_true, if_false, macro_lower_boundary_plane] using hfar
    · simpa only [u, B, if_true, macro_upper_boundary_plane] using hfar
  have hlo := boundary T.family.zeroIndex false
  have hup := boundary (T.family.lastAxisIndex i) true
  simp only [Bool.false_eq_true, if_false, AlignedAnchorClass.copyBox, runGeometryBox,
    AlignedAnchorClass.copyAnchor, AlignedAnchorClass.zeroIndex,
    Int.natCast_zero, zero_mul, add_zero] at hlo
  simp only [if_true, AlignedAnchorClass.lastAxisIndex_upper] at hup
  exact ⟨by simpa only [abs_sub_comm] using hlo, by simpa only [abs_sub_comm] using hup⟩

/-- This is padding of the genuine selected bounded core against every
actual nearby endpoint, including tangentially irrelevant chart levels. -/
theorem ActualAlignedFiber.compact_core_actual_endpoint_avoidance
    {nearFactor gap reach margin meshBound M base h0 padding : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {R : Box 4} {phase : Offset R} {S : Finset (Site 4)} {chart : Finset (HalfOpenLatticeBox 4)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site 4)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hchart : nearbyAssignedBoxes F x 3 T.family.origin ⊆ chart)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : 7 * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach)
    (template : VariableRunTemplate T.family M base h0) (hpad : padding ≤ h0) (hmargin : padding ≤ margin) :
    ∀ i level, level ∈ actualEndpointLevels F x 3 T.family.origin i →
      (padding : ℤ) ≤ |(runGeometryBox T.family.origin template.core).lower i - level| ∧
        (padding : ℤ) ≤ |(runGeometryBox T.family.origin template.core).upper i - level| := by
  have houter := T.assembled_endpoints_avoid_actual_levels owner howner hmesh hscale hreach hnormal
  apply template.core_endpoint_avoidance (fun i => actualEndpointLevels F x 3 T.family.origin i) hpad
  · intro i level hl
    have hp : (padding : ℤ) ≤ margin := by exact_mod_cast hmargin
    exact hp.trans (houter i level hl).1.le
  · intro i _ level hl
    have hp : (padding : ℤ) ≤ margin := by exact_mod_cast hmargin
    exact hp.trans (houter i level hl).2.le
  · intro i hi level hl
    obtain ⟨D, hD, hlevel⟩ := (mem_actualEndpointLevels F x 3 T.family.origin i level).mp hl
    have href := T.family.refinesIncidence_of_chart T.refinement (hchart hD)
    have hcount := template.active_variable i hi
    rcases hlevel with he | he
    · have h := T.family.variable_axis_endpoint_outside D href i hcount false
      simp only [Bool.false_eq_true, if_false] at h
      exact h.imp (fun h => by omega) (fun h => by omega)
    · have h := T.family.variable_axis_endpoint_outside D href i hcount true
      simp only [if_true] at h
      exact h.imp (fun h => by omega) (fun h => by omega)

end ContinuousRectangleTilings

end

/-!
# Endpoint padding for actual selected compact cores

The owner-domain and witness-chart hypotheses are derived from the real
joint fibre. A marking reach of seven coarse scales sees every endpoint
needed by the atomic-stratum construction. No four-plane junction is an
assumption of the padding theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem actual_local_family_owner_anchors {nearFactor gap reach margin : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (t : Offset (localCatalogueFamily F x R phase reach margin hexcl owner q).family.count) :
    periodicGridAnchor R phase ((localCatalogueFamily F x R phase reach margin hexcl owner q).lower + offsetVector t) ∈
      (F.boxAt x owner).cells := by
  have ht := (localCatalogueFamily F x R phase reach margin hexcl owner q).index_mem t
  have hI := (Finset.mem_filter.mp ht).1
  exact (mem_actualOwnerIndexDomain F x R phase owner _).mp hI

theorem actual_local_family_chart_contains_nearby {nearFactor gap reach margin : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hreach : 3 * F.scale ≤ reach) :
    nearbyAssignedBoxes F x 3 (localCatalogueFamily F x R phase reach margin hexcl owner q).family.origin ⊆
      localWitnessBoxes F x R phase reach owner := by
  let T := localCatalogueFamily F x R phase reach margin hexcl owner q
  have hzero := T.index_mem T.family.zeroIndex
  have hzeroI := (Finset.mem_filter.mp hzero).1
  have hoff : offsetVector T.family.zeroIndex = 0 := by
    funext i
    simp [offsetVector, AlignedAnchorClass.zeroIndex]
  have hlowerI : T.lower ∈ runGeometryCells (actualOwnerIndexDomain F x R phase owner) := by
    rw [hoff, add_zero] at hzeroI
    exact hzeroI
  have hzeroCube : (0 : Site 4) ∈ latticeCube 4 1 := (mem_latticeCube 0).mpr (by intro i; simp)
  have hProfile : T.lower ∈ ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner) := by
    simpa only [add_zero] using mem_ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner) hlowerI hzeroCube
  intro B hB
  obtain ⟨s, hs, hnear⟩ := nearbyAssignedBoxes_site_witness F x 3 T.family.origin hB
  have hn : CoordinateDistLE reach s (periodicGridAnchor R phase T.lower) := by
    rw [← T.origin_eq]
    exact hnear.mono hreach
  have hm := actualWitnessChart_complete (F.boxAt x) R phase reach
    (ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner)) hProfile hn
  simpa only [hs] using hm







end ContinuousRectangleTilings

end

/-!
# Directional holes for the original literal class runs

The lower normal endpoint is the bounded core's upper endpoint and the
upper normal endpoint is the assembled class endpoint. Actual source
padding therefore protects both. A positive protected face packet with
those literal endpoints inherits the complete directional hole predicate.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem VariableRunTemplate.rod_normal_lower {d M base h0 : ℕ} {C : AlignedAnchorClass d}
    (T : VariableRunTemplate C M base h0) (i : Fin d) :
    (T.rod i).lower i = (runGeometryBox C.origin T.core).upper i := by
  simp only [VariableRunTemplate.rod, runGeometryRod, runGeometryBox, Pi.add_apply, Pi.single_apply, if_true]

theorem VariableRunTemplate.rod_normal_upper {d M base h0 : ℕ} {C : AlignedAnchorClass d}
    (T : VariableRunTemplate C M base h0) (i : Fin d) :
    (T.rod i).upper i = C.assembledBox.upper i := by
  rw [T.rod_normal_length, T.rod_normal_lower]
  change C.origin i + (T.core i : ℤ) + ((M * T.tails i : ℕ) : ℤ) =
    C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ)
  rw [T.side_eq, Nat.cast_add]
  abel

theorem ActualAlignedFiber.original_run_actual_endpoint_avoidance
    {nearFactor gap reach margin meshBound M base h0 padding : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {R : Box 4} {phase : Offset R} {S : Finset (Site 4)} {chart : Finset (HalfOpenLatticeBox 4)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site 4)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hchart : nearbyAssignedBoxes F x 3 T.family.origin ⊆ chart)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : 7 * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach)
    (template : VariableRunTemplate T.family M base h0) (hpad : padding ≤ h0) (hmargin : padding ≤ margin) :
    ∀ i level, level ∈ actualEndpointLevels F x 3 T.family.origin i →
      (padding : ℤ) ≤ |(template.rod i).lower i - level| ∧
        (padding : ℤ) ≤ |(template.rod i).upper i - level| := by
  have hc := T.compact_core_actual_endpoint_avoidance owner howner hchart hmesh hscale hreach hnormal template hpad hmargin
  have ho := T.assembled_endpoints_avoid_actual_levels owner howner hmesh hscale hreach hnormal
  intro i level hl
  rw [template.rod_normal_lower, template.rod_normal_upper]
  have hp : (padding : ℤ) ≤ margin := by exact_mod_cast hmargin
  exact ⟨(hc i level hl).2, hp.trans (ho i level hl).2.le⟩



end ContinuousRectangleTilings

end

/-!
# Actual owner geometry of original run requests

Both face owners are in the radius-three chart of the negative owner's
lower corner. Every bottom-slice owner is in the core-origin endpoint atlas
when the bounded core fits that radius. This transfers the proved source
endpoint avoidance into literal normal boundary padding of route owners.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem VariableRunTemplate.bottom_owner_mem_nearby
    {nearFactor gap M base h0 : ℕ} {C : AlignedAnchorClass 4}
    (T : VariableRunTemplate C M base h0) (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (hM : 0 < M) (hcore : ∀ j, T.core j ≤ 3 * F.scale)
    (run : Fin 4) (hi : T.tails run ≠ 0) {D : HalfOpenLatticeBox 4}
    (hD : D ∈ actualCarrierSlots F x (runGeometryCells (literalSliceBox (T.rod run) run ((T.rod run).lower run)))) :
    D ∈ nearbyAssignedBoxes F x 3 C.origin := by
  have hheight : (T.rod run).lower run < (T.rod run).upper run := by
    rw [T.rod_normal_length]
    have hp : (0 : ℤ) < ((M * T.tails run : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hM (Nat.pos_of_ne_zero hi)
    omega
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hD
  have hz' := (mem_literalSliceBox (T.rod run) run ((T.rod run).lower run) ⟨le_rfl, hheight⟩ z).mp
    ((mem_runGeometryCells _ _).mp hz)
  have hnear : CoordinateDistLE (3 * F.scale) z C.origin := by
    intro j
    have hc : (T.core j : ℤ) ≤ 3 * (F.scale : ℤ) := by exact_mod_cast hcore j
    rw [abs_le]
    by_cases hj : j = run
    · subst j
      have heq := hz'.2
      rw [T.rod_normal_lower] at heq
      change z run = C.origin run + (T.core run : ℤ) at heq
      have hnonneg : (0 : ℤ) ≤ T.core run := Nat.cast_nonneg _
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      constructor <;> omega
    · have hh := hz'.1 j
      simp only [VariableRunTemplate.rod, runGeometryRod, runGeometryBox, Pi.add_apply,
        Pi.single_apply, hj, if_false, add_zero, Function.update_of_ne hj] at hh
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      constructor <;> omega
  exact he ▸ nearbyAssignedBoxes_mem F x 3 C.origin z hnear

theorem endpointBoundaryPadded_of_interval_avoidance (lo hi point : ℤ) (padding : ℕ)
    (hinside : lo ≤ point ∧ point ≤ hi)
    (hlo : (padding : ℤ) ≤ |point - lo|) (hhi : (padding : ℤ) ≤ |point - hi|) :
    EndpointBoundaryPadded lo hi (padding : ℤ) point := by
  refine ⟨Or.inr ?_, Or.inr ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hinside.1)] at hlo
    omega
  · rw [abs_of_nonpos (sub_nonpos.mpr hinside.2)] at hhi
    omega

theorem VariableRunTemplate.original_run_bottom_owner_padding
    {nearFactor gap M base h0 padding : ℕ} {C : AlignedAnchorClass 4}
    (T : VariableRunTemplate C M base h0) (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (hM : 0 < M) (hcore : ∀ j, T.core j ≤ 3 * F.scale)
    (run : Fin 4) (hi : T.tails run ≠ 0) {D : HalfOpenLatticeBox 4}
    (hD : D ∈ actualCarrierSlots F x (runGeometryCells (literalSliceBox (T.rod run) run ((T.rod run).lower run))))
    (hinterval : D.lower run ≤ (T.rod run).lower run ∧ (T.rod run).upper run ≤ D.upper run)
    (havoid : ∀ level, level ∈ actualEndpointLevels F x 3 C.origin run →
      (padding : ℤ) ≤ |(T.rod run).lower run - level| ∧
        (padding : ℤ) ≤ |(T.rod run).upper run - level|) :
    EndpointBoundaryPadded (D.lower run) (D.upper run) (padding : ℤ) ((T.rod run).lower run) ∧
      EndpointBoundaryPadded (D.lower run) (D.upper run) (padding : ℤ) ((T.rod run).upper run) := by
  have hnear := T.bottom_owner_mem_nearby F x hM hcore run hi hD
  have hlo : D.lower run ∈ actualEndpointLevels F x 3 C.origin run :=
    (mem_actualEndpointLevels F x 3 C.origin run _).mpr ⟨D, hnear, Or.inl rfl⟩
  have hhi : D.upper run ∈ actualEndpointLevels F x 3 C.origin run :=
    (mem_actualEndpointLevels F x 3 C.origin run _).mpr ⟨D, hnear, Or.inr rfl⟩
  have hlength : (T.rod run).lower run ≤ (T.rod run).upper run := by
    rw [T.rod_normal_length]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact ⟨endpointBoundaryPadded_of_interval_avoidance _ _ _ padding
      ⟨hinterval.1, hlength.trans hinterval.2⟩ (havoid _ hlo).1 (havoid _ hhi).1,
    endpointBoundaryPadded_of_interval_avoidance _ _ _ padding
      ⟨hinterval.1.trans hlength, hinterval.2⟩ (havoid _ hlo).2 (havoid _ hhi).2⟩

end ContinuousRectangleTilings

end

/-!
# Uniform normalized positive families for original run transfers

A genuine nonzero common-interval route edge and its actual negative owner
give the physical private packet. The original interval is unchanged; the
terminal hole uses the original designated run kind. Count is fixed from
the finite weight alphabet before the guard, coarse scale and positions.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem RelativeRunRouting.actual_signed_weight_mem_catalogue
    {nearFactor gap : ℕ} {P : Finset (Box 4)} {run : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P run M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F x source)
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (D E : Fin data.count) (negative : Bool) :
    signedRunTransfer negative ((data.routing F x source hreal).weight D E) ∈
      normalizedActualRunWeightCatalogue P run M A := by
  apply signed_normalizedActualRunWeightCatalogue_mem
  rw [data.routing_weight]
  exact hP.normalized_run_catalogue_closed run M A hMpos hM (Fin.removeNth run source) (data.weights_mem D E)

theorem RelativeRunRouting.actual_weight_ne_zero
    {nearFactor gap : ℕ} {P : Finset (Box 4)} {run : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P run M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F x source)
    (D E : Fin data.count) (hne : data.weight D E ≠ 0) :
    (data.routing F x source hreal).weight D E ≠ 0 := by
  rw [data.routing_weight]
  intro he
  apply hne
  apply chargeShift_injective (deleteAxisPalette P run) (Fin.removeNth run source)
  exact he.trans (map_zero _).symm



end ContinuousRectangleTilings

end

/-!
# Exact charge normalization of literal run transfers

A physical translation changes the normal interval start and the
transverse projected coefficient together. The complete face-owner
transfer therefore has a literal relative-coordinate formula, retaining
both owners and the original normal interval length.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem chargeShift_mk {d : ℕ} (P : Finset (Box d)) (g : Site d) (f : LaurentRing d) :
    chargeShift P g (Ideal.Quotient.mk (rectangleChargeIdeal P) f) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g * f) := by
  rw [map_mul]
  rfl

theorem site_normal_transverse_split (i : Fin 4) (g : Site 4) :
    g = Pi.single i (g i) + insertZeroSite i (Fin.removeNth i g) := by
  have hg : Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (g i) (Fin.removeNth i g) = g :=
    Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
  rw [insertNth_site_split] at hg
  exact hg.symm

theorem projectedExtrusionChargeMap_chargeShift (P : Finset (Box 4)) (i : Fin 4)
    (start : ℤ) (L : ℕ) (hL : ∀ R ∈ P, (R i : ℕ) ∣ L)
    (g : Site 4) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    chargeShift P g (projectedExtrusionChargeMap P i start L hL c) =
      projectedExtrusionChargeMap P i (start + g i) L hL
        (chargeShift (deleteAxisPalette P i) (Fin.removeNth i g) c) := by
  refine Quotient.inductionOn' c ?_
  intro f
  change chargeShift P g (projectedExtrusionChargeMap P i start L hL
      (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f)) =
    projectedExtrusionChargeMap P i (start + g i) L hL
      (chargeShift (deleteAxisPalette P i) (Fin.removeNth i g)
        (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f))
  have hm : chargeShift (deleteAxisPalette P i) (Fin.removeNth i g)
      (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f) =
      Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i))
        (latticeMonomial (Fin.removeNth i g) * f) := chargeShift_mk _ _ _
  rw [hm, projectedExtrusionChargeMap_mk, projectedExtrusionChargeMap_mk]
  simp only [map_mul, insertedLaurentCharge_monomial]
  have hg : Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) =
      (((chargeCoordinate P i) ^ (g i) : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) *
        Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (insertZeroSite i (Fin.removeNth i g))) := by
    calc
      _ = faceChargeMonomial P (Pi.single i (g i) + insertZeroSite i (Fin.removeNth i g)) :=
        congrArg (faceChargeMonomial P) (site_normal_transverse_split i g)
      _ = _ := by rw [faceChargeMonomial_add, faceChargeMonomial_axis]; rfl
  change Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) *
    (intervalFactorCharge (chargeCoordinate P i) start L * insertedLaurentCharge P i f) = _
  rw [hg]
  simp only [intervalFactorCharge, zpow_add, Units.val_mul]
  ring

theorem projectedRunChargeMap_chargeShift (P : Finset (Box 4)) (i : Fin 4) (M : ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (start : ℤ) (L : ℕ) (hML : M ∣ L)
    (g : Site 4) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    chargeShift P g (projectedRunChargeMap P i M hM start L hML c) =
      projectedRunChargeMap P i M hM (start + g i) L hML
        (chargeShift (deleteAxisPalette P i) (Fin.removeNth i g) c) :=
  projectedExtrusionChargeMap_chargeShift P i start L _ g c

theorem faceOwnerCharge_chargeShift_translate {P : Finset (Box 4)}
    (D E H : HalfOpenLatticeBox 4) (g : Site 4) (c : RectangleChargeRing P) :
    chargeShift P g (faceOwnerCharge D E H c) =
      faceOwnerCharge (D.translate g) (E.translate g) (H.translate g) (chargeShift P g c) := by
  have hinj (A B : HalfOpenLatticeBox 4) : A.translate g = B.translate g ↔ A = B :=
    (HalfOpenLatticeBox.translate_injective g).eq_iff
  simp only [faceOwnerCharge, hinj, map_add]
  split_ifs <;> simp only [map_neg, map_zero]

theorem normalize_literal_run_transfer (P : Finset (Box 4)) (i : Fin 4) (M : ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (start : ℤ) (L : ℕ) (hML : M ∣ L)
    (D E H : HalfOpenLatticeBox 4) (p : Site 4) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    chargeShift P (-p) (faceOwnerCharge D E (H.translate p) (projectedRunChargeMap P i M hM start L hML c)) =
      faceOwnerCharge (D.translate (-p)) (E.translate (-p)) H
        (projectedRunChargeMap P i M hM (start - p i) L hML
          (chargeShift (deleteAxisPalette P i) (Fin.removeNth i (-p)) c)) := by
  rw [faceOwnerCharge_chargeShift_translate, projectedRunChargeMap_chargeShift,
    HalfOpenLatticeBox.translate_neg_cancel]
  rfl

theorem normalize_run_transfer_from_relative_source (P : Finset (Box 4)) (i : Fin 4) (M : ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (relativeStart : ℤ) (L : ℕ) (hML : M ∣ L)
    (D E H : HalfOpenLatticeBox 4) (p sourceOffset : Site 4)
    (c : RectangleChargeRing (deleteAxisPalette P i)) :
    chargeShift P (-p) (faceOwnerCharge (D.translate p) (E.translate p) (H.translate p)
      (projectedRunChargeMap P i M hM ((p + sourceOffset) i + relativeStart) L hML
        (chargeShift (deleteAxisPalette P i) (Fin.removeNth i (p + sourceOffset)) c))) =
      faceOwnerCharge D E H
        (projectedRunChargeMap P i M hM (sourceOffset i + relativeStart) L hML
          (chargeShift (deleteAxisPalette P i) (Fin.removeNth i sourceOffset) c)) := by
  rw [normalize_literal_run_transfer]
  simp only [HalfOpenLatticeBox.translate_neg_cancel]
  have hstart : (p + sourceOffset) i + relativeStart - p i = sourceOffset i + relativeStart := by
    simp only [Pi.add_apply]
    omega
  have hsite : Fin.removeNth i (-p) + Fin.removeNth i (p + sourceOffset) = Fin.removeNth i sourceOffset := by
    funext j
    change -p (i.succAbove j) + (p (i.succAbove j) + sourceOffset (i.succAbove j)) = sourceOffset (i.succAbove j)
    omega
  rw [hstart, chargeShift_add, hsite]

end ContinuousRectangleTilings

end

/-!
# Literal original-run source targets determined by the complete finite key

The target uses the actual decoded owner pair and the selected relative
whole-class route. Normalization is proved from the physical route,
including source offset and interval start. Equality of retained tuple
lookups and actual candidate charts transports the entire source target.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}





theorem RunCandidateCoordinates.matches_selected_edge_unique {c : RunCandidateCoordinates R}
    {data : WholeClassRunTuple P R M base h0 A window N} {e f : ChosenDirectedRunEdge data}
    (he : c.MatchesSelectedEdge data e) (hf : c.MatchesSelectedEdge data f) : e = f := by
  apply chosenDirectedEdgeDescriptor_injective data c.source.lower
  exact Prod.ext (he.1.symm.trans hf.1)
    (Prod.ext (he.2.1.trans hf.2.1.symm) (he.2.2.1.trans hf.2.2.1.symm))





theorem relativeOriginalRunTarget_of_matches
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (c : RunCandidateCoordinates R) (data : WholeClassRunTuple P R M base h0 A window N)
    (hactive : c.IsChosenActiveEdge (some data)) (e : ChosenDirectedRunEdge data)
    (he : c.MatchesSelectedEdge data e) (H : HalfOpenLatticeBox 4) :
    relativeOriginalRunTarget hM negative c (some data) H =
      faceOwnerCharge c.toOwner c.fromOwner H
        (projectedRunChargeMap P e.axis M (fun C hC => hM C hC e.axis)
          (c.source.lower e.axis + (data.route e.axis e.active).region.lower e.axis)
          (M * data.template.tails e.axis) (dvd_mul_right M _)
          (chargeShift (deleteAxisPalette P e.axis) (Fin.removeNth e.axis c.source.lower)
            (signedRunTransfer negative ((data.route e.axis e.active).weight e.fromIndex e.toIndex)))) := by
  simp only [relativeOriginalRunTarget, dif_pos hactive]
  have heq : c.chosenSelectedEdge data hactive = e := c.matches_selected_edge_unique
    (c.exists_selected_edge data hactive).choose_spec he
  cases heq
  rfl

theorem normalized_actual_edge_eq_relativeOriginalRunTarget
    {nearFactor gap reach : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hreal : data.IsRealized F margin hexcl x (p + c.source.lower))
    (hactive : c.IsChosenActiveEdge (some data)) (e : ChosenDirectedRunEdge data)
    (he : c.MatchesSelectedEdge data e) (H : HalfOpenLatticeBox 4) :
    let source := p + c.source.lower
    let routing := (data.route e.axis e.active).routing F x source (hreal.2 e.axis e.active)
    chargeShift P (-p)
      (faceOwnerCharge (((data.route e.axis e.active).owner e.toIndex).translate source)
        (((data.route e.axis e.active).owner e.fromIndex).translate source) (H.translate p)
        (projectedRunChargeMap P e.axis M (fun C hC => hM C hC e.axis)
          (((data.route e.axis e.active).region.translate source).lower e.axis)
          (M * data.template.tails e.axis) (dvd_mul_right M _)
          (signedRunTransfer negative (routing.weight e.fromIndex e.toIndex)))) =
      relativeOriginalRunTarget hM negative c (some data) H := by
  dsimp only
  rw [relativeOriginalRunTarget_of_matches hM negative c data hactive e he H,
    RelativeRunRouting.routing_weight]
  have hsign (g : Site 3) (w : RectangleChargeRing (deleteAxisPalette P e.axis)) :
      signedRunTransfer negative (chargeShift (deleteAxisPalette P e.axis) g w) =
        chargeShift (deleteAxisPalette P e.axis) g (signedRunTransfer negative w) := by
    cases negative <;> simp only [signedRunTransfer, Bool.false_eq_true, if_false, if_true, map_neg]
  rw [hsign]
  have hfrom : ((data.route e.axis e.active).owner e.fromIndex).translate (p + c.source.lower) = c.fromOwner.translate p := by
    rw [← he.2.1, HalfOpenLatticeBox.translate_add]
  have hto : ((data.route e.axis e.active).owner e.toIndex).translate (p + c.source.lower) = c.toOwner.translate p := by
    rw [← he.2.2.1, HalfOpenLatticeBox.translate_add]
  rw [hfrom, hto]
  exact normalize_run_transfer_from_relative_source P e.axis M (fun C hC => hM C hC e.axis)
    ((data.route e.axis e.active).region.lower e.axis) (M * data.template.tails e.axis) (dvd_mul_right M _)
    c.toOwner c.fromOwner H p c.source.lower (signedRunTransfer negative ((data.route e.axis e.active).weight e.fromIndex e.toIndex))









end

end ContinuousRectangleTilings

end

/-!
# Actual request vectors equal their source-relative targets

Both request equivalences preserve the literal signed physical vector.
The exact relative target therefore returns that vector after translating
back from the real request anchor.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4)



theorem RunCandidateCoordinates.matches_selected_edge_of_descriptor
    (c : RunCandidateCoordinates R) (data : WholeClassRunTuple P R M base h0 A window N)
    (hactive : c.IsChosenActiveEdge (some data)) (e : ChosenDirectedRunEdge data)
    (p : Site 4) (hk : c.kind = e.axis.succ)
    (hf : ((data.route e.axis e.active).owner e.fromIndex).translate (p + c.source.lower) = c.fromOwner.translate p)
    (ht : ((data.route e.axis e.active).owner e.toIndex).translate (p + c.source.lower) = c.toOwner.translate p)
    (hn : (data.route e.axis e.active).weight e.fromIndex e.toIndex ≠ 0) :
    c.MatchesSelectedEdge data e := by
  refine ⟨hk, ?_, ?_, hn, ?_⟩
  · apply HalfOpenLatticeBox.translate_injective p
    change (((data.route e.axis e.active).owner e.fromIndex).translate c.source.lower).translate p = c.fromOwner.translate p
    rw [HalfOpenLatticeBox.translate_add]
    exact hf
  · apply HalfOpenLatticeBox.translate_injective p
    change (((data.route e.axis e.active).owner e.toIndex).translate c.source.lower).translate p = c.toOwner.translate p
    rw [HalfOpenLatticeBox.translate_add]
    exact ht
  · obtain ⟨_, _, i, _, _, _, hki, _, _, _, hneg⟩ := hactive
    have hi : i = e.axis := by
      apply Fin.ext
      have he := congrArg Fin.val (hki.symm.trans hk)
      change i.val + 1 = e.axis.val + 1 at he
      omega
    simpa only [hi] using hneg

theorem run_request_equiv_represents {meshBound : ℕ}
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x) :
    ActiveRunRequestRepresentsEdge F margin selected x r
      (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r) :=
  (activeRequest_has_selected_nonzero_edge F margin selected x hexcl hvalid r).choose_spec

theorem original_request_vector_eq_target {meshBound : ℕ}
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x) (H : HalfOpenLatticeBox 4) :
    (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative H =
      chargeShift P r.1 (originalRunCodeTarget selected hM negative x r.1 r.2.val (H.translate (-r.1))) := by
  let e := runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r
  obtain ⟨c, hd, hsource, hphase, hrank, hdesc⟩ :=
    run_request_equiv_represents F margin selected x hexcl hmesh hreach hscale hvalid r
  have hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) = some e.data := by
    rw [← hsource, ← hphase, ← hrank]
    exact e.selected_eq
  have hactive : c.IsChosenActiveEdge (some e.data) := by
    obtain ⟨_, c', hd', ha⟩ := (mem_chosenActiveRunRequests_iff F margin selected x r.1 r.2.val).mp r.2.property
    have hec : c' = c := Option.some.inj (hd'.symm.trans hd)
    subst c'
    rw [hs] at ha
    exact ha
  have hreal : e.data.IsRealized F margin hexcl x (r.1 + c.source.lower) := by
    have hv := hvalid e.phase e.rank x e.source
    rw [e.selected_eq] at hv
    rw [← hsource]
    exact hv.1
  have hmatch : c.MatchesSelectedEdge e.data e.edge := by
    apply c.matches_selected_edge_of_descriptor e.data hactive e.edge r.1
    · exact (congrArg Prod.fst hdesc).symm
    · rw [← hsource]
      exact congrArg (fun k => k.2.1) hdesc
    · rw [← hsource]
      exact congrArg (fun k => k.2.2) hdesc
    · exact e.nonzero
  have hn := normalized_actual_edge_eq_relativeOriginalRunTarget F margin hexcl hM negative x r.1 c e.data
    hreal hactive e.edge hmatch (H.translate (-r.1))
  dsimp only at hn
  rw [RelativeRunRouting.routing_weight] at hn
  simp only [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero] at hn
  have ht := congrArg (chargeShift P r.1) hn
  rw [chargeShift_add, add_neg_cancel, chargeShift_zero] at ht
  simp only [originalRunCodeTarget, hd, hs]
  rw [← ht]
  unfold SelectedNonzeroRunEdgeIndex.ownerVector WholeClassRunTuple.physicalEdgeVector
  rw [hsource]

end

end ContinuousRectangleTilings

end

/-!
# Actual original-run owners inherit both literal endpoint guards

The selected whole class gives a common normal owner interval and actual
source endpoint avoidance. Every route owner is read back from the real
bottom-slice cover, so its literal normal endpoint padding is derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem NormalOwnerInvariant.owner_interval_of_bottom
    {nearFactor gap : ℕ} {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} (h : NormalOwnerInvariant F x B i)
    (hheight : B.lower i < B.upper i) {D : HalfOpenLatticeBox 4}
    (hD : D ∈ actualCarrierSlots F x (runGeometryCells (literalSliceBox B i (B.lower i)))) :
    D.lower i ≤ B.lower i ∧ B.upper i ≤ D.upper i := by
  obtain ⟨z, hz, hzD⟩ := Finset.mem_image.mp hD
  have hz' := (mem_literalSliceBox B i (B.lower i) ⟨le_rfl, hheight⟩ z).mp ((mem_runGeometryCells _ _).mp hz)
  have hlo := F.boxAt_contains x z i
  rw [hzD, hz'.2] at hlo
  let u := Function.update z i (B.upper i - 1)
  have hu : u ∈ B.cells := mem_box_normal_update B hz'.1 i _ (by omega)
  have he : F.boxAt x u = D := (h z hz'.1 u hu (by
    intro j hj
    simp only [u, Function.update_of_ne hj])).symm.trans hzD
  have hhi := F.boxAt_contains x u i
  rw [he] at hhi
  have hui : u i = B.upper i - 1 := Function.update_self _ _ _
  rw [hui] at hhi
  exact ⟨hlo.1, by omega⟩

theorem RelativeRunRouting.physical_bottom_owner_mem
    {nearFactor gap M A window N : ℕ} {P : Finset (Box 4)} {i : Fin 4}
    (data : RelativeRunRouting P i M A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (source : Site 4)
    (hreal : data.IsRealized F x source) (v : Fin data.count) :
    (data.owner v).translate source ∈ actualCarrierSlots F x
      (runGeometryCells (literalSliceBox (data.region.translate source) i ((data.region.translate source).lower i))) := by
  have h := hreal.choose_spec.2
  have hm : (data.owner v).translate source ∈ Finset.univ.image (fun v => (data.owner v).translate source) :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  rw [← h] at hm
  change (data.owner v).translate source ∈ actualCarrierSlots F x
    (runGeometryCells (literalSliceBox (data.region.translate source) i (source i + data.region.lower i)))
  rw [literalSliceBox_translate, runGeometryCells_translate_image]
  exact hm

theorem WholeClassRunTuple.actual_run_owner_padding
    {nearFactor gap reach margin meshBound M base h0 A window N padding : ℕ}
    {P : Finset (Box 4)} {R : Box 4}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : 7 * F.scale ≤ reach) (hmarginScale : margin ≤ F.scale)
    (hMpos : 0 < M) (hcore : base + M + h0 ≤ 3 * F.scale)
    (hpad : padding ≤ h0) (hmargin : padding ≤ margin)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (v : Fin (data.route i hi).count) :
    let B := (data.route i hi).region.translate source
    let D := ((data.route i hi).owner v).translate source
    EndpointBoundaryPadded (D.lower i) (D.upper i) (padding : ℤ) (B.lower i) ∧
      EndpointBoundaryPadded (D.lower i) (D.upper i) (padding : ℤ) (B.upper i) := by
  dsimp only
  obtain ⟨phase, label, _, _, hfamily⟩ := hreal.1
  obtain ⟨template, hcoreEq, htailEq, hrod⟩ := data.template.exists_of_eq_translate hfamily
  let T := localCatalogueFamily F x R phase reach margin (hexcl x phase) source label
  have hreachMesh : 2 * meshBound ≤ reach := by nlinarith
  have hnormal : margin + meshBound + 1 ≤ reach := by have hp := F.scale_pos; nlinarith
  have hcoreBound (j : Fin 4) : template.core j ≤ 3 * F.scale := by
    rw [hcoreEq]
    exact (Nat.le_of_lt (data.template.bounds j).2.1).trans hcore
  have hactive : template.tails i ≠ 0 := by simpa only [htailEq] using hi
  have hregion : (data.route i hi).region.translate source = template.rod i := by
    rw [data.rod_eq i hi, hrod i]
  have hbottom := (data.route i hi).physical_bottom_owner_mem F x source (hreal.2 i hi) v
  rw [hregion] at hbottom
  have hstable := actual_variable_run_normalOwnerInvariant F x R phase reach margin (hexcl x phase)
    source label hmesh hreachMesh template i hactive
  have hheight : (template.rod i).lower i < (template.rod i).upper i := by
    rw [← hregion]
    have hh := (data.route i hi).region_positive i
    change source i + (data.route i hi).region.lower i < source i + (data.route i hi).region.upper i
    omega
  have hinterval := hstable.owner_interval_of_bottom hheight hbottom
  have havoid := T.original_run_actual_endpoint_avoidance source
    (actual_local_family_owner_anchors F x R phase (hexcl x phase) source label)
    (actual_local_family_chart_contains_nearby F x R phase (hexcl x phase) source label (by omega))
    hmesh hscale hreach hnormal template hpad hmargin
  have hp := template.original_run_bottom_owner_padding F x hMpos hcoreBound i hactive hbottom hinterval (havoid i)
  rw [hregion]
  exact hp

end ContinuousRectangleTilings

end

/-!
# Positive families for every actual original-run request

The actual selected edge fixes both physical owners and its unchanged
normal interval. Genuine source padding supplies the terminal endpoint
guards. A uniform finite weight alphabet chooses the packet count before
the physical guard and positions, and the reserved run decoration fixes
its actual private slot.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_actual_original_run_request_family_p2mProof_c619a8a9dfaa
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (terminal g0 a A : ℕ)
    (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ K : ℕ, ∀ {nearFactor gap extent pitch clearance colors G B0 reach margin meshBound base h0 window N components : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4)
      (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
      (selected : WholeClassSelectorFamily P R (augmentedRoutingPeriod g0 terminal) base h0 A window N)
      (_hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
      (x : FreeBinaryShift 4) (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x)
      (negative : Bool) (color : ℕ → ℕ)
      (_hcolorBound : ∀ k ∈ jointPalettePotentialRequests F R reach margin components (actualCoarseChartBound 4 3) x r.1,
        color k < colors),
      (∀ j, (R j : ℕ) ≤ meshBound) → meshBound ≤ F.scale →
      7 * F.scale ≤ reach → margin ≤ F.scale →
      base + augmentedRoutingPeriod g0 terminal + h0 ≤ 3 * F.scale → g0 ≤ h0 → g0 ≤ margin →
      18 ≤ nearFactor → a * augmentedRoutingPeriod g0 terminal ≤ extent →
      a * augmentedRoutingPeriod g0 terminal ≤ gap → 2 * clearance + (3 * colors) * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 → g0 ≤ G → G ≤ clearance →
      a * augmentedRoutingPeriod g0 terminal + G ≤ gap → paletteTubeRadius (3 * colors) pitch clearance + G ≤ gap →
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance,
        T.carrierCount ≤ K ∧
        (∀ center ∈ T.centers, ∀ i, r.1 i + center i ∈ actualEndpointLevels F x 8 r.1 i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          U.slot = 3 * color (decoratedPaletteCode r.2.val
            (Sum.inr (Sum.inl ()) : JointPaletteDecoration components (actualCoarseChartBound 4 3))) + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x r.1 terminal g0 B0 G ∧
        ∀ H, T.positiveRegion.normalizedVector F x r.1 H = originalRunCodeTarget selected hM negative x r.1 r.2.val H := by
  have hMg : 0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg0 ht
  have haxis (i : Fin 4) := hP.exists_normalized_original_run_family i terminal g0 a hg0 ht ha haM hM
    (normalizedActualRunWeightCatalogue P i (augmentedRoutingPeriod g0 terminal) A)
  choose K gen using haxis
  refine ⟨∑ i, K i, ?_⟩
  intro nf gap extent pitch clearance colors G B0 reach margin meshBound base h0 window N components
    F R hexcl selected hvalid x r negative color hcolorBound hmesh hscale hreach hmarginScale hcore hpad hmargin
    hfactor hextent hsmall hroom hpitch hB0 hG hGclear hcut hgap
  have hreachMesh : 2 * meshBound ≤ reach := by nlinarith
  have hmeshScale : ∀ j, (R j : ℕ) ≤ F.scale := fun j => (hmesh j).trans hscale
  let e := runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreachMesh hmeshScale hvalid r
  obtain ⟨c, hd, hsource, hphase, hrank, hdesc⟩ :=
    run_request_equiv_represents F margin selected x hexcl hmesh hreachMesh hmeshScale hvalid r
  have hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) = some e.data := by
    rw [← hsource, ← hphase, ← hrank]
    exact e.selected_eq
  have hactive : c.IsChosenActiveEdge (some e.data) := by
    obtain ⟨_, c', hd', ha⟩ := (mem_chosenActiveRunRequests_iff F margin selected x r.1 r.2.val).mp r.2.property
    have hec : c' = c := Option.some.inj (hd'.symm.trans hd)
    subst c'
    rw [hs] at ha
    exact ha
  have hreal : e.data.IsRealized F margin hexcl x e.source := by
    have hv := hvalid e.phase e.rank x e.source
    rw [e.selected_eq] at hv
    exact hv.1
  have hf : ((e.data.route e.edge.axis e.edge.active).owner e.edge.fromIndex).translate e.source = c.fromOwner.translate r.1 :=
    congrArg (fun k => k.2.1) hdesc
  have ht' : ((e.data.route e.edge.axis e.edge.active).owner e.edge.toIndex).translate e.source = c.toOwner.translate r.1 :=
    congrArg (fun k => k.2.2) hdesc
  have hmatch : c.MatchesSelectedEdge e.data e.edge := by
    apply c.matches_selected_edge_of_descriptor e.data hactive e.edge r.1
    · exact (congrArg Prod.fst hdesc).symm
    · rw [← hsource]; exact hf
    · rw [← hsource]; exact ht'
    · exact e.nonzero
  let data := e.data.route e.edge.axis e.edge.active
  let B := data.region.translate e.source
  let owner := fun v : Fin data.count => (data.owner v).translate e.source
  let route := data.routing F x e.source (hreal.2 e.edge.axis e.edge.active)
  have hn : route.weight e.edge.fromIndex e.edge.toIndex ≠ 0 :=
    data.actual_weight_ne_zero F x e.source (hreal.2 e.edge.axis e.edge.active) _ _ e.nonzero
  have hnegative : NegativeOwnerAtZero e.edge.axis ((owner e.edge.fromIndex).translate (-r.1))
      ((owner e.edge.toIndex).translate (-r.1)) := by
    change NegativeOwnerAtZero e.edge.axis
      ((((e.data.route e.edge.axis e.edge.active).owner e.edge.fromIndex).translate e.source).translate (-r.1))
      ((((e.data.route e.edge.axis e.edge.active).owner e.edge.toIndex).translate e.source).translate (-r.1))
    rw [hf, ht', HalfOpenLatticeBox.translate_neg_cancel, HalfOpenLatticeBox.translate_neg_cancel]
    exact hmatch.2.2.2.2
  let L := augmentedRoutingPeriod g0 terminal * e.data.template.tails e.edge.axis
  have hLpos : 0 < L := Nat.mul_pos hMg (Nat.pos_of_ne_zero e.edge.active)
  have hend : B.upper e.edge.axis = B.lower e.edge.axis + (L : ℤ) := by
    have hh := e.data.template.rod_normal_length e.edge.axis
    rw [← e.data.rod_eq e.edge.axis e.edge.active] at hh
    change e.source e.edge.axis + data.region.upper e.edge.axis =
      e.source e.edge.axis + data.region.lower e.edge.axis + (L : ℤ)
    dsimp only [data, L]
    omega
  let weight := signedRunTransfer negative (route.weight e.edge.fromIndex e.edge.toIndex)
  have hw := data.actual_signed_weight_mem_catalogue F x e.source (hreal.2 e.edge.axis e.edge.active) hP hMg hM
    e.edge.fromIndex e.edge.toIndex negative
  have hnweight := normalizedActualRunWeightCatalogue_neg_closed P e.edge.axis (augmentedRoutingPeriod g0 terminal) A hw
  have hpD := e.data.actual_run_owner_padding F x hexcl e.source hreal hmesh hscale hreach hmarginScale
    hMg hcore hpad hmargin e.edge.axis e.edge.active e.edge.fromIndex
  have hpE := e.data.actual_run_owner_padding F x hexcl e.source hreal hmesh hscale hreach hmarginScale
    hMg hcore hpad hmargin e.edge.axis e.edge.active e.edge.toIndex
  have hcode := (mem_chosenActiveRunRequests_iff F margin selected x r.1 r.2.val).mp r.2.property |>.1
  let request := decoratedPaletteCode r.2.val (Sum.inr (Sum.inl ()) : JointPaletteDecoration components (actualCoarseChartBound 4 3))
  have hrequest : request ∈ jointPalettePotentialRequests F R reach margin components (actualCoarseChartBound 4 3) x r.1 :=
    mem_jointPalettePotentialRequests F R reach margin x r.1 hcode _
  let slot := privateSlotForRequest _ color colors hcolorBound ⟨request, hrequest⟩
  have hKi : K e.edge.axis ≤ ∑ i, K i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hpitchi : (K e.edge.axis : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hKi) (Nat.cast_nonneg _)).trans hpitch
  obtain ⟨T, hTcount, hTreal, hTmeta, hTslot, hTphysical, hTvector⟩ :=
    gen e.edge.axis F x r.1 B owner route e.edge.fromIndex e.edge.toIndex hn hnegative weight hw hnweight
      L (dvd_mul_right _ _) hLpos hend slot hfactor hextent hsmall hroom hpitchi hB0 hG hGclear hcut hgap hpD hpE 3
  refine ⟨T, hTcount.trans hKi, hTreal, ?_, hTslot, hTphysical, ?_⟩
  · intro U hU
    obtain ⟨hproper, hslot, hguard⟩ := hTmeta U hU
    refine ⟨hproper, by rw [hslot]; exact slot.isLt, hguard, ?_⟩
    exact hslot
  · intro H
    change chargeShift P (-r.1) (actualCarrierVector F x P (T.positiveRegion.atAnchor r.1) (H.translate r.1)) = _
    rw [hTvector]
    dsimp only [weight, route]
    rw [RelativeRunRouting.routing_weight]
    change chargeShift P (-r.1) (e.ownerVector hM negative (H.translate r.1)) = _
    have hh := original_request_vector_eq_target F margin selected x hexcl hmesh hreachMesh hmeshScale hvalid hM negative r (H.translate r.1)
    simp only [HalfOpenLatticeBox.translate_neg_cancel] at hh
    rw [hh, chargeShift_cancel]

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_actual_original_run_request_family_p2mProof_c619a8a9dfaa := @ContinuousRectangleTilings.exists_actual_original_run_request_family_p2mProof_c619a8a9dfaa
