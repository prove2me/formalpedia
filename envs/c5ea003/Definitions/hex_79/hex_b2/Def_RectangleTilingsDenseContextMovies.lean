-- Prove2me | Definitions.hex_79.hex_b2.Def_RectangleTilingsDenseContextMovies
-- name    : RectangleTilingsDenseContextMovies
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:37:44.263702+00:00
-- url     : https://prove2.me/theorems/79b2d23b-861b-550e-bc17-28332a774536
-- title:
--   RectangleTilingsDenseContextMovies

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_e4.hex_14.Def_RectangleTilingsDenseDispersalStages
import Definitions.hex_a9.hex_3a.Def_RectangleTilingsParticleTransportStages
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_6e.hex_3a.Def_RectangleTilingsDenseDispersalPlan
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_63.hex_e4.Def_RectangleTilingsProtectedDenseTransport
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_02.hex_e7.Def_RectangleTilingsParticleTransportPlan
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! # Dense transfer with an unchanged external sparse boundary -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.DenseContextMovies

open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages DenseDispersalPlan DenseDispersalStages
open scoped Classical

theorem agrees_append_right {a : ℕ} (F : Boundary a) {S T : Boundary a} (h : S.Agrees T)
    (hs : Disjoint F.footprints S.footprints) (ht : Disjoint F.footprints T.footprints) :
    (F.append S hs).Agrees (F.append T ht) := by
  refine ⟨by change F.anchors ∪ S.anchors = F.anchors ∪ T.anchors; rw [h.1], ?_⟩
  intro p hp
  change (if p ∈ F.anchors then F.height p else S.height p) =
    if p ∈ F.anchors then F.height p else T.height p
  by_cases hf : p ∈ F.anchors
  · simp only [if_pos hf]
  · rw [if_neg hf, if_neg hf]
    have hs' : p ∈ S.anchors := (Finset.mem_union.mp hp).resolve_left hf
    exact h.2 p hs'

theorem append_assoc_agrees {a : ℕ} (F S T : Boundary a)
    (hST : Disjoint S.footprints T.footprints) (hFST : Disjoint F.footprints (S.append T hST).footprints)
    (hFS : Disjoint F.footprints S.footprints) (hFST' : Disjoint (F.append S hFS).footprints T.footprints) :
    (F.append (S.append T hST) hFST).Agrees ((F.append S hFS).append T hFST') := by
  refine ⟨?_, ?_⟩
  · change F.anchors ∪ (S.anchors ∪ T.anchors) = (F.anchors ∪ S.anchors) ∪ T.anchors
    exact (Finset.union_assoc _ _ _).symm
  · intro p _
    change (if p ∈ F.anchors then F.height p else if p ∈ S.anchors then S.height p else T.height p) =
      if p ∈ F.anchors ∪ S.anchors then (if p ∈ F.anchors then F.height p else S.height p) else T.height p
    by_cases hf : p ∈ F.anchors <;> by_cases hs : p ∈ S.anchors <;> simp [hf, hs]

variable {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2}

structure Geometry (C : ℕ) {p : Site 2} {a M S : ℕ} (E : PeelingOrder occupied axis)
    (K : ParkedTargets E p a M S) (fixed : Boundary a) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ) : Prop where
  moving : DenseDispersalStages.Geometry C E K base g N B₀
  fixedMargin : ∀ u ∈ fixed.anchors, BoundaryMargin a g base u
  fixedSeparated : ∀ u ∈ fixed.anchors, ∀ v ∈ fixed.anchors, u ≠ v →
    (square a u).SeparatedBy (square a v) (S : ℤ)
  parkingSeparated : ∀ i, ∀ u ∈ fixed.anchors, (square a (K.anchor i)).SeparatedBy (square a u) (S : ℤ)
  workspaceFixed : ∀ u ∈ fixed.anchors,
    (denseOutwardWorkspace (macroGridBox p a sizes) axis a S M).SeparatedBy (square a u) (S : ℤ)
  count : fixed.anchors.card + occupied.card + 1 ≤ N

theorem Geometry.mono {C D : ℕ} {p : Site 2} {a M S : ℕ} {E : PeelingOrder occupied axis}
    {K : ParkedTargets E p a M S} {fixed : Boundary a} {base : HalfOpenLatticeBox 2} {g N B₀ : ℕ}
    (G : Geometry C E K fixed base g N B₀) (h : D ≤ C) : Geometry D E K fixed base g N B₀ :=
  { G with moving := G.moving.mono h }

theorem carrier_nested_workspace (p : Site 2) (a S M : ℕ) (sizes : Box 2) (axis : Fin 2) :
    (macroGridBox p a sizes).IsNestedIn (denseOutwardWorkspace (macroGridBox p a sizes) axis a S M) := by
  intro j
  have hord : (macroGridBox p a sizes).lower j ≤ (macroGridBox p a sizes).upper j := by
    change p j ≤ p j + ((a * (sizes j : ℕ) : ℕ) : ℤ)
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  by_cases hj : j = axis
  · subst j
    simpa [denseOutwardWorkspace, HalfOpenLatticeBox.axisSlab] using
      (show (macroGridBox p a sizes).lower axis ≤ (macroGridBox p a sizes).lower axis ∧
        (macroGridBox p a sizes).lower axis ≤ (macroGridBox p a sizes).upper axis ∧
        (macroGridBox p a sizes).upper axis ≤
          (macroGridBox p a sizes).upper axis + (max a S : ℕ) + (a : ℤ) + (M : ℤ)
        from ⟨le_rfl, hord, by omega⟩)
  · simpa only [denseOutwardWorkspace, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using
      (show (macroGridBox p a sizes).lower j ≤ (macroGridBox p a sizes).lower j ∧
        (macroGridBox p a sizes).lower j ≤ (macroGridBox p a sizes).upper j ∧
        (macroGridBox p a sizes).upper j ≤ (macroGridBox p a sizes).upper j from ⟨le_rfl, hord, le_rfl⟩)

variable {C : ℕ} {p : Site 2} {a M S : ℕ} {E : PeelingOrder occupied axis}
  {K : ParkedTargets E p a M S} {fixed : Boundary a} {base : HalfOpenLatticeBox 2} {g N B₀ : ℕ}

theorem Geometry.fixed_carrier_clear (G : Geometry C E K fixed base g N B₀) (u : Site 2) (hu : u ∈ fixed.anchors) :
    (macroGridBox p a sizes).SeparatedBy (square a u) (S : ℤ) :=
  (G.workspaceFixed u hu).subbox_left (carrier_nested_workspace p a S M sizes axis)

theorem Geometry.fixed_disjoint_carrier (G : Geometry C E K fixed base g N B₀) :
    Disjoint fixed.footprints (macroGridBox p a sizes).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨v, hv', huv⟩ := Finset.mem_biUnion.mp hu
  exact Finset.disjoint_left.mp ((G.fixed_carrier_clear v hv').disjoint_finsetCells (Int.natCast_nonneg _)) hv huv

theorem Geometry.fixed_disjoint_parking (G : Geometry C E K fixed base g N B₀) (i : Fin occupied.card) :
    Disjoint fixed.footprints (square a (K.anchor i)).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨v, hv', huv⟩ := Finset.mem_biUnion.mp hu
  exact Finset.disjoint_left.mp ((G.parkingSeparated i v hv').disjoint_finsetCells (Int.natCast_nonneg _)) hv huv

theorem Geometry.fixed_disjoint_pose (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) (t : ℕ) : Disjoint fixed.footprints (pose E K ha height t).footprints := by
  rw [pose, Boundary.ofIndexed_footprints]
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
  change u ∈ (square a (poseAnchor E K t i)).finsetCells at hv
  by_cases hi : i.val < t
  · rw [poseAnchor, if_pos hi] at hv
    exact Finset.disjoint_left.mp (G.fixed_disjoint_parking i) hu hv
  · rw [poseAnchor, if_neg hi] at hv
    exact Finset.disjoint_left.mp G.fixed_disjoint_carrier hu (dense_square_subset_carrier E p a ha i hv)

theorem Geometry.fixed_disjoint_stable (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) (t : Fin occupied.card) :
    Disjoint fixed.footprints (stable E K ha height t).footprints := by
  rw [stable, Boundary.ofIndexed_footprints]
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
  apply Finset.disjoint_left.mp (G.fixed_disjoint_pose ha height t.val) hu
  rw [pose, Boundary.ofIndexed_footprints]
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩

theorem Geometry.fixed_disjoint_parkedBoundary (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) (t : ℕ) : Disjoint fixed.footprints (parkedBoundary E K ha height t).footprints := by
  rw [parkedBoundary, Boundary.ofIndexed_footprints]
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.disjoint_left.mp (G.fixed_disjoint_parking i) hu hv

def wholePose (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) (t : ℕ) : Boundary a :=
  fixed.append (pose E K ha height t) (G.fixed_disjoint_pose ha height t)

def foreignPrefix (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) (t : ℕ) : Boundary a :=
  fixed.append (parkedBoundary E K ha height t) (G.fixed_disjoint_parkedBoundary ha height t)





theorem wholePose_inventory {C : ℕ} {p : Site 2} {a S : ℕ} (M : ℕ+)
    {E : PeelingOrder occupied axis} {K : ParkedTargets E p a (M : ℕ) S}
    {fixed : Boundary a} {base : HalfOpenLatticeBox 2} {g N B₀ : ℕ}
    (G : Geometry C E K fixed base g N B₀) (ha : 0 < a) (height : Offset sizes → ℕ) (t : ℕ) :
    (wholePose G ha height t).inventory M = fixed.inventory M + (pose E K ha height t).inventory M :=
  Boundary.append_inventory _ _ ha M _

theorem wholePose_inventory_preserved {C : ℕ} {p : Site 2} {a S : ℕ} (M : ℕ+)
    {E : PeelingOrder occupied axis} {K : ParkedTargets E p a (M : ℕ) S}
    {fixed : Boundary a} {base : HalfOpenLatticeBox 2} {g N B₀ : ℕ}
    (G : Geometry C E K fixed base g N B₀) (ha : 0 < a) (height : Offset sizes → ℕ) (s t : ℕ) :
    (wholePose G ha height s).inventory M = (wholePose G ha height t).inventory M := by
  rw [wholePose_inventory, wholePose_inventory, pose_inventory_preserved E M K ha height s t]



theorem Geometry.fixed_disjoint_macroSubset (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (I : Finset (Offset sizes)) (height : Offset sizes → ℕ) :
    Disjoint fixed.footprints (Boundary.macroSubset p a ha sizes I height).footprints := by
  rw [Boundary.macroSubset_footprints]
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨o, _, hv⟩ := Finset.mem_biUnion.mp hv
  apply Finset.disjoint_left.mp G.fixed_disjoint_carrier hu
  rw [macroCellBox_eq_regularCell p a ha sizes] at hv
  exact regularBoxCell_subset _ _ ha (macroGrid_thick p a sizes) _ hv

def denseBoundary (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) : Boundary a :=
  fixed.append (Boundary.macroSubset p a ha sizes occupied height) (G.fixed_disjoint_macroSubset ha occupied height)

def sparseBoundary (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) : Boundary a := foreignPrefix G ha height occupied.card

theorem wholePose_start_agrees (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) : (wholePose G ha height 0).Agrees (denseBoundary G ha height) :=
  agrees_append_right fixed (pose_start_agrees_dense E K ha height)
    (G.fixed_disjoint_pose ha height 0) (G.fixed_disjoint_macroSubset ha occupied height)

theorem wholePose_finish_agrees (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) : (wholePose G ha height occupied.card).Agrees (sparseBoundary G ha height) :=
  agrees_append_right fixed (pose_finish_agrees_parked E K ha height)
    (G.fixed_disjoint_pose ha height occupied.card) (G.fixed_disjoint_parkedBoundary ha height occupied.card)

theorem external_single_pose_agrees {a : ℕ} (F S T A U : Boundary a)
    (hSA : Disjoint S.footprints A.footprints) (hTA : Disjoint T.footprints A.footprints)
    (hFS : Disjoint F.footprints S.footprints) (hFA : Disjoint F.footprints A.footprints)
    (hFU : Disjoint F.footprints U.footprints)
    (hT : T.Agrees (F.append S hFS)) (hU : (S.append A hSA).Agrees U) :
    (T.append A hTA).Agrees (F.append U hFU) := by
  have hFSA : Disjoint F.footprints (S.append A hSA).footprints := by
    rw [Boundary.footprints_append]
    exact Finset.disjoint_union_right.mpr ⟨hFS, hFA⟩
  have hFSA' : Disjoint (F.append S hFS).footprints A.footprints := by
    rw [Boundary.footprints_append]
    exact Finset.disjoint_union_left.mpr ⟨hFA, hSA⟩
  exact agrees_trans (agrees_append hT hTA hFSA')
    (agrees_trans (agrees_symm (append_assoc_agrees F S A hSA hFSA hFS hFSA'))
      (agrees_append_right F hU hFSA hFU))

theorem stationary_of_margins {C a S g : ℕ} (X : Boundary a) (base : HalfOpenLatticeBox 2)
    (ha : C ≤ a) (hg : C ≤ g) (hs : 6 * C ≤ S)
    (hbase : ∀ j, (C : ℤ) ≤ base.upper j - base.lower j)
    (hm : ∀ u ∈ X.anchors, BoundaryMargin a g base u)
    (hsep : ∀ u ∈ X.anchors, ∀ v ∈ X.anchors, u ≠ v → (square a u).SeparatedBy (square a v) (S : ℤ)) :
    StationaryGeometry C base X.anchors (square a) := by
  have ha' : (C : ℤ) ≤ a := by exact_mod_cast ha
  have hg' : (C : ℤ) ≤ g := by exact_mod_cast hg
  have hs' : 6 * (C : ℤ) ≤ S := by exact_mod_cast hs
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu j
    have h := hm u hu j
    change base.lower j ≤ u j ∧ u j ≤ u j + (a : ℤ) ∧ u j + a ≤ base.upper j
    constructor
    · omega
    · constructor <;> omega
  · intro u _ j
    change (C : ℤ) ≤ u j + (a : ℤ) - u j
    omega
  · intro u hu j
    right
    have h := hm u hu j
    change (C : ℤ) ≤ u j - base.lower j
    omega
  · intro u hu j
    right
    have h := hm u hu j
    change (C : ℤ) ≤ base.upper j - (u j + (a : ℤ))
    omega
  · intro u hu v hv hne
    exact (hsep u hu v hv hne).lower_gap hs'

theorem extend_carrier_geometry {C a : ℕ} {base B : HalfOpenLatticeBox 2} {Y X : Boundary a}
    (hG : StageGeometry C base Y.anchors (square a) B)
    (hX : StationaryGeometry C base X.anchors (square a))
    (hclear : ∀ u ∈ X.anchors, B.SeparatedBy (square a u) (6 * (C : ℤ))) :
    StageGeometry C base X.anchors (square a) B := by
  refine ⟨hX.baseThick, ?_, hX.thick, ?_, ?_, ?_⟩
  · intro tag ht
    cases tag
    · exact hG.nested none (by simp [holeTags])
    · exact hX.nested _ (by simpa [holeTags] using ht)
  · intro tag ht j
    cases tag
    · exact hG.lowerGap none (by simp [holeTags]) j
    · exact hX.lowerGap _ (by simpa [holeTags] using ht) j
  · intro tag ht j
    cases tag
    · exact hG.upperGap none (by simp [holeTags]) j
    · exact hX.upperGap _ (by simpa [holeTags] using ht) j
  · intro u hu v hv hne
    cases u with
    | none =>
      cases v with
      | none => exact (hne rfl).elim
      | some v => exact hclear v (by simpa [holeTags] using hv)
    | some u =>
      cases v with
      | none => exact ParticleTransportPlan.separated_symm (hclear u (by simpa [holeTags] using hu))
      | some v =>
        exact hX.separated u (by simpa [holeTags] using hu) v
          (by simpa [holeTags] using hv) (fun he => hne (congrArg some he))

theorem Geometry.foreign_margin (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) (t : ℕ) (u : Site 2) (hu : u ∈ (foreignPrefix G ha height t).anchors) :
    BoundaryMargin a g base u := by
  rcases Finset.mem_union.mp hu with hu | hu
  · exact G.fixedMargin u hu
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact G.moving.parkedMargin i

theorem Geometry.foreign_separated (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) (t : ℕ) (u : Site 2) (hu : u ∈ (foreignPrefix G ha height t).anchors)
    (v : Site 2) (hv : v ∈ (foreignPrefix G ha height t).anchors) (hne : u ≠ v) :
    (square a u).SeparatedBy (square a v) (S : ℤ) := by
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact G.fixedSeparated u hu v hv hne
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    exact ParticleTransportPlan.separated_symm (G.parkingSeparated i u hu)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact G.parkingSeparated i v hv
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact K.separated i j (fun he => hne (congrArg K.anchor he))

theorem Geometry.foreign_geometry (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) (hM : 0 < M) (t : ℕ) :
    StageGeometry C base (foreignPrefix G ha height t).anchors (square a) (macroGridBox p a sizes) := by
  have hG := DenseDispersalStages.carrier_geometry E K ha height G.moving hM t
  have hstatic := stationary_of_margins (foreignPrefix G ha height t) base G.moving.squareSize
    (by have := G.moving.gap; omega) (G.moving.gap.trans G.moving.gap_le) hG.baseThick
    (G.foreign_margin ha height t) (G.foreign_separated ha height t)
  apply extend_carrier_geometry hG hstatic
  intro u hu
  have hCS : 6 * (C : ℤ) ≤ S := by exact_mod_cast G.moving.gap.trans G.moving.gap_le
  rcases Finset.mem_union.mp hu with hu | hu
  · exact (G.fixed_carrier_clear u hu).lower_gap hCS
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact (ParticleTransportPlan.separated_symm (K.clearCarrier i)).lower_gap hCS

theorem Geometry.context_agrees (G : Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (height : Offset sizes → ℕ) (t : Fin occupied.card)
    (hf : Disjoint (foreignPrefix G ha height t.val).footprints
      (Boundary.macroSubset p a ha sizes (remaining E (t.val + 1)) height).footprints) :
    ((foreignPrefix G ha height t.val).append
      (Boundary.macroSubset p a ha sizes (remaining E (t.val + 1)) height) hf).Agrees
      (fixed.append (stable E K ha height t) (G.fixed_disjoint_stable ha height t)) := by
  obtain ⟨hPD, hs⟩ := stable_agrees_parked_dense E K ha height t
  have hFD : Disjoint fixed.footprints
      (Boundary.macroSubset p a ha sizes (remaining E (t.val + 1)) height).footprints := by
    rw [Boundary.macroSubset_footprints]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨o, ho, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ho
    exact Finset.disjoint_left.mp G.fixed_disjoint_carrier hu (dense_square_subset_carrier E p a ha i hv)
  have hFP := G.fixed_disjoint_parkedBoundary ha height t.val
  have hFPD : Disjoint fixed.footprints
      ((parkedBoundary E K ha height t.val).append
        (Boundary.macroSubset p a ha sizes (remaining E (t.val + 1)) height) hPD).footprints := by
    rw [Boundary.footprints_append]
    exact Finset.disjoint_union_right.mpr ⟨hFP, hFD⟩
  exact agrees_symm (agrees_trans (agrees_append_right fixed hs (G.fixed_disjoint_stable ha height t) hFPD)
    (append_assoc_agrees fixed (parkedBoundary E K ha height t.val)
      (Boundary.macroSubset p a ha sizes (remaining E (t.val + 1)) height) hPD hFPD hFP hf))

theorem square_subset_of_margin {a g : ℕ} {base : HalfOpenLatticeBox 2} {p : Site 2}
    (hm : BoundaryMargin a g base p) : (square a p).finsetCells ⊆ base.finsetCells := by
  intro u hu
  apply (base.mem_finsetCells_iff u).mpr
  intro j
  have h := hm j
  have hu' := ((square a p).mem_finsetCells_iff u).mp hu j
  change p j ≤ u j ∧ u j < p j + (a : ℤ) at hu'
  constructor <;> omega

theorem exists_context_step_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied axis)
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a) (fixed : Boundary a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ)
        (G : Geometry C E K fixed base g N B₀) (H : ℕ),
      (M : ℕ) ∣ H → 4 * (M : ℕ) ≤ H →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      (∀ u ∈ fixed.anchors, fixed.height u ≤ H) →
      ∀ (start : ℤ) (t : Fin occupied.card), ∃ U V : Boundary a,
        PositiveBoundaryStage P base.finsetCells (wholePose G ha height t.val) U ∅ start (6 * H) ∧
        PhaseMatched (M : ℕ) U (wholePose G ha height (t.val + 1)) ∧
        PositiveBoundaryStage P base.finsetCells (wholePose G ha height (t.val + 1)) V ∅ start (6 * H) ∧
        PhaseMatched (M : ℕ) V (wholePose G ha height t.val) := by
  obtain ⟨C, hC, hmove⟩ := exists_protected_macro_parking_stage_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM p a S E K ha fixed height base g N B₀ G H hMH h4H hh hfixed start t
  let foreign := foreignPrefix G ha height t.val
  let I := remaining E (t.val + 1)
  let source := E.offset t
  let low := height source
  let high := H - low
  have hsrc := selected_extreme E t
  have hlh := hh source (E.enumeration t).property
  have hsum : low + high = H := by dsimp [low, high]; omega
  have hlow : C ≤ low := G.moving.period.trans hlh.1
  have hhigh : C ≤ high := by dsimp [high]; have := G.moving.period; omega
  have hfitFixed : fixed.Fits base.finsetCells H :=
    fun u hu => ⟨hfixed u hu, square_subset_of_margin (G.fixedMargin u hu)⟩
  have hfitPark : (parkedBoundary E K ha height t.val).Fits base.finsetCells H := by
    apply Boundary.ofIndexed_fits
    intro i _
    exact ⟨by have := hh (E.offset i) (E.enumeration i).property; omega,
      square_subset_of_margin (G.moving.parkedMargin i)⟩
  have hforeign : foreign.Fits base.finsetCells H :=
    Boundary.fits_append ha (G.fixed_disjoint_parkedBoundary ha height t.val) hfitFixed hfitPark
  have hcount : (holeTags foreign.anchors).card ≤ N := by
    have hcardPark : (parkedBoundary E K ha height t.val).anchors.card ≤ occupied.card := by
      change ((parkedIndices occupied t.val).map _).card ≤ occupied.card
      rw [Finset.card_map, parkedIndices_card _ (by omega)]
      exact t.isLt.le
    have hcard : foreign.anchors.card ≤ fixed.anchors.card + occupied.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hcardPark _)
    simpa only [holeTags, Finset.card_cons, Finset.card_map] using
      (show foreign.anchors.card + 1 ≤ N by have := G.count; omega)
  have hprotected (u : Site 2) (hu : u ∈ foreign.anchors) :
      (denseOutwardWorkspace (macroGridBox p a sizes) axis a S (M : ℕ)).SeparatedBy (square a u) (S : ℤ) := by
    rcases Finset.mem_union.mp hu with hu | hu
    · exact G.workspaceFixed u hu
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
      exact G.moving.workspaceClear i
  have hparkclear (tag : Option (Site 2)) (htag : tag ∈ holeTags foreign.anchors) :
      (square a (K.anchor t)).SeparatedBy (taggedHole (macroGridBox p a sizes) (square a) tag) (S : ℤ) := by
    cases tag with
    | none => exact K.clearCarrier t
    | some u =>
      have hu : u ∈ foreign.anchors := by simpa [holeTags] using htag
      rcases Finset.mem_union.mp hu with hu | hu
      · exact G.parkingSeparated t u hu
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
        have hit := (Finset.mem_filter.mp hi).2
        exact K.separated t i (fun he => by subst i; omega)
  obtain ⟨hf, hi, ho, hforward, hreverse⟩ := hmove (M : ℕ) hM base a ha foreign p sizes axis I source height
    g S N B₀ low high start (K.anchor t) G.moving.period G.moving.squareSize hlow hhigh
    (by simpa only [hsum] using hMH) G.moving.gap G.moving.gap_le G.moving.isolation
    (G.foreign_geometry ha height M.pos t.val) G.moving.workspaceOut
    (fun j _ => G.moving.carrierMargin j) hprotected hsrc.2.1 hsrc.2.2
    (by simpa only [hsum] using hforeign)
    (fun o ho => by have := hh o (remaining_subset E _ ho); omega) hcount G.moving.sideBound G.moving.carrierWidth
    (G.moving.parkedMargin t) (fun j => (K.residue t j).symm) G.moving.room hparkclear
  have htotal : H + 5 * H = 6 * H := by omega
  have htotal' : 5 * H + H = 6 * H := by omega
  simp only [hsum, htotal, htotal'] at hforward hreverse
  let context := foreign.append (Boundary.macroSubset p a ha sizes I height) hf
  have hcontext : context.Agrees (fixed.append (stable E K ha height t) (G.fixed_disjoint_stable ha height t)) :=
    G.context_agrees ha height t hf
  obtain ⟨hOld, hNew, hbefore, hafter⟩ := step_context_agrees E K ha height t
  have hFOld : Disjoint fixed.footprints (Boundary.single a (denseAnchor E p a t) low).footprints := by
    rw [Boundary.single_footprints]
    exact G.fixed_disjoint_carrier.mono_right (dense_square_subset_carrier E p a ha t)
  have hFNew : Disjoint fixed.footprints (Boundary.single a (K.anchor t) low).footprints := by
    rw [Boundary.single_footprints]
    exact G.fixed_disjoint_parking t
  have hbefore' : (context.append (Boundary.single a (denseAnchor E p a t) low) hi).Agrees
      (wholePose G ha height t.val) :=
    external_single_pose_agrees fixed (stable E K ha height t) context _ _ hOld hi
      (G.fixed_disjoint_stable ha height t) hFOld (G.fixed_disjoint_pose ha height t.val) hcontext hbefore
  have hafter' : (context.append (Boundary.single a (K.anchor t) low) ho).Agrees
      (wholePose G ha height (t.val + 1)) :=
    external_single_pose_agrees fixed (stable E K ha height t) context (Boundary.single a (K.anchor t) low) _ hNew ho
      (G.fixed_disjoint_stable ha height t) hFNew (G.fixed_disjoint_pose ha height (t.val + 1)) hcontext hafter
  have hemit : 5 * H - high = 4 * H + low := by dsimp [high]; omega
  have hmod : Nat.ModEq (M : ℕ) (5 * H - high) low := by
    rw [hemit]
    have hd : Nat.ModEq (M : ℕ) (4 * H) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hMH 4)
    simpa only [zero_add] using hd.add (Nat.ModEq.refl low)
  let U := (context.append (Boundary.single a (K.anchor t) (5 * H - high)) ho).shiftHeight H
  let V := (context.append (Boundary.single a (denseAnchor E p a t) low) hi).shiftHeight (5 * H)
  refine ⟨U, V, ?_, ?_, ?_, ?_⟩
  · exact ParticleTransportStages.PositiveBoundaryStage.of_agrees hforward hbefore' ⟨rfl, fun _ _ => rfl⟩
  · exact ((phase_append_single (b := 5 * H - high) (c := low) context (K.anchor t) ho ho hmod).shiftHeight_left hMH).trans
      (hafter'.phaseMatched _)
  · exact ParticleTransportStages.PositiveBoundaryStage.of_agrees hreverse hafter' ⟨rfl, fun _ _ => rfl⟩
  · exact (hbefore'.phaseMatched _).shiftHeight_left (dvd_mul_of_dvd_right hMH 5)

/-- Complete extraction and insertion with the same unchanged fixed
sparse context. Actual internal cuts are filled by phase-matched joins. -/
theorem exists_context_movies_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied axis)
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a) (fixed : Boundary a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ)
        (G : Geometry C E K fixed base g N B₀) (H : ℕ),
      (M : ℕ) ∣ H → 4 * (M : ℕ) ≤ H →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      (∀ u ∈ fixed.anchors, fixed.height u ≤ H) → 0 < occupied.card →
      ∀ start : ℤ, ∃ U V : Boundary a,
        PositiveBoundaryStage P base.finsetCells (wholePose G ha height 0) U ∅ start (occupied.card * (6 * H)) ∧
        PhaseMatched (M : ℕ) U (wholePose G ha height occupied.card) ∧
        PositiveBoundaryStage P base.finsetCells (wholePose G ha height occupied.card) V ∅ start (occupied.card * (6 * H)) ∧
        PhaseMatched (M : ℕ) V (wholePose G ha height 0) := by
  obtain ⟨Cm, hCm, hmove⟩ := exists_context_step_uniform_threshold (occupied := occupied) (axis := axis) hP
  obtain ⟨Cj, hjoin⟩ := exists_rebased_movie_uniform_threshold hP
  refine ⟨max Cm Cj, hCm.trans_le (Nat.le_max_left _ _), ?_⟩
  intro M hM p a S E K ha fixed height base g N B₀ G H hMH h4H hh hfixed hn start
  have Gm := G.mono (Nat.le_max_left Cm Cj)
  have hja : Cj ≤ a := (Nat.le_max_right _ _).trans G.moving.squareSize
  have hf (j : ℕ) (hj : j < occupied.card) : ∃ U : Boundary a,
      PositiveBoundaryStage P base.finsetCells (wholePose G ha height j) U ∅
        (start + ((j * (6 * H) : ℕ) : ℤ)) (6 * H) ∧
      PhaseMatched (M : ℕ) U (wholePose G ha height (j + 1)) := by
    obtain ⟨U, V, hstage, hphase, _, _⟩ := hmove M hM E K ha fixed height base g N B₀ Gm H hMH h4H hh hfixed
      (start + ((j * (6 * H) : ℕ) : ℤ)) ⟨j, hj⟩
    exact ⟨U, hstage, hphase⟩
  have hr (j : ℕ) (hj : j < occupied.card) : ∃ V : Boundary a,
      PositiveBoundaryStage P base.finsetCells (wholePose G ha height (occupied.card - j)) V ∅
        (start + ((j * (6 * H) : ℕ) : ℤ)) (6 * H) ∧
      PhaseMatched (M : ℕ) V (wholePose G ha height (occupied.card - (j + 1))) := by
    let s := reverseIndex occupied ⟨j, hj⟩
    obtain ⟨U, V, _, _, hstage, hphase⟩ := hmove M hM E K ha fixed height base g N B₀ Gm H hMH h4H hh hfixed
      (start + ((j * (6 * H) : ℕ) : ℤ)) s
    have hs : s.val + 1 = occupied.card - j := by dsimp [s, reverseIndex]; omega
    exact ⟨V, hs ▸ hstage, hphase⟩
  obtain ⟨U, hU, hpU⟩ := hjoin (M : ℕ) hM a base.finsetCells start (6 * H)
    (fun j => wholePose G ha height j) occupied.card hja (dvd_mul_of_dvd_right hMH 6) hn hf
  obtain ⟨V, hV, hpV⟩ := hjoin (M : ℕ) hM a base.finsetCells start (6 * H)
    (fun j => wholePose G ha height (occupied.card - j)) occupied.card hja (dvd_mul_of_dvd_right hMH 6) hn hr
  exact ⟨U, V, hU, hpU, by simpa only [Nat.sub_zero] using hV, by simpa only [Nat.sub_self] using hpV⟩

/-- Physical endpoint form, retaining the supplied fixed boundary as
the same literal context on both dense and sparse sides. -/
theorem exists_dense_context_movies_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied axis)
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a) (fixed : Boundary a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ)
        (G : Geometry C E K fixed base g N B₀) (H : ℕ),
      (M : ℕ) ∣ H → 4 * (M : ℕ) ≤ H →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      (∀ u ∈ fixed.anchors, fixed.height u ≤ H) → 0 < occupied.card →
      ∀ start : ℤ, ∃ U V : Boundary a,
        PositiveBoundaryStage P base.finsetCells (denseBoundary G ha height) U ∅ start (occupied.card * (6 * H)) ∧
        PhaseMatched (M : ℕ) U (sparseBoundary G ha height) ∧
        PositiveBoundaryStage P base.finsetCells (sparseBoundary G ha height) V ∅ start (occupied.card * (6 * H)) ∧
        PhaseMatched (M : ℕ) V (denseBoundary G ha height) := by
  obtain ⟨C, hC, hmovie⟩ := exists_context_movies_uniform_threshold (occupied := occupied) (axis := axis) hP
  refine ⟨C, hC, ?_⟩
  intro M hM p a S E K ha fixed height base g N B₀ G H hMH h4H hh hfixed hn start
  obtain ⟨U, V, hU, hpU, hV, hpV⟩ := hmovie M hM E K ha fixed height base g N B₀ G H hMH h4H hh hfixed hn start
  exact ⟨U, V, ParticleTransportStages.PositiveBoundaryStage.of_agrees hU (wholePose_start_agrees G ha height) ⟨rfl, fun _ _ => rfl⟩,
    hpU.trans ((wholePose_finish_agrees G ha height).phaseMatched _),
    ParticleTransportStages.PositiveBoundaryStage.of_agrees hV (wholePose_finish_agrees G ha height) ⟨rfl, fun _ _ => rfl⟩,
    hpV.trans ((wholePose_start_agrees G ha height).phaseMatched _)⟩

end ContinuousRectangleTilings.DenseContextMovies


