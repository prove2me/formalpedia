-- Prove2me | Definitions.hex_b6.hex_21.Def_RectangleTilingsActualAlignedFiberTransport
-- name    : RectangleTilingsActualAlignedFiberTransport
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:23:25.1568+00:00
-- url     : https://prove2.me/theorems/b6215367-8fe7-5bf2-8a98-b4513ac20b7d
-- title:
--   RectangleTilingsActualAlignedFiberTransport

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
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_47.hex_55.Def_RectangleTilingsActualCarrierClasses
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_c8.hex_fd.Def_RectangleTilingsMacroFatness

/-!
# Transport of aligned families attached to an actual joint fibre

The fibre fixes the index rectangle. The local marked class at its lower
corner fixes the common carrier shape. These identify the aligned family
independently of the choices made to construct its witness.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace AlignedAnchorClass

/-- Translate the origins of every copy without changing its index. -/
def translate {d : ℕ} (C : AlignedAnchorClass d) (g : Site d) : AlignedAnchorClass d :=
  { C with origin := g + C.origin }

@[simp]
theorem translate_copyBox {d : ℕ} (C : AlignedAnchorClass d) (g : Site d)
    (t : Offset C.count) : (C.translate g).copyBox t = (C.copyBox t).translate g := by
  apply HalfOpenLatticeBox.ext <;> funext i <;>
    simp only [copyBox, copyAnchor, translate, runGeometryBox, HalfOpenLatticeBox.translate,
      Pi.add_apply] <;> abel

@[simp]
theorem translate_assembledBox {d : ℕ} (C : AlignedAnchorClass d) (g : Site d) :
    (C.translate g).assembledBox = C.assembledBox.translate g := by
  apply HalfOpenLatticeBox.ext
  · rfl
  · funext i
    exact add_assoc _ _ _



theorem eq_of_fields {d : ℕ} {C D : AlignedAnchorClass d}
    (ho : C.origin = D.origin) (hs : C.step = D.step)
    (hf : C.fringe = D.fringe) (hc : C.count = D.count) : C = D := by
  cases C
  cases D
  cases ho
  cases hs
  cases hf
  cases hc
  rfl

end AlignedAnchorClass

private theorem runGeometryCells_inj_of_positive {d : ℕ} {A B : HalfOpenLatticeBox d}
    (hA : ∀ i, A.lower i < A.upper i) (hB : ∀ i, B.lower i < B.upper i)
    (h : runGeometryCells A = runGeometryCells B) : A = B := by
  have hmem {u : Site d} : u ∈ A.cells ↔ u ∈ B.cells := by
    rw [← mem_runGeometryCells, h, mem_runGeometryCells]
  have lower_mem (C : HalfOpenLatticeBox d) (hC : ∀ i, C.lower i < C.upper i) :
      C.lower ∈ C.cells := fun i => ⟨le_rfl, hC i⟩
  have top_mem (C : HalfOpenLatticeBox d) (hC : ∀ i, C.lower i < C.upper i) :
      (fun i => C.upper i - 1) ∈ C.cells := by
    intro i
    change C.lower i ≤ C.upper i - 1 ∧ C.upper i - 1 < C.upper i
    have hi := hC i
    omega
  apply HalfOpenLatticeBox.ext
  · funext i
    exact le_antisymm ((hmem.mpr (lower_mem B hB)) i).1 ((hmem.mp (lower_mem A hA)) i).1
  · funext i
    have hi := ((hmem.mp (top_mem A hA)) i).2
    have hj := ((hmem.mpr (top_mem B hB)) i).2
    change A.upper i - 1 < B.upper i at hi
    change B.upper i - 1 < A.upper i at hj
    omega

namespace ActualAlignedFiber

variable {d : ℕ} {mark mark' : Site d → Fin d → Prop} {R : Box d}
  {phase phase' : Offset R} {S S' : Finset (Site d)}
  {chart chart' : Finset (HalfOpenLatticeBox d)}

/-- The translated joint fibre determines its new lower corner and the
unchanged copy count, for arbitrary aligned witnesses on both sides. -/
theorem index_data_of_image
    (T : ActualAlignedFiber mark R phase S chart)
    (U : ActualAlignedFiber mark' R phase' S' chart') (c : Site d)
    (hS : S' = S.image (fun u => c + u)) :
    U.lower = c + T.lower ∧ U.family.count = T.family.count := by
  let A := runGeometryBox T.lower (fun i => (T.family.count i : ℕ))
  let B := runGeometryBox U.lower (fun i => (U.family.count i : ℕ))
  have hA : S = runGeometryCells A := T.index_cells.trans (runGeometryCells_eq_offsetCells _ _).symm
  have hB : S' = runGeometryCells B := U.index_cells.trans (runGeometryCells_eq_offsetCells _ _).symm
  have hAB : runGeometryCells B = runGeometryCells (A.translate c) := by
    rw [← hB, hS, hA, runGeometryCells_translate_image]
  have hboxes := runGeometryCells_inj_of_positive
    (A := B) (B := A.translate c) (fun i => by
      change U.lower i < U.lower i + (U.family.count i : ℤ)
      exact lt_add_of_pos_right _ (by exact_mod_cast (U.family.count i).property))
    (fun i => by
      change c i + T.lower i < c i + (T.lower i + (T.family.count i : ℤ))
      have hi : (0 : ℤ) < (T.family.count i : ℤ) := by
        exact_mod_cast (T.family.count i).property
      omega) hAB
  have hlo : U.lower = c + T.lower := congrArg HalfOpenLatticeBox.lower hboxes
  refine ⟨hlo, ?_⟩
  funext i
  apply Subtype.ext
  have hi := congrFun (congrArg HalfOpenLatticeBox.upper hboxes) i
  change U.lower i + (U.family.count i : ℤ) = c i + (T.lower i + (T.family.count i : ℤ)) at hi
  have hli := congrFun hlo i
  change U.lower i = c i + T.lower i at hli
  change (U.family.count i : ℕ) = (T.family.count i : ℕ)
  omega

private theorem offsetVector_zeroIndex {C : AlignedAnchorClass d} :
    offsetVector C.zeroIndex = 0 := by
  funext i
  rfl

private theorem shape_contains_iff (T : ActualAlignedFiber mark R phase S chart) (w : Site d) :
    T.shape.Contains w ↔ MacroMergeEquivalent mark T.lower (T.lower + w) := by
  have h := T.copy_class T.family.zeroIndex (T.lower + w)
  rw [offsetVector_zeroIndex, add_zero, macroIndexBlock_contains_translate_iff] at h
  simpa only [add_sub_cancel_left] using h

/-- Only the marked class at the lower corner is needed to identify
the common index shape. -/
theorem shape_eq_of_class_transport
    (T : ActualAlignedFiber mark R phase S chart)
    (U : ActualAlignedFiber mark' R phase' S' chart') (c : Site d)
    (hlower : U.lower = c + T.lower)
    (hclass : ∀ w, MacroMergeEquivalent mark' (c + T.lower) (c + (T.lower + w)) ↔
      MacroMergeEquivalent mark T.lower (T.lower + w)) :
    U.shape = T.shape := by
  have hmem (w : Site d) : U.shape.Contains w ↔ T.shape.Contains w := by
    rw [U.shape_contains_iff, T.shape_contains_iff, hlower, add_assoc, hclass]
  have top_mem (B : MacroIndexBlock d) (h : B.Contains 0) : B.Contains B.upper :=
    fun i => ⟨(h i).1.trans (h i).2, le_rfl⟩
  have zero_mem {m : Site d → Fin d → Prop} {ph : Offset R} {D : Finset (Site d)}
      {W : Finset (HalfOpenLatticeBox d)} (V : ActualAlignedFiber m R ph D W) :
      V.shape.Contains 0 := by
    rw [V.shape_contains_iff, add_zero]
    exact MacroMergeEquivalent.refl _ _
  have htop : U.shape.upper = T.shape.upper := by
    funext i
    exact le_antisymm (((hmem _).mp (top_mem _ (zero_mem U))) i).2
      (((hmem _).mpr (top_mem _ (zero_mem T))) i).2
  have hbot : U.shape.lower = T.shape.lower := U.shape_lower.trans T.shape_lower.symm
  exact MacroIndexBlock.mk.injEq _ _ _ _ |>.mpr ⟨hbot, htop⟩

/-- The physical fringe is one mesh step per retained index in the common
shape, so it too is fixed by the actual fibre data. -/
theorem fringe_eq_shape_width (T : ActualAlignedFiber mark R phase S chart) (i : Fin d) :
    (T.family.fringe i : ℤ) = (T.shape.upper i + 1) * (R i : ℤ) := by
  have h := congrFun (congrArg HalfOpenLatticeBox.upper (T.copy_box T.family.zeroIndex)) i
  rw [offsetVector_zeroIndex, add_zero] at h
  change T.family.origin i + ((T.family.zeroIndex i).val : ℤ) * (T.family.step i : ℤ) +
      (T.family.fringe i : ℤ) =
    offsetVector phase i + (T.lower i + T.shape.upper i + 1) * (R i : ℤ) at h
  rw [T.origin_eq] at h
  change offsetVector phase i + T.lower i * (R i : ℤ) + 0 * (T.family.step i : ℤ) +
      (T.family.fringe i : ℤ) =
    offsetVector phase i + (T.lower i + T.shape.upper i + 1) * (R i : ℤ) at h
  linarith only [h, show (T.lower i + T.shape.upper i + 1) * (R i : ℤ) =
    T.lower i * (R i : ℤ) + (T.shape.upper i + 1) * (R i : ℤ) by ring]

/-- Arbitrarily constructed witnesses for a transported fibre induce the
same aligned family up to its literal physical translation. -/
theorem family_eq_translate_of_class_transport
    (T : ActualAlignedFiber mark R phase S chart)
    (g : Site d)
    (U : ActualAlignedFiber mark' R (translateRunPhase R g phase) S' chart')
    (hS : S' = S.image (fun u => translateRunIndexCarry R g phase + u))
    (hclass : ∀ w,
      MacroMergeEquivalent mark' (translateRunIndexCarry R g phase + T.lower)
        (translateRunIndexCarry R g phase + (T.lower + w)) ↔
      MacroMergeEquivalent mark T.lower (T.lower + w)) :
    U.family = T.family.translate g := by
  obtain ⟨hlower, hcount⟩ := T.index_data_of_image U _ hS
  have hshape := T.shape_eq_of_class_transport U _ hlower hclass
  apply AlignedAnchorClass.eq_of_fields
  · rw [U.origin_eq, hlower, add_comm (translateRunIndexCarry R g phase) T.lower,
      periodicGridAnchor_translateRunPhase]
    exact congrArg (g + ·) T.origin_eq.symm
  · exact U.step_eq.trans T.step_eq.symm
  · change U.family.fringe = T.family.fringe
    funext i
    apply Subtype.ext
    have hU := U.fringe_eq_shape_width i
    rw [hshape, ← T.fringe_eq_shape_width] at hU
    exact Int.ofNat_inj.mp hU
  · exact hcount

/-- Agreement of the finitely many marks within one index step of the
old lower corner suffices for equality of the translated families. -/
theorem family_eq_translate_of_local_marks
    (T : ActualAlignedFiber mark R phase S chart)
    (g : Site d)
    (U : ActualAlignedFiber mark' R (translateRunPhase R g phase) S' chart')
    (hS : S' = S.image (fun u => translateRunIndexCarry R g phase + u))
    (hmark : MarkedPlaneExclusion mark) (hmark' : MarkedPlaneExclusion mark')
    (hloc : ∀ u, CoordinateDistLE 1 T.lower u → ∀ i,
      mark' (translateRunIndexCarry R g phase + u) i ↔ mark u i) :
    U.family = T.family.translate g := by
  let c := translateRunIndexCarry R g phase
  apply T.family_eq_translate_of_class_transport g U hS
  intro w
  rw [← macroMergeEquivalent_pullback_iff]
  exact (macroMergeEquivalent_iff_of_local_marks hmark (hmark'.pullback c)
    T.lower (fun u hu i => (hloc u hu i).symm) (T.lower + w)).symm

end ActualAlignedFiber

/-- Numerical ranks identify labels within a fixed pair of cut sets. -/
theorem jointLabelRankCode_injective {d : ℕ} {markCuts incidenceCuts : Fin d → Finset ℤ} :
    Function.Injective (@jointLabelRankCode d markCuts incidenceCuts) := by
  intro a b h
  apply Prod.ext
  · funext i
    apply Fin.ext
    exact congrFun (congrArg Prod.fst h) i
  · funext i
    apply Fin.ext
    exact congrFun (congrArg Prod.snd h) i

abbrev actualOwnerJointIndexFiber {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (owner : Site d)
    (label : ActualOwnerJointLabel F x R phase reach margin owner) : Finset (Site d) :=
  jointAnchorFiber (actualOwnerIndexDomain F x R phase owner)
    (ownerMarkCuts F x R phase reach margin (actualOwnerIndexDomain F x R phase owner))
    (ownerIncidenceCuts (localWitnessBoxes F x R phase reach owner) R phase) label.val

/-- Matching actual labels in matching normalized charts give exactly
translated finite joint fibres, including the translated domain boundary. -/
theorem actualOwnerJointIndexFiber_transport {d nearFactor gap L S reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (R : Box d) (phase : Offset R) (margin : ℕ) (owner : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (howner : CoordinateDistLE S owner p) (hL : reach + 4 * F.scale + S ≤ L)
    (label : ActualOwnerJointLabel F x R phase reach margin owner)
    (label' : ActualOwnerJointLabel F y R (translateRunPhase R (q-p) phase) reach margin (q-p+owner))
    (hlabel : jointLabelRankCode label'.val = jointLabelRankCode label.val) :
    actualOwnerJointIndexFiber F y R (translateRunPhase R (q-p) phase) reach margin (q-p+owner) label' =
      (actualOwnerJointIndexFiber F x R phase reach margin owner label).image
        (fun u => translateRunIndexCarry R (q-p) phase + u) := by
  classical
  let g := q-p
  let c := translateRunIndexCarry R g phase
  have hb := normalizedCoarseChartCode_site_transport F he (howner.mono (by omega))
  have hdom := actualOwnerIndexDomain_transport F x y R phase g owner hb
  have hmem (u : Site d) :
      c + u ∈ actualOwnerJointIndexFiber F y R (translateRunPhase R g phase) reach margin (g+owner) label' ↔
        u ∈ actualOwnerJointIndexFiber F x R phase reach margin owner label := by
    simp only [actualOwnerJointIndexFiber, jointAnchorFiber, Finset.mem_filter]
    apply and_congr
    · rw [hdom, runGeometryCells_translate_image, Finset.mem_image]
      exact ⟨fun ⟨v, hv, heq⟩ => (add_left_cancel heq) ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩
    · rw [← jointLabelRankCode_injective.eq_iff, ← jointLabelRankCode_injective.eq_iff]
      change (ownerJointRankCode F y R (translateRunPhase R g phase) reach margin
        (g+owner) (c+u) = jointLabelRankCode label'.val) ↔
        ownerJointRankCode F x R phase reach margin owner u = jointLabelRankCode label.val
      rw [ownerJointRankCode_transport_of_normalized_code F he R phase margin owner hmesh howner hL u, hlabel]
  ext v
  change v ∈ actualOwnerJointIndexFiber F y R (translateRunPhase R g phase) reach margin (g+owner) label' ↔
    v ∈ (actualOwnerJointIndexFiber F x R phase reach margin owner label).image (fun u => c + u)
  have hv : c + (v-c) = v := by abel
  rw [← hv, hmem, Finset.mem_image]
  exact ⟨fun h => ⟨v-c, h, rfl⟩, fun ⟨u, hu, hu'⟩ => (add_left_cancel hu') ▸ hu⟩

/-- The selected local catalogue's family is fixed by its chart and
label rank. The conclusion holds despite the catalogue's choice of witness. -/
theorem localCatalogueFamily_transport {d nearFactor gap L S reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (R : Box d) (phase : Offset R) (margin : ℕ) (owner : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (howner : CoordinateDistLE S owner p) (hL : reach + 4 * F.scale + S ≤ L)
    (hx : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hy : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt y) R (translateRunPhase R (q-p) phase) reach margin))
    (label : ActualOwnerJointLabel F x R phase reach margin owner)
    (label' : ActualOwnerJointLabel F y R (translateRunPhase R (q-p) phase) reach margin (q-p+owner))
    (hlabel : jointLabelRankCode label'.val = jointLabelRankCode label.val) :
    (localCatalogueFamily F y R (translateRunPhase R (q-p) phase) reach margin hy (q-p+owner) label').family =
      (localCatalogueFamily F x R phase reach margin hx owner label).family.translate (q-p) := by
  let T := localCatalogueFamily F x R phase reach margin hx owner label
  let U := localCatalogueFamily F y R (translateRunPhase R (q-p) phase) reach margin hy (q-p+owner) label'
  apply T.family_eq_translate_of_local_marks (q-p) U
    (actualOwnerJointIndexFiber_transport F he R phase margin owner hmesh howner hL label label' hlabel) hx hy
  intro u hu i
  have hT : T.lower ∈ runGeometryCells (actualOwnerIndexDomain F x R phase owner) := by
    have h := T.index_mem T.family.zeroIndex
    rw [ActualAlignedFiber.offsetVector_zeroIndex, add_zero] at h
    exact (Finset.mem_filter.mp h).1
  have hd := (coordinateDistLE_iff_sub_mem_cube u T.lower).mp hu.symm
  have horig : u ∈ ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner) := by
    simpa only [show T.lower + (u-T.lower) = u by abel] using
      mem_ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner) hT hd
  exact actual_owner_marks_transport_of_normalized_code F he R phase margin owner hmesh howner hL horig i

end ContinuousRectangleTilings


