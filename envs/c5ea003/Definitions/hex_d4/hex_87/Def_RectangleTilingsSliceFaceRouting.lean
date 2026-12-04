-- Prove2me | Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
-- name    : RectangleTilingsSliceFaceRouting
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:56:53.068772+00:00
-- url     : https://prove2.me/theorems/d487cf38-5a3a-5430-ac74-86bb6c11b519
-- title:
--   RectangleTilingsSliceFaceRouting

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_47.hex_55.Def_RectangleTilingsActualCarrierClasses
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-!
# Literal transverse slice routing and common normal intervals

A genuinely variable axis of a refined aligned class is wholly contained
in every coarse slot it meets. Consequently owner labels are constant on
normal lines. This permits one projected face routing to be used through
the complete original normal interval, rather than independently choosing
a routing at each height.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def literalSliceBox {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (z : ℤ) :
    HalfOpenLatticeBox d := B.axisSlab i z (z + 1)

theorem mem_literalSliceBox {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (z : ℤ)
    (hz : B.lower i ≤ z ∧ z < B.upper i) (u : Site d) :
    u ∈ (literalSliceBox B i z).cells ↔ u ∈ B.cells ∧ u i = z := by
  constructor
  · intro hu
    have hui : z ≤ u i ∧ u i < z + 1 := by
      simpa only [literalSliceBox, HalfOpenLatticeBox.axisSlab, Function.update_self] using hu i
    have he : u i = z := by omega
    refine ⟨?_, he⟩
    intro j
    by_cases hji : j = i
    · subst j; simpa only [he] using hz
    · simpa only [literalSliceBox, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hji] using hu j
  · rintro ⟨hu, he⟩ j
    by_cases hji : j = i
    · subst j
      simp only [literalSliceBox, HalfOpenLatticeBox.axisSlab, Function.update_self]
      omega
    · simpa only [literalSliceBox, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hji] using hu j

theorem literalSliceBox_normal {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (z : ℤ)
    {u : Site d} (hu : u ∈ (literalSliceBox B i z).cells) : u i = z := by
  have h : z ≤ u i ∧ u i < z + 1 := by
    simpa only [literalSliceBox, HalfOpenLatticeBox.axisSlab, Function.update_self] using hu i
  omega

/-- A genuinely variable refined axis is entirely covered by every slot
that meets the assembled family, not merely by one of its grid copies. -/
theorem AlignedAnchorClass.variable_axis_assembled_covered {d : ℕ}
    (C : AlignedAnchorClass d) (D : HalfOpenLatticeBox d) (hrefine : C.RefinesIncidence D)
    (i : Fin d) (hcount : 1 < (C.count i : ℕ)) {z : Site d}
    (hzC : z ∈ C.assembledBox.cells) (hzD : z ∈ D.cells) :
    D.lower i ≤ C.assembledBox.lower i ∧ C.assembledBox.upper i ≤ D.upper i := by
  obtain ⟨t, hzt⟩ := C.exists_copyBox hzC
  have hoverlap : ∃ w : ℤ, C.copyAnchor t i ≤ w ∧
      w < C.copyAnchor t i + (C.fringe i : ℤ) ∧ D.lower i ≤ w ∧ w < D.upper i :=
    ⟨z i, (hzt i).1, (hzt i).2, (hzD i).1, (hzD i).2⟩
  have hzero := C.variable_axis_covered hrefine i hcount t hoverlap C.zeroIndex
  simp only [AlignedAnchorClass.copyAnchor, AlignedAnchorClass.zeroIndex,
    Nat.cast_zero, zero_mul, add_zero] at hzero
  let last : Offset C.count := Function.update C.zeroIndex i
    ⟨(C.count i : ℕ) - 1, by omega⟩
  have hlast := C.variable_axis_covered hrefine i hcount t hoverlap last
  have hval : ((last i).val : ℤ) = (C.count i : ℤ) - 1 := by
    simp only [last, Function.update_self]
    omega
  have hfull : C.fringe i = C.step i := by
    rcases C.stationary_or_full i with hone | hf
    · omega
    · exact hf
  change D.lower i ≤ C.origin i ∧ C.origin i +
    (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) ≤ D.upper i
  rw [Nat.cast_mul]
  constructor
  · exact hzero.1
  · change D.lower i ≤ C.origin i + ((last i).val : ℤ) * (C.step i : ℤ) ∧
      C.origin i + ((last i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) ≤ D.upper i at hlast
    rw [hval, ← hfull] at hlast
    nlinarith [hlast.2]

def NormalOwnerInvariant {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (B : HalfOpenLatticeBox d) (i : Fin d) : Prop :=
  ∀ u ∈ B.cells, ∀ v ∈ B.cells, (∀ j ≠ i, u j = v j) → F.boxAt x u = F.boxAt x v

theorem localCatalogueFamily_normalOwnerInvariant {d nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (i : Fin d)
    (hcount : 1 < ((localCatalogueFamily F x R phase reach margin hexcl owner q).family.count i : ℕ)) :
    NormalOwnerInvariant F x
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox i := by
  classical
  let T := localCatalogueFamily F x R phase reach margin hexcl owner q
  intro u hu v hv hrest
  have hslot : F.boxAt x u ∈ localWitnessBoxes F x R phase reach owner :=
    localCatalogueFamily_slots_subset F x R phase reach margin hexcl owner q hmesh hreach
      (Finset.mem_image.mpr ⟨u, (mem_runGeometryCells _ _).mpr hu, rfl⟩)
  have hcovered := T.family.variable_axis_assembled_covered (F.boxAt x u)
    (T.family.refinesIncidence_of_chart T.refinement hslot) i hcount hu (F.boxAt_contains x u)
  have hvSlot : v ∈ (F.boxAt x u).cells := by
    intro j
    by_cases hji : j = i
    · subst j
      have hvi := hv i
      exact ⟨hcovered.1.trans hvi.1, hvi.2.trans_le hcovered.2⟩
    · simpa only [← hrest j hji] using F.boxAt_contains x u j
  exact (F.boxAt_agrees_on_box x hvSlot).symm

theorem NormalOwnerInvariant.mono {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {B C : HalfOpenLatticeBox d} {i : Fin d} (h : NormalOwnerInvariant F x B i)
    (hCB : C.cells ⊆ B.cells) : NormalOwnerInvariant F x C i := by
  intro u hu v hv hrest
  exact h u (hCB hu) v (hCB hv) hrest

theorem NormalOwnerInvariant.slice_fragment_eq {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} (h : NormalOwnerInvariant F x B i)
    {a b : ℤ} (ha : B.lower i ≤ a ∧ a < B.upper i) (hb : B.lower i ≤ b ∧ b < B.upper i)
    (D : HalfOpenLatticeBox 4) :
    projectedRegionSlice i a (actualCarrierFragment F x (runGeometryCells B) D) =
      projectedRegionSlice i b (actualCarrierFragment F x (runGeometryCells B) D) := by
  classical
  have hmem (z : ℤ) (hz : B.lower i ≤ z ∧ z < B.upper i) (w : Site 3) :
      Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z w ∈ B.cells ↔
      ∀ j : Fin 3, B.lower (i.succAbove j) ≤ w j ∧ w j < B.upper (i.succAbove j) := by
    constructor
    · intro hw j
      simpa only [Fin.insertNth_apply_succAbove] using hw (i.succAbove j)
    · intro hw j
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
      · simpa only [Fin.insertNth_apply_same] using hz
      · simpa only [Fin.insertNth_apply_succAbove] using hw k
  ext w
  simp only [mem_projectedRegionSlice, actualCarrierFragment, Finset.mem_filter, mem_runGeometryCells]
  have hsame : Fin.insertNth (α := fun _ : Fin 4 => ℤ) i a w ∈ B.cells ↔
      Fin.insertNth (α := fun _ : Fin 4 => ℤ) i b w ∈ B.cells := (hmem a ha w).trans (hmem b hb w).symm
  constructor
  · rintro ⟨hw, hD⟩
    have hw' := hsame.mp hw
    refine ⟨hw', ?_⟩
    have he := h _ hw _ hw' (fun j hj => by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [Fin.insertNth_apply_succAbove])
    exact he.symm.trans hD
  · rintro ⟨hw, hD⟩
    have hw' := hsame.mpr hw
    refine ⟨hw', ?_⟩
    have he := h _ hw' _ hw (fun j hj => by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [Fin.insertNth_apply_succAbove])
    exact he.trans hD

/-- A shared face seen by two sites at one normal height is transverse
to that normal coordinate. -/
theorem ActualCarrierOwnersAdjacent.transverse_face {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E : HalfOpenLatticeBox d}
    (h : ActualCarrierOwnersAdjacent F x U D E) (i : Fin d) (z : ℤ)
    (hlevel : ∀ u ∈ U, u i = z) :
    ∃ j, j ≠ i ∧ (D.upper j = E.lower j ∨ E.upper j = D.lower j) ∧
      ∀ k ≠ j, max (D.lower k) (E.lower k) < min (D.upper k) (E.upper k) := by
  obtain ⟨j, hface, hrest⟩ := h.share_face
  refine ⟨j, ?_, hface, hrest⟩
  intro hji
  subst j
  obtain ⟨_, u, hu, v, hv, _, hD, hE⟩ := h
  have huz := hlevel u hu
  have hvz := hlevel v hv
  have huD := F.boxAt_contains x u i
  have hvE := F.boxAt_contains x v i
  rw [hD] at huD
  rw [hE] at hvE
  rcases hface with hface | hface <;> omega

theorem mem_box_normal_update {d : ℕ} (B : HalfOpenLatticeBox d) {u : Site d}
    (hu : u ∈ B.cells) (i : Fin d) (z : ℤ) (hz : B.lower i ≤ z ∧ z < B.upper i) :
    Function.update u i z ∈ B.cells := by
  intro j
  by_cases hji : j = i
  · subst j; simpa only [Function.update_self] using hz
  · simpa only [Function.update_of_ne hji] using hu j

theorem projected_literalSlice_fragment {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) (a : ℤ) (ha : B.lower i ≤ a ∧ a < B.upper i)
    (D : HalfOpenLatticeBox 4) :
    projectedRegionSlice i a (actualCarrierFragment F x (runGeometryCells (literalSliceBox B i a)) D) =
      projectedRegionSlice i a (actualCarrierFragment F x (runGeometryCells B) D) := by
  classical
  ext w
  simp only [mem_projectedRegionSlice, actualCarrierFragment, Finset.mem_filter,
    mem_runGeometryCells, mem_literalSliceBox B i a ha, Fin.insertNth_apply_same, and_true]

theorem projected_literalSlice (B : HalfOpenLatticeBox 4) (i : Fin 4)
    (a : ℤ) (ha : B.lower i ≤ a ∧ a < B.upper i) :
    projectedRegionSlice i a (runGeometryCells (literalSliceBox B i a)) =
      projectedRegionSlice i a (runGeometryCells B) := by
  ext w
  simp only [mem_projectedRegionSlice, mem_runGeometryCells,
    mem_literalSliceBox B i a ha, Fin.insertNth_apply_same, and_true]

theorem NormalOwnerInvariant.transport_slice_edge {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {B : HalfOpenLatticeBox d} {i : Fin d} (h : NormalOwnerInvariant F x B i)
    {a b : ℤ} (ha : B.lower i ≤ a ∧ a < B.upper i) (hb : B.lower i ≤ b ∧ b < B.upper i)
    {D E : HalfOpenLatticeBox d}
    (hedge : ActualCarrierOwnersAdjacent F x (runGeometryCells (literalSliceBox B i a)) D E) :
    ActualCarrierOwnersAdjacent F x (runGeometryCells (literalSliceBox B i b)) D E := by
  classical
  obtain ⟨hne, u, hu, v, hv, hunit, huD, hvE⟩ := hedge
  obtain ⟨j, hj, hrest⟩ := hunit
  have hu' := (mem_literalSliceBox B i a ha u).mp ((mem_runGeometryCells _ _).mp hu)
  have hv' := (mem_literalSliceBox B i a ha v).mp ((mem_runGeometryCells _ _).mp hv)
  have hji : j ≠ i := by
    intro he; subst j
    rcases hj with hj | hj <;> omega
  have hmem (w : Site d) (hw : w ∈ B.cells) :
      Function.update w i b ∈ runGeometryCells (literalSliceBox B i b) :=
    (mem_runGeometryCells _ _).mpr ((mem_literalSliceBox B i b hb _).mpr
      ⟨mem_box_normal_update B hw i b hb, Function.update_self ..⟩)
  have hlabel (w : Site d) (hw : w ∈ B.cells) :
      F.boxAt x (Function.update w i b) = F.boxAt x w :=
    (h w hw _ (mem_box_normal_update B hw i b hb)
      (fun k hki => (Function.update_of_ne hki _ _).symm)).symm
  refine ⟨hne, Function.update u i b, hmem u hu'.1, Function.update v i b, hmem v hv'.1,
    ⟨j, ?_, ?_⟩, (hlabel u hu'.1).trans huD, (hlabel v hv'.1).trans hvE⟩
  · simpa only [Function.update_of_ne hji] using hj
  · intro k hkj
    by_cases hki : k = i
    · subst k; simp only [Function.update_self]
    · simpa only [Function.update_of_ne hki] using hrest k hkj













end ContinuousRectangleTilings


