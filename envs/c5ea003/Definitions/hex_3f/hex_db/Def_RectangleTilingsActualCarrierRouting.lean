-- Prove2me | Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
-- name    : RectangleTilingsActualCarrierRouting
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:55:56.170467+00:00
-- url     : https://prove2.me/theorems/3fdb0991-4519-5bdb-876e-e64c5c412717
-- title:
--   RectangleTilingsActualCarrierRouting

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
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_a9.hex_8d.Def_RectangleTilingsIncidenceRouting
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_e3.hex_96.Def_RectangleTilingsActualMarkProfiles
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c8.hex_fd.Def_RectangleTilingsMacroFatness
import Definitions.hex_47.hex_55.Def_RectangleTilingsActualCarrierClasses
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-!
# Coherent incidence vectors of actual complete carriers

The vector is obtained by partitioning one physical region by the actual
coarse-owner map. Grouping an aligned family preserves this entire vector
at once. When the original tile sides divide the macro mesh, every complete
family has an explicit original-grid tiling, and its incidence vector is
balanced. This concerns full carriers, before any independent slot choices.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def actualCarrierSlots {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (U : Finset (Site d)) : Finset (HalfOpenLatticeBox d) := by
  classical
  exact U.image (F.boxAt x)

def actualCarrierFragment {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (U : Finset (Site d)) (D : HalfOpenLatticeBox d) : Finset (Site d) := by
  classical
  exact U.filter (fun z => F.boxAt x z = D)

def actualCarrierVector {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (P : Finset (Box d)) (U : Finset (Site d))
    (D : HalfOpenLatticeBox d) : RectangleChargeRing P :=
  finiteRegionCharge P (actualCarrierFragment F x U D)

theorem actualCarrierFragment_eq_inter {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (U : Finset (Site d)) {D : HalfOpenLatticeBox d} (hD : ∃ w, F.boxAt x w = D) :
    actualCarrierFragment F x U D = U ∩ runGeometryCells D := by
  classical
  obtain ⟨w, rfl⟩ := hD
  ext z
  simp only [actualCarrierFragment, Finset.mem_filter, Finset.mem_inter, mem_runGeometryCells]
  constructor
  · rintro ⟨hz, he⟩
    exact ⟨hz, he ▸ F.boxAt_contains x z⟩
  · rintro ⟨hz, hzD⟩
    exact ⟨hz, F.boxAt_agrees_on_box x hzD⟩

theorem actualCarrierVector_sum {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (P : Finset (Box d)) (U : Finset (Site d)) :
    (∑ D ∈ actualCarrierSlots F x U, actualCarrierVector F x P U D) = finiteRegionCharge P U := by
  classical
  unfold actualCarrierVector actualCarrierFragment finiteRegionCharge actualCarrierSlots
  exact Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem _ hz) _





theorem ActualAlignedFiber.fringe_dvd {d : ℕ} {mark : Site d → Fin d → Prop}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber mark R phase S chart) (A : Box d)
    (hAR : ∀ i, (A i : ℤ) ∣ (R i : ℤ)) :
    ∀ i, (A i : ℤ) ∣ (T.family.fringe i : ℤ) := by
  intro i
  have hbox := congrArg (fun B : HalfOpenLatticeBox d => B.upper i - B.lower i)
    (T.copy_box T.family.zeroIndex)
  simp only [AlignedAnchorClass.copyBox, runGeometryBox, add_sub_cancel_left] at hbox
  rw [hbox]
  change (A i : ℤ) ∣
    (offsetVector phase i + ((T.lower + offsetVector T.family.zeroIndex) i + T.shape.upper i + 1) * (R i : ℤ)) -
      (offsetVector phase i + ((T.lower + offsetVector T.family.zeroIndex) i + T.shape.lower i) * (R i : ℤ))
  convert dvd_mul_of_dvd_right (hAR i) (T.shape.upper i + 1 - T.shape.lower i) using 1; ring







/-- Literal nearest-neighbor lattice sites, in either orientation. -/
def LatticeUnitAdjacent {d : ℕ} (u v : Site d) : Prop :=
  ∃ i, (v i = u i + 1 ∨ u i = v i + 1) ∧ ∀ j ≠ i, u j = v j

def BoxUnitAdjacent {d : ℕ} (B : HalfOpenLatticeBox d) (u v : Site d) : Prop :=
  u ∈ B.cells ∧ v ∈ B.cells ∧ LatticeUnitAdjacent u v

theorem BoxUnitAdjacent.symmetric {d : ℕ} (B : HalfOpenLatticeBox d) :
    Symmetric (BoxUnitAdjacent B) := by
  rintro u v ⟨hu, hv, i, hi, hrest⟩
  exact ⟨hv, hu, i, hi.symm, fun j hj => (hrest j hj).symm⟩

private theorem box_axis_path_up {d : ℕ} (B : HalfOpenLatticeBox d) (u : Site d)
    (i : Fin d) (a b : ℤ) (hab : a ≤ b)
    (hmem : ∀ n, a ≤ n → n ≤ b → Function.update u i n ∈ B.cells) :
    Relation.ReflTransGen (BoxUnitAdjacent B) (Function.update u i a) (Function.update u i b) := by
  have h : ∀ n (han : a ≤ n), n ≤ b →
      Relation.ReflTransGen (BoxUnitAdjacent B) (Function.update u i a) (Function.update u i n) := by
    intro n han
    induction n, han using Int.leInduction with
    | base => intro _; exact Relation.ReflTransGen.refl
    | succ n han ih =>
      intro hnb
      refine Relation.ReflTransGen.tail (ih (by omega)) ?_
      refine ⟨hmem n han (by omega), hmem (n + 1) (by omega) hnb, i, Or.inl ?_, ?_⟩
      · simp only [Function.update_self]
      · intro j hji
        simp only [Function.update_of_ne hji]
  exact h b hab le_rfl

private theorem box_axis_path {d : ℕ} (B : HalfOpenLatticeBox d) (u : Site d)
    (hu : u ∈ B.cells) (i : Fin d) (b : ℤ) (hb : B.lower i ≤ b ∧ b < B.upper i) :
    Relation.ReflTransGen (BoxUnitAdjacent B) u (Function.update u i b) := by
  have hmem (n : ℤ) (hn : min (u i) b ≤ n ∧ n ≤ max (u i) b) :
      Function.update u i n ∈ B.cells := by
    intro j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
      have hui := hu i
      constructor <;> omega
    · simpa only [Function.update_of_ne hji] using hu j
  by_cases hub : u i ≤ b
  · simpa only [Function.update_eq_self] using box_axis_path_up B u i (u i) b hub
      (fun n hn hn' => hmem n (by rw [min_eq_left hub, max_eq_right hub]; exact ⟨hn, hn'⟩))
  · have hbu : b ≤ u i := by omega
    have hpath := box_axis_path_up B u i b (u i) hbu
      (fun n hn hn' => hmem n (by rw [min_eq_right hbu, max_eq_left hbu]; exact ⟨hn, hn'⟩))
    simpa only [Function.update_eq_self] using
      Relation.ReflTransGen.symmetric (BoxUnitAdjacent.symmetric B) hpath

/-- Every two sites of a literal integer rectangle are connected inside it
by nearest-neighbor steps. No size or positivity hypothesis is needed once
the two sites are supplied. -/
theorem HalfOpenLatticeBox.unit_connected {d : ℕ} (B : HalfOpenLatticeBox d)
    {u v : Site d} (hu : u ∈ B.cells) (hv : v ∈ B.cells) :
    Relation.ReflTransGen (BoxUnitAdjacent B) u v := by
  classical
  let flags (s : Finset (Fin d)) (j : Fin d) := if j ∈ s then v j else u j
  have hflags (s : Finset (Fin d)) : flags s ∈ B.cells := by
    intro j
    by_cases hj : j ∈ s
    · simpa only [flags, if_pos hj] using hv j
    · simpa only [flags, if_neg hj] using hu j
  have hpath (s : Finset (Fin d)) : Relation.ReflTransGen (BoxUnitAdjacent B) u (flags s) := by
    induction s using Finset.induction_on with
    | empty => simpa only [flags, Finset.notMem_empty, if_false] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen (BoxUnitAdjacent B) u u)
    | @insert i s his ih =>
      have he : Function.update (flags s) i (v i) = flags (insert i s) := by
        funext j
        by_cases hji : j = i
        · subst j; simp [flags]
        · simp [flags, hji]
      exact ih.trans (he ▸ box_axis_path B (flags s) (hflags s) i (v i) (hv i))
  simpa only [flags, Finset.mem_univ, if_true] using hpath Finset.univ

/-- A routed edge has actual unit-adjacent sites on its two different
owners, within the carrier itself. -/
def ActualCarrierOwnersAdjacent {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (U : Finset (Site d)) (D E : HalfOpenLatticeBox d) : Prop :=
  D ≠ E ∧ ∃ u ∈ U, ∃ v ∈ U,
    LatticeUnitAdjacent u v ∧ F.boxAt x u = D ∧ F.boxAt x v = E

private def actualCarrierOwnerIndex {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (U : Finset (Site d)) (z : Site d) (hz : z ∈ U) : ↥(actualCarrierSlots F x U) := by
  classical
  exact ⟨F.boxAt x z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩

private theorem actual_owner_path {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (B : HalfOpenLatticeBox d) {u v : Site d}
    (hpath : Relation.ReflTransGen (BoxUnitAdjacent B) u v)
    (hu : u ∈ runGeometryCells B) (hv : v ∈ runGeometryCells B) :
    Relation.ReflTransGen (fun D E : ↥(actualCarrierSlots F x (runGeometryCells B)) =>
      ActualCarrierOwnersAdjacent F x (runGeometryCells B) D.val E.val)
      (actualCarrierOwnerIndex F x _ u hu) (actualCarrierOwnerIndex F x _ v hv) := by
  classical
  revert hu hv
  induction hpath with
  | refl => intro _ _; exact Relation.ReflTransGen.refl
  | @tail v w hpath hvw ih =>
    intro hu hw
    have hv : v ∈ runGeometryCells B := (mem_runGeometryCells _ _).mpr hvw.1
    have first := ih hu hv
    by_cases he : F.boxAt x v = F.boxAt x w
    · exact first.trans (by
        have hi : actualCarrierOwnerIndex F x _ v hv = actualCarrierOwnerIndex F x _ w hw :=
          Subtype.ext he
        rw [hi])
    · exact Relation.ReflTransGen.tail first ⟨he, v, hv, w, hw, hvw.2.2, rfl, rfl⟩

/-- The actual coarse owners met by one rectangular carrier form a
connected face-incidence graph, using only edges witnessed inside it. -/
theorem actualCarrierOwners_connected {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (B : HalfOpenLatticeBox d) (r : ↥(actualCarrierSlots F x (runGeometryCells B))) :
    ∀ D : ↥(actualCarrierSlots F x (runGeometryCells B)),
      Relation.ReflTransGen (fun D E : ↥(actualCarrierSlots F x (runGeometryCells B)) =>
        ActualCarrierOwnersAdjacent F x (runGeometryCells B) D.val E.val) r D := by
  classical
  intro D
  obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp r.property
  obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp D.property
  have h := actual_owner_path F x B (B.unit_connected
    ((mem_runGeometryCells _ _).mp hu) ((mem_runGeometryCells _ _).mp hv)) hu hv
  have hr : actualCarrierOwnerIndex F x _ u hu = r := Subtype.ext heu
  have hD : actualCarrierOwnerIndex F x _ v hv = D := Subtype.ext hev
  simpa only [hr, hD] using h



/-- The owners share a genuine parallel face, with nonempty tangential
overlap. Its normal coordinate is a literal endpoint of both boxes. -/
def LatticeBoxesShareFace {d : ℕ} (D E : HalfOpenLatticeBox d) : Prop :=
  ∃ i, (D.upper i = E.lower i ∨ E.upper i = D.lower i) ∧
    ∀ j ≠ i, max (D.lower j) (E.lower j) < min (D.upper j) (E.upper j)

private theorem actual_boxes_share_face_up {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (u v : Site d) (i : Fin d) (hi : v i = u i + 1)
    (hrest : ∀ j ≠ i, u j = v j) (hne : F.boxAt x u ≠ F.boxAt x v) :
    (F.boxAt x u).upper i = (F.boxAt x v).lower i ∧
      ∀ j ≠ i, max ((F.boxAt x u).lower j) ((F.boxAt x v).lower j) <
        min ((F.boxAt x u).upper j) ((F.boxAt x v).upper j) := by
  let D := F.boxAt x u
  let E := F.boxAt x v
  have huD := F.boxAt_contains x u
  have hvE := F.boxAt_contains x v
  have hvNot : v ∉ D.cells := by
    intro hv
    exact hne (F.boxAt_agrees_on_box x hv).symm
  have huNot : u ∉ E.cells := by
    intro hu
    exact hne (F.boxAt_agrees_on_box x hu)
  have hDhi : D.upper i = v i := by
    have hbound : D.upper i ≤ v i := by
      by_contra hlt
      apply hvNot
      intro j
      by_cases hji : j = i
      · subst j
        have h := huD i
        change D.lower i ≤ u i ∧ u i < D.upper i at h
        exact ⟨by omega, by omega⟩
      · simpa only [← hrest j hji] using huD j
    have h := huD i
    change D.lower i ≤ u i ∧ u i < D.upper i at h
    omega
  have hElo : E.lower i = v i := by
    have hbound : u i < E.lower i := by
      by_contra hlt
      apply huNot
      intro j
      by_cases hji : j = i
      · subst j
        have h := hvE i
        change E.lower i ≤ v i ∧ v i < E.upper i at h
        exact ⟨by omega, by omega⟩
      · simpa only [hrest j hji] using hvE j
    have h := hvE i
    change E.lower i ≤ v i ∧ v i < E.upper i at h
    omega
  refine ⟨hDhi.trans hElo.symm, ?_⟩
  intro j hji
  have huj := huD j
  have hvj := hvE j
  change D.lower j ≤ u j ∧ u j < D.upper j at huj
  change E.lower j ≤ v j ∧ v j < E.upper j at hvj
  rw [← hrest j hji] at hvj
  change max (D.lower j) (E.lower j) < min (D.upper j) (E.upper j)
  omega

theorem ActualCarrierOwnersAdjacent.share_face {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E : HalfOpenLatticeBox d}
    (h : ActualCarrierOwnersAdjacent F x U D E) : LatticeBoxesShareFace D E := by
  obtain ⟨hne, u, _, v, _, ⟨i, hi, hrest⟩, hu, hv⟩ := h
  rw [← hu, ← hv] at hne ⊢
  rcases hi with hi | hi
  · obtain ⟨hnormal, htangent⟩ := actual_boxes_share_face_up F x u v i hi hrest hne
    exact ⟨i, Or.inl hnormal, htangent⟩
  · obtain ⟨hnormal, htangent⟩ := actual_boxes_share_face_up F x v u i hi
      (fun j hj => (hrest j hj).symm) hne.symm
    exact ⟨i, Or.inr hnormal, fun j hj => by
      simpa only [max_comm, min_comm] using htangent j hj⟩

theorem localCatalogueFamily_slots_subset {d nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach) :
    actualCarrierSlots F x (runGeometryCells
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox) ⊆
      localWitnessBoxes F x R phase reach owner := by
  classical
  intro D hD
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hD
  let T := localCatalogueFamily F x R phase reach margin hexcl owner q
  obtain ⟨t, hzt, _⟩ := (T.family.partition z).mp ((mem_runGeometryCells _ _).mp hz)
  exact ownerJointCatalogue_support_in_witness_chart F x R phase reach margin
    (actualOwnerIndexDomain F x R phase owner) (localWitnessBoxes F x R phase reach owner)
    hexcl hmesh hreach q t hzt

/-- The full family vector, rather than just one slot description, is
supported on a uniformly bounded actual chart. -/
theorem localCatalogueFamily_slots_card_le {d nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (B : ℕ) (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreachScale : reach ≤ B * F.scale) :
    (actualCarrierSlots F x (runGeometryCells
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox)).card ≤
      actualCoarseChartBound d (4 + B) := by
  have hsub := localCatalogueFamily_slots_subset F x R phase reach margin hexcl owner q hmesh hreach
  have hchart := F.actualWitnessChart_card_le x R phase reach 4 B
    (ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner)) owner
    (actual_owner_profile_origins_near F x R phase owner hscale) hreachScale
  exact (Finset.card_le_card hsub).trans hchart













end ContinuousRectangleTilings


