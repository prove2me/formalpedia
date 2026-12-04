-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_attachRegularRoomShells
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:33:39.563493+00:00
-- url     : https://prove2.me/submissions/9411bca1-0655-4fbd-bb25-8e2ad699bc76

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
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Theorems.hex_c9.hex_7b.Thm_ContinuousRectangleTilings_ExteriorFatChart_attach_preserving

/-!
# Annular room shells with removed face arms

The 3-by-3-by-3 partition leaves an edge-and-corner scaffold.
Any retained arm attaches to this scaffold. Every step crosses a full
transverse face of the literal half-open cells.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

















theorem annularRetainedAdjacent_symm (outer inner : HalfOpenLatticeBox 3)
    (removed : Finset AnnularRoomIndex) : Symmetric (annularRetainedAdjacent outer inner removed) := by
  rintro u v ⟨⟨hu, hv⟩, h⟩
  exact ⟨⟨hv, hu⟩, annularGridAdjacent_symm outer inner h⟩





private theorem two_active_not_arm {c : AnnularRoomIndex} (i j : Fin 3) (hij : i ≠ j)
    (hi : c i ≠ none) (hj : c j ≠ none) :
    c ∉ annularRoomArms := by
  intro hc
  obtain ⟨k, b, rfl⟩ := mem_annularRoomArms.mp hc
  by_cases hik : i = k
  · subst k
    exact hj (by simp [annularArmIndex, Function.update_of_ne hij.symm])
  · exact hi (by simp [annularArmIndex, Function.update_of_ne hik])



private theorem room_mem_of_two_active {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g) {removed : Finset AnnularRoomIndex}
    (hremoved : removed ⊆ annularRoomArms) {c : AnnularRoomIndex}
    (i j : Fin 3) (hij : i ≠ j) (hi : c i ≠ none) (hj : c j ≠ none) :
    c ∈ annularRetainedChoices outer inner removed := by
  exact Finset.mem_sdiff.mpr ⟨(mem_annularGridChoices outer inner c).mpr
    (room_valid_of_active hfat hg ⟨i, hi⟩), fun h => two_active_not_arm i j hij hi hj (hremoved h)⟩

private theorem room_add_coordinate {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hremoved : removed ⊆ annularRoomArms)
    {c : AnnularRoomIndex} (hc : c ∈ annularRetainedChoices outer inner removed)
    (i : Fin 3) (hi : c i = none) (b : Bool) :
    annularRetainedAdjacent outer inner removed c (Function.update c i (some b)) := by
  have hc' := (mem_annularGridChoices outer inner c).mp (Finset.mem_sdiff.mp hc).1
  obtain ⟨j, hj⟩ := hc'.2
  have hji : j ≠ i := fun he => hj (he ▸ hi)
  have hNew : Function.update c i (some b) ∈ annularRetainedChoices outer inner removed :=
    room_mem_of_two_active hfat hg hremoved i j hji.symm
      (by simp) (by simpa only [Function.update_of_ne hji] using hj)
  exact ⟨⟨hc, hNew⟩, hc', (mem_annularGridChoices outer inner _).mp (Finset.mem_sdiff.mp hNew).1,
    i, Or.inl ⟨hi, by simp⟩, fun j hj' => (Function.update_of_ne hj' _ _).symm⟩



private theorem room_path_to_corner {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hremoved : removed ⊆ annularRoomArms)
    (c : AnnularRoomIndex) (hc : c ∈ annularRetainedChoices outer inner removed) :
    Relation.ReflTransGen (annularRetainedAdjacent outer inner removed) c (room_corner c) := by
  let mask (S : Finset (Fin 3)) (j : Fin 3) := if j ∈ S then room_corner c j else c j
  have hReach (S : Finset (Fin 3)) :
      mask S ∈ annularRetainedChoices outer inner removed ∧
        Relation.ReflTransGen (annularRetainedAdjacent outer inner removed) c (mask S) := by
    induction S using Finset.induction_on with
    | empty =>
      have h : mask ∅ = c := by funext j; simp [mask]
      rw [h]
      exact ⟨hc, .refl⟩
    | @insert i S hi ih =>
      have hUpdate : mask (insert i S) = Function.update (mask S) i (room_corner c i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [mask]
        · simp [mask, Finset.mem_insert, hj]
      rw [hUpdate]
      have hmask : mask S i = c i := by simp [mask, hi]
      cases hci : c i with
      | none =>
        have hStep := room_add_coordinate hfat hg hremoved ih.1 i (hmask.trans hci) false
        have hc0 : room_corner c i = some false := by simp [room_corner, hci]
        rw [hc0]
        exact ⟨hStep.1.2, ih.2.tail hStep⟩
      | some b =>
        have he : room_corner c i = mask S i := by simp [room_corner, hci, hmask]
        rw [he, Function.update_eq_self]
        exact ih
  have hu : mask Finset.univ = room_corner c := by funext j; simp [mask]
  exact hu ▸ (hReach Finset.univ).2

private theorem two_other_room_axes (i : Fin 3) :
    ∃ j k : Fin 3, j ≠ k ∧ j ≠ i ∧ k ≠ i := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private theorem room_corners_connected {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hremoved : removed ⊆ annularRoomArms)
    (c e : AnnularRoomIndex) (hc : ∀ j, c j ≠ none) (he : ∀ j, e j ≠ none) :
    Relation.ReflTransGen (annularRetainedAdjacent outer inner removed) c e := by
  let mask (S : Finset (Fin 3)) (j : Fin 3) := if j ∈ S then e j else c j
  have hActive (S : Finset (Fin 3)) (j : Fin 3) : mask S j ≠ none := by
    unfold mask
    split
    · exact he j
    · exact hc j
  have hReach (S : Finset (Fin 3)) :
      Relation.ReflTransGen (annularRetainedAdjacent outer inner removed) c (mask S) := by
    induction S using Finset.induction_on with
    | empty =>
      have h : mask ∅ = c := by funext j; simp [mask]
      rw [h]
    | @insert i S hi ih =>
      let bridge := Function.update (mask S) i none
      have hb : bridge i = none := Function.update_self ..
      obtain ⟨j, k, hjk, hji, hki⟩ := two_other_room_axes i
      have hBridge : bridge ∈ annularRetainedChoices outer inner removed :=
        room_mem_of_two_active hfat hg hremoved j k hjk
          (by simpa only [bridge, Function.update_of_ne hji] using hActive S j)
          (by simpa only [bridge, Function.update_of_ne hki] using hActive S k)
      obtain ⟨b, hb'⟩ : ∃ b, mask S i = some b := by
        cases h : mask S i with
        | none => exact (hActive S i h).elim
        | some b => exact ⟨b, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a, e i = some a := by
        cases h : e i with
        | none => exact (he i h).elim
        | some a => exact ⟨a, rfl⟩
      have hPre : Function.update bridge i (some b) = mask S := by
        funext l
        by_cases hl : l = i
        · subst l; simp [hb']
        · simp [bridge, Function.update_of_ne hl]
      have hPost : Function.update bridge i (some a) = mask (insert i S) := by
        funext l
        by_cases hl : l = i
        · subst l; simp [mask, ha]
        · simp [bridge, mask, Finset.mem_insert, hl]
      have h₁ := room_add_coordinate hfat hg hremoved hBridge i hb b
      have h₂ := room_add_coordinate hfat hg hremoved hBridge i hb a
      rw [hPre] at h₁
      rw [hPost] at h₂
      exact (ih.tail (annularRetainedAdjacent_symm outer inner removed h₁)).tail h₂
  have hu : mask Finset.univ = e := by funext j; simp [mask]
  exact hu ▸ hReach Finset.univ

/-- Removing any subset of the face-centre arms preserves the
face-neighbour graph of all remaining literal cells. -/
theorem annularRetained_connected {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hremoved : removed ⊆ annularRoomArms)
    {c e : AnnularRoomIndex} (hc : c ∈ annularRetainedChoices outer inner removed)
    (he : e ∈ annularRetainedChoices outer inner removed) :
    Relation.ReflTransGen (annularRetainedAdjacent outer inner removed) c e := by
  have h1 := room_path_to_corner hfat hg hremoved c hc
  have h2 := room_path_to_corner hfat hg hremoved e he
  have h3 := room_corners_connected hfat hg hremoved (room_corner c) (room_corner e)
    (by simp [room_corner]) (by simp [room_corner])
  exact (h1.trans h3).trans
    (Relation.ReflTransGen.symmetric (annularRetainedAdjacent_symm outer inner removed) h2)

/-- On the border grid every fat noncentral choice is a shell cell. -/
theorem annularGridChoices_eq_erase_centre {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g) :
    annularGridChoices outer inner =
      (Finset.univ : Finset AnnularRoomIndex).erase (fun _ => none) := by
  classical
  ext c
  rw [mem_annularGridChoices, Finset.mem_erase]
  constructor
  · intro hc
    obtain ⟨i, hi⟩ := hc.2
    exact ⟨fun he => hi (congrFun he i), Finset.mem_univ _⟩
  · rintro ⟨hc, _⟩
    apply room_valid_of_active hfat hg
    by_contra! hn
    exact hc (funext hn)



/-- Exactly the listed face arms are removed from the 26 shell cells. -/
theorem annularRetainedChoices_card {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    (removed : Finset AnnularRoomIndex) (hremoved : removed ⊆ annularRoomArms) :
    (annularRetainedChoices outer inner removed).card = 26 - removed.card := by
  classical
  unfold annularRetainedChoices
  rw [Finset.card_sdiff_of_subset (hremoved.trans (annularRoomArms_subset_choices hfat hg)),
    annularGridChoices_eq_erase_centre hfat hg, Finset.card_erase_of_mem (Finset.mem_univ _)]
  norm_num [Fintype.card_pi]

theorem annularRetainedChoices_card_le {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    (removed : Finset AnnularRoomIndex) (hremoved : removed ⊆ annularRoomArms) :
    (annularRetainedChoices outer inner removed).card ≤ 26 := by
  rw [annularRetainedChoices_card hfat hg removed hremoved]
  exact Nat.sub_le _ _

theorem annularRetainedChoices_nonempty {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hremoved : removed ⊆ annularRoomArms) :
    (annularRetainedChoices outer inner removed).Nonempty := by
  refine ⟨fun _ => some false, room_mem_of_two_active hfat hg hremoved 0 1 (by decide) ?_ ?_⟩
  · simp
  · simp



namespace AnnularRetainedRoom

variable {outer inner : HalfOpenLatticeBox 3} {removed : Finset AnnularRoomIndex}







private theorem lift_path {u v : AnnularRoomIndex}
    (h : Relation.ReflTransGen (annularRetainedAdjacent outer inner removed) u v) :
    ∀ (hu : u ∈ annularRetainedChoices outer inner removed)
      (hv : v ∈ annularRetainedChoices outer inner removed),
      Relation.ReflTransGen (@Adjacent outer inner removed) ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl =>
    intro _ _
    exact .refl
  | tail _ hE ih =>
    intro hu _
    exact (ih hu hE.1.1).tail hE.2

theorem connected {g : ℤ} (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    (hremoved : removed ⊆ annularRoomArms) (u v : AnnularRetainedRoom outer inner removed) :
    Relation.ReflTransGen (@Adjacent outer inner removed) u v :=
  lift_path (annularRetained_connected hfat hg hremoved u.property v.property) u.property v.property

theorem pairwiseDisjoint (hnest : inner.IsNestedIn outer) :
    Pairwise fun u v : AnnularRetainedRoom outer inner removed => Disjoint u.cell.cells v.cell.cells := by
  intro u v hne
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hD := annularGridCells_pairwiseDisjoint hnest
    (Finset.mem_sdiff.mp u.property).1 (Finset.mem_sdiff.mp v.property).1
    (fun he => hne (Subtype.ext he))
  exact Finset.disjoint_left.mp hD
    ((u.cell.mem_finsetCells_iff z).mpr hz) ((v.cell.mem_finsetCells_iff z).mpr hz')

theorem cell_width {g : ℤ} (hfat : AnnularRoomMargins outer inner g)
    (u : AnnularRetainedRoom outer inner removed) (i : Fin 3) :
    g ≤ u.cell.upper i - u.cell.lower i := hfat i (u.val i)

/-- The common side spans the full transverse intervals on both cells. -/
theorem adjacent_fullFace {g : ℤ} (hfat : AnnularRoomMargins outer inner g)
    {u v : AnnularRetainedRoom outer inner removed} (h : u.Adjacent v) :
    ∃ i, (u.cell.upper i = v.cell.lower i ∨ v.cell.upper i = u.cell.lower i) ∧
      ∀ j ≠ i, u.cell.lower j = v.cell.lower j ∧ u.cell.upper j = v.cell.upper j ∧
        g ≤ min (u.cell.upper j) (v.cell.upper j) - max (u.cell.lower j) (v.cell.lower j) := by
  obtain ⟨i, hi, hEq⟩ := annularGridAdjacent_share_face h
  refine ⟨i, hi, fun j hj => ?_⟩
  obtain ⟨hl, hh⟩ := hEq j hj
  refine ⟨hl, hh, ?_⟩
  change g ≤ min ((annularGridCell outer inner u.val).upper j) ((annularGridCell outer inner v.val).upper j) -
    max ((annularGridCell outer inner u.val).lower j) ((annularGridCell outer inner v.val).lower j)
  rw [← hl, ← hh, min_self, max_self]
  exact cell_width hfat u j



end AnnularRetainedRoom





theorem AnnularRetainedRoom.adjacent_fatFace
    {outer inner : HalfOpenLatticeBox 3} {removed : Finset AnnularRoomIndex} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g)
    {u v : AnnularRetainedRoom outer inner removed} (h : u.Adjacent v) :
    FatRectangularFaceAdjacent g u.cell v.cell := by
  obtain ⟨i, hFace, hWidth⟩ := adjacent_fullFace hfat h
  exact ⟨i, hFace, fun j hj => (hWidth j hj).2.2⟩









namespace PrivateWireSpec













end PrivateWireSpec





















end ContinuousRectangleTilings

end

/-! Exact raw physical punctures under enclosure and wrapper attachment. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem protected_enclosure_partition {d : ℕ} {ι : Type*}
    (B W : Finset (Site d)) (I : Finset ι) (E R : ι → Finset (Site d))
    (hES : ∀ r ∈ I, E r ⊆ B \ W) (hRE : ∀ r ∈ I, R r ⊆ E r)
    (hPair : (I : Set ι).PairwiseDisjoint E) :
    (B \ (W ∪ I.biUnion E)) ∪ (I.biUnion fun r => E r \ R r) = B \ (W ∪ I.biUnion R) := by
  classical
  ext u
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
      refine Finset.mem_sdiff.mpr ⟨huB, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact hNo (Finset.mem_union_left _ hu)
      · obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
        exact hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, hRE r hr hu⟩))
    · obtain ⟨r, hr, huRegion⟩ := Finset.mem_biUnion.mp h
      obtain ⟨huE, huR⟩ := Finset.mem_sdiff.mp huRegion
      have huBW := Finset.mem_sdiff.mp (hES r hr huE)
      refine Finset.mem_sdiff.mpr ⟨huBW.1, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact huBW.2 hu
      · obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
        by_cases he : r = t
        · subst t
          exact huR hut
        · exact Finset.disjoint_left.mp (hPair hr ht he) huE (hRE t ht hut)
  · intro h
    obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
    by_cases he : u ∈ I.biUnion E
    · obtain ⟨r, hr, huE⟩ := Finset.mem_biUnion.mp he
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_sdiff.mpr
        ⟨huE, fun huR => hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, huR⟩))⟩⟩
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨huB, fun hu => (Finset.mem_union.mp hu).elim
        (fun huW => hNo (Finset.mem_union_left _ huW)) he⟩







end ContinuousRectangleTilings

end

/-! Attach the actual lateral arm sleeves without moving the marked outlet cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

theorem FatRectangularFaceAdjacent.of_unit_contact_with_cut_gap
    {g : ℤ} {A B : HalfOpenLatticeBox 3} {x y : Site 3} (hx : x ∈ A.cells) (hy : y ∈ B.cells)
    (hDisjoint : Disjoint A.cells B.cells) (hStep : WireGridAdjacent x y)
    (levels : Fin 3 → Finset ℤ)
    (hA : ∀ j, A.lower j ∈ levels j ∧ A.upper j ∈ levels j)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hGap : ∀ j l u, l ∈ levels j → u ∈ levels j → l < u → g ≤ u - l) :
    FatRectangularFaceAdjacent g A B := by
  obtain ⟨axis, hNormal, hOther⟩ := hStep
  have hxN := hx axis
  have hyN := hy axis
  have hNoY : ¬ (A.lower axis ≤ y axis ∧ y axis < A.upper axis) := by
    intro h
    apply Set.disjoint_left.mp hDisjoint _ hy
    intro j
    by_cases hj : j = axis
    · simpa only [hj] using h
    · rw [← hOther j hj]
      exact hx j
  have hNoX : ¬ (B.lower axis ≤ x axis ∧ x axis < B.upper axis) := by
    intro h
    apply Set.disjoint_left.mp hDisjoint hx
    intro j
    by_cases hj : j = axis
    · simpa only [hj] using h
    · rw [hOther j hj]
      exact hy j
  refine ⟨axis, ?_, ?_⟩
  · rcases hNormal with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro j hj
    have hl : max (A.lower j) (B.lower j) ∈ levels j := by
      rw [max_def]
      split
      · exact (hB j).1
      · exact (hA j).1
    have hu : min (A.upper j) (B.upper j) ∈ levels j := by
      rw [min_def]
      split
      · exact (hA j).2
      · exact (hB j).2
    have hxa := hx j
    have hxb := hy j
    rw [← hOther j hj] at hxb
    exact hGap j _ _ hl hu ((max_le hxa.1 hxb.1).trans_lt (lt_min hxa.2 hxb.2))





end ContinuousRectangleTilings

end

/-! Exact connected shell patches of regular rooms with selected open arms. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Keep only the actual room shell cells outside occupied entrance
or corridor arms. Each room contributes at most 26 literal cells. -/
theorem AnnularRoomMargins.exists_retainedExteriorChart
    {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (h : AnnularRoomMargins outer inner g) (hg : 0 < g)
    (removed : Finset AnnularRoomIndex) (hRemoved : removed ⊆ annularRoomArms) :
    ∃ A : ExteriorFatChart g ((outer.finsetCells \ inner.finsetCells) \
        removed.biUnion (fun c => (annularGridCell outer inner c).finsetCells)),
      A.count ≤ 26 ∧
      ∀ c : AnnularRetainedRoom outer inner removed, ∃ v, A.cell v = c.cell := by
  classical
  let I := AnnularRetainedRoom outer inner removed
  let count := (annularRetainedChoices outer inner removed).card
  let e : Fin count ≃ I := (annularRetainedChoices outer inner removed).equivFin.symm
  obtain ⟨r, hr⟩ := annularRetainedChoices_nonempty h hg hRemoved
  let root : I := ⟨r, hr⟩
  let box (v : Fin count) := (e v).cell
  have hNest := h.nested hg.le
  have hFull := AnnularRetainedRoom.cover hNest (hRemoved.trans (annularRoomArms_subset_choices h hg))
  have hCover : (Finset.univ : Finset (Fin count)).biUnion (fun v => (box v).finsetCells) =
        (outer.finsetCells \ inner.finsetCells) \ removed.biUnion (fun c => (annularGridCell outer inner c).finsetCells) := by
    rw [← hFull]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩, fun ⟨v, hv⟩ => ⟨e.symm v, by simpa [box] using hv⟩⟩
  have hDis : Pairwise fun v w => Disjoint (box v).cells (box w).cells :=
    fun _ _ hn => AnnularRetainedRoom.pairwiseDisjoint hNest (fun he => hn (e.injective he))
  have hConn (v : Fin count) :
      Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent g (box u) (box v)) (e.symm root) v := by
    have hp := AnnularRetainedRoom.connected h hg hRemoved root (e v)
    have ht : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent g (box u) (box v))
        (e.symm root) (e.symm (e v)) := Relation.ReflTransGen.lift e.symm
      (fun u v he => (by
        simpa only [box, Equiv.apply_symm_apply] using AnnularRetainedRoom.adjacent_fatFace h he :
        FatRectangularFaceAdjacent g (box (e.symm u)) (box (e.symm v)))) hp
    simpa only [Equiv.symm_apply_apply] using ht
  let A : ExteriorFatChart g _ := ⟨count, box, e.symm root, hCover, hDis,
    fun v => AnnularRetainedRoom.cell_width h (e v), hConn⟩
  exact ⟨A, annularRetainedChoices_card_le h hg removed hRemoved, fun c => ⟨e.symm c, by simp [A, box]⟩⟩



/-- Restore the regular room shells in a common exterior while raw
native boxes and protected tube cores stay removed. An actual unit
neighbor at each corner supplies the full fat attachment in the common
endpoint atlas. Every original background receiver cell is retained. -/
theorem exists_attachRegularRoomShells_p2mProof_bf5b9c07370a {V : Type} [Fintype V]
    (base reserved : Finset (Site 3)) (room core : V → HalfOpenLatticeBox 3)
    (arms : V → Finset AnnularRoomIndex) (fat : ℤ) (hFat : 0 < fat)
    (hRoom : ∀ v, AnnularRoomMargins (room v) (core v) fat)
    (hArms : ∀ v, arms v ⊆ annularRoomArms)
    (hInside : ∀ v, (room v).finsetCells ⊆ base \ reserved)
    (hPair : Pairwise fun v w => Disjoint (room v).finsetCells (room w).finsetCells)
    (levels : Fin 3 → Finset ℤ) (hCuts : ∀ v j,
      ((room v).lower j ∈ levels j ∧ (room v).upper j ∈ levels j) ∧
      ((core v).lower j ∈ levels j ∧ (core v).upper j ∈ levels j))
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → fat ≤ y - x) :
    let bulk := base \ (reserved ∪ Finset.univ.biUnion fun v => (room v).finsetCells)
    let occupied (v : V) := (core v).finsetCells ∪
      (arms v).biUnion fun a => (annularGridCell (room v) (core v) a).finsetCells
    ∀ (A : ExteriorFatChart fat bulk),
      (∀ v, (A.cell v).IsGridCell levels) →
      (∀ v, ∃ c : AnnularRetainedRoom (room v) (core v) (arms v),
        ∃ x ∈ c.cell.cells, ∃ y ∈ bulk, WireGridAdjacent y x) →
      ∃ B : ExteriorFatChart fat (base \ (reserved ∪ Finset.univ.biUnion occupied)),
        B.count ≤ A.count + 26 * Fintype.card V ∧
        (∀ v : Fin A.count, ∃ w, B.cell w = A.cell v) ∧
        ∀ v (c : AnnularRetainedRoom (room v) (core v) (arms v)), ∃ w, B.cell w = c.cell := by
  classical
  intro bulk occupied A hGrid hTouch
  let pieces (v : V) := ((room v).finsetCells \ (core v).finsetCells) \
    (arms v).biUnion (fun a => (annularGridCell (room v) (core v) a).finsetCells)
  choose patch hCounts hPatch using fun v => (hRoom v).exists_retainedExteriorChart hFat (arms v) (hArms v)
  have hPiece (v : V) : pieces v = (room v).finsetCells \ occupied v := by
    ext x
    simp only [pieces, occupied, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨⟨hR, hC⟩, hA⟩ => ⟨hR, fun h => h.elim hC hA⟩,
      fun ⟨hR, h⟩ => ⟨⟨hR, fun hC => h (Or.inl hC)⟩, fun hA => h (Or.inr hA)⟩⟩
  have hSub (v : V) : pieces v ⊆ (room v).finsetCells :=
    Finset.sdiff_subset.trans Finset.sdiff_subset
  have hOutside (v : V) : Disjoint bulk (pieces v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hv
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hSub v hv⟩))
  have hApart : Pairwise fun v w => Disjoint (pieces v) (pieces w) :=
    fun v w h => (hPair h).mono (hSub v) (hSub w)
  have hAttach (v : V) : ∃ u j, FatRectangularFaceAdjacent fat (A.cell u) ((patch v).cell j) := by
    obtain ⟨c, x, hx, y, hy, hStep⟩ := hTouch v
    obtain ⟨j, hj⟩ := hPatch v c
    obtain ⟨u, _, hy'⟩ := Finset.mem_biUnion.mp (A.cover.symm ▸ hy)
    refine ⟨u, j, ?_⟩
    rw [hj]
    have hDis : Disjoint (A.cell u).cells c.cell.cells := by
      apply Set.disjoint_left.mpr
      intro z hz hc
      exact Finset.disjoint_left.mp (hOutside v) (A.cell_subset u (((A.cell u).mem_finsetCells_iff z).mpr hz))
        ((patch v).cell_subset j (hj.symm ▸ ((c.cell.mem_finsetCells_iff z).mpr hc)))
    apply FatRectangularFaceAdjacent.of_unit_contact_with_cut_gap (((A.cell u).mem_finsetCells_iff y).mp hy')
      hx hDis hStep levels (fun k => ⟨(hGrid u k).1, (hGrid u k).2.1⟩) _ hGap
    intro k
    obtain ⟨⟨hl, hu⟩, ⟨hcl, hcu⟩⟩ := hCuts v k
    change (annularGridInterval (room v) (core v) k (c.val k)).1 ∈ levels k ∧
      (annularGridInterval (room v) (core v) k (c.val k)).2 ∈ levels k
    cases he : c.val k with
    | none => exact ⟨hcl, hcu⟩
    | some b =>
      cases b
      · exact ⟨hl, hcl⟩
      · exact ⟨hcu, hu⟩
  obtain ⟨C, hC, hOld, hLocal⟩ := A.attach_preserving pieces patch hOutside hApart hAttach
  have hOccupied (v : V) : occupied v ⊆ (room v).finsetCells := by
    apply Finset.union_subset ((hRoom v).nested hFat.le).finsetCells_subset
    intro x hx
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hx
    apply ((room v).mem_finsetCells_iff x).mpr
    intro j
    have hn := (hRoom v).nested hFat.le j
    have hp := ((annularGridCell (room v) (core v) a).mem_finsetCells_iff x).mp ha j
    cases he : a j with
    | none => simp [annularGridCell, annularGridInterval, he] at hp; omega
    | some side =>
      cases side <;> simp [annularGridCell, annularGridInterval, he] at hp <;> omega
  have hExact := protected_enclosure_partition base reserved Finset.univ
    (fun v => (room v).finsetCells) occupied
    (fun v _ => hInside v) (fun v _ => hOccupied v) (fun _ _ _ _ hn => hPair hn)
  have hE : bulk ∪ Finset.univ.biUnion pieces = base \ (reserved ∪ Finset.univ.biUnion occupied) := by
    rw [show Finset.univ.biUnion pieces = Finset.univ.biUnion (fun v => (room v).finsetCells \ occupied v) from
      Finset.biUnion_congr rfl (fun i _ => hPiece i)]
    exact hExact
  have transport : ∀ {U U' : Finset (Site 3)} (he : U = U') (C : ExteriorFatChart fat U),
      ∃ D : ExteriorFatChart fat U', D.count = C.count ∧
        ∀ w : Fin C.count, ∃ j, D.cell j = C.cell w := by
    intro U U' he Q
    subst U'
    exact ⟨Q, rfl, fun w => ⟨w, rfl⟩⟩
  obtain ⟨B, hn, hKeep⟩ := transport hE C
  refine ⟨B, ?_, ?_, ?_⟩
  · calc
      B.count = A.count + ∑ v, (patch v).count := hn.trans hC
      _ ≤ A.count + ∑ _ : V, 26 := Nat.add_le_add_left (Finset.sum_le_sum (fun v _ => hCounts v)) _
      _ = _ := by simp [Nat.mul_comm]
  · intro v
    obtain ⟨w, hw⟩ := hOld v
    obtain ⟨j, hj⟩ := hKeep w
    exact ⟨j, hj.trans hw⟩
  · intro v c
    obtain ⟨w, hw⟩ := hPatch v c
    obtain ⟨j, hj⟩ := hLocal v w
    obtain ⟨k, hk⟩ := hKeep j
    exact ⟨k, hk.trans (hj.trans hw)⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_attachRegularRoomShells_p2mProof_bf5b9c07370a := @ContinuousRectangleTilings.exists_attachRegularRoomShells_p2mProof_bf5b9c07370a
