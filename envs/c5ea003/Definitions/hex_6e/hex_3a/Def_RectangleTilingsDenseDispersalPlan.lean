-- Prove2me | Definitions.hex_6e.hex_3a.Def_RectangleTilingsDenseDispersalPlan
-- name    : RectangleTilingsDenseDispersalPlan
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:32:29.870862+00:00
-- url     : https://prove2.me/theorems/6e3abd94-c594-5848-9276-89761ccc05ef
-- title:
--   RectangleTilingsDenseDispersalPlan

import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_02.hex_e7.Def_RectangleTilingsParticleTransportPlan
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! # Finite dense peeling into sparse parking

Sort the actual occupied cells in decreasing coordinate order. At time
`t`, precisely the first `t` particles are parked and every other
particle remains at its original literal macro-cell anchor.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings.DenseDispersalPlan

open TypedParticle ParticleBoundaryStages SparseDetours
open scoped Classical

structure PeelingOrder {sizes : Box 2} (occupied : Finset (Offset sizes)) (axis : Fin 2) where
  enumeration : Fin occupied.card ≃ ↥occupied
  descending : ∀ i j, i.val ≤ j.val →
    ((enumeration j).val axis).val ≤ ((enumeration i).val axis).val

theorem exists_peelingOrder {sizes : Box 2} (occupied : Finset (Offset sizes)) (axis : Fin 2) :
    Nonempty (PeelingOrder occupied axis) := by
  let rel : Offset sizes → Offset sizes → Prop := fun o l => (l axis).val ≤ (o axis).val
  letI : IsTrans (Offset sizes) rel := ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
  letI : Std.Total rel := ⟨fun o l => le_total _ _⟩
  let L := occupied.toList.insertionSort rel
  have hlen : L.length = occupied.card := by simp [L]
  have hnodup : L.Nodup := (List.perm_insertionSort rel occupied.toList).nodup_iff.mpr occupied.nodup_toList
  have hmem (o : Offset sizes) : o ∈ L ↔ o ∈ occupied := by simp [L]
  let f (i : Fin occupied.card) : ↥occupied :=
    ⟨L.get (Fin.cast hlen.symm i), (hmem _).mp (List.get_mem _ _)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      have hh := (List.nodup_iff_injective_get.mp hnodup) (congrArg Subtype.val he)
      exact Fin.ext (congrArg (fun k : Fin L.length => k.val) hh)
    · intro o
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hmem o.val).mpr o.property)
      refine ⟨Fin.cast hlen i, ?_⟩
      apply Subtype.ext
      simpa only [f, Fin.cast_cast, Fin.cast_refl] using hi
  let e := Equiv.ofBijective f hf
  refine ⟨⟨e, ?_⟩⟩
  intro i j hij
  by_cases he : i = j
  · subst j
    exact le_rfl
  · have hlt : i.val < j.val := by have hh : i.val ≠ j.val := fun hh => he (Fin.ext hh); omega
    have hs := List.pairwise_insertionSort rel occupied.toList
    exact hs.rel_get_of_lt (show Fin.cast hlen.symm i < Fin.cast hlen.symm j from hlt)

variable {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2}

def PeelingOrder.offset (E : PeelingOrder occupied axis) (i : Fin occupied.card) : Offset sizes :=
  (E.enumeration i).val

def PeelingOrder.offsetEmbedding (E : PeelingOrder occupied axis) : Fin occupied.card ↪ Offset sizes :=
  ⟨E.offset, fun _ _ he => E.enumeration.injective (Subtype.ext he)⟩

def remaining (E : PeelingOrder occupied axis) (t : ℕ) : Finset (Offset sizes) :=
  ((Finset.univ : Finset (Fin occupied.card)).filter (fun i => t ≤ i.val)).map E.offsetEmbedding

def parkedIndices (occupied : Finset (Offset sizes)) (t : ℕ) : Finset (Fin occupied.card) :=
  Finset.univ.filter fun i => i.val < t

theorem mem_remaining (E : PeelingOrder occupied axis) (t : ℕ) (i : Fin occupied.card) :
    E.offset i ∈ remaining E t ↔ t ≤ i.val := by
  simp only [remaining, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, he⟩
    have hji := E.offsetEmbedding.injective he
    simpa only [hji] using hj
  · intro hi
    exact ⟨i, hi, rfl⟩





theorem remaining_subset (E : PeelingOrder occupied axis) (t : ℕ) : remaining E t ⊆ occupied := by
  intro o ho
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ho
  exact (E.enumeration i).property



theorem selected_extreme (E : PeelingOrder occupied axis) (t : Fin occupied.card) :
    E.offset t ∈ remaining E t.val ∧ E.offset t ∉ remaining E (t.val + 1) ∧
      ∀ o ∈ remaining E (t.val + 1), (o axis).val ≤ (E.offset t axis).val := by
  refine ⟨(mem_remaining E _ _).mpr le_rfl, ?_, ?_⟩
  · rw [mem_remaining]
    omega
  · intro o ho
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ho
    have hi' := (Finset.mem_filter.mp hi).2
    exact E.descending t i (by omega)

def denseAnchor (E : PeelingOrder occupied axis) (p : Site 2) (a : ℕ)
    (i : Fin occupied.card) : Site 2 := macroCellAnchor p a (E.offset i)

structure ParkedTargets (E : PeelingOrder occupied axis) (p : Site 2) (a M gap : ℕ) where
  anchor : Fin occupied.card → Site 2
  separated : ∀ i j, i ≠ j → (square a (anchor i)).SeparatedBy (square a (anchor j)) (gap : ℤ)
  clearCarrier : ∀ i, (square a (anchor i)).SeparatedBy (macroGridBox p a sizes) (gap : ℤ)
  residue : ∀ i j, Int.ModEq (M : ℤ) (anchor i j) (denseAnchor E p a i j)

/-- Parking may avoid a larger protected extraction arena. Only its
containment of the original carrier is needed by the combinatorial plan. -/
def ParkedTargets.of_protected (E : PeelingOrder occupied axis) (p : Site 2) (a M gap : ℕ)
    (arena : HalfOpenLatticeBox 2) (hprotected : (macroGridBox p a sizes).IsNestedIn arena)
    (anchor : Fin occupied.card → Site 2)
    (hsep : ∀ i j, i ≠ j → (square a (anchor i)).SeparatedBy (square a (anchor j)) (gap : ℤ))
    (hclear : ∀ i, (square a (anchor i)).SeparatedBy arena (gap : ℤ))
    (hresidue : ∀ i j, Int.ModEq (M : ℤ) (anchor i j) (denseAnchor E p a i j)) :
    ParkedTargets E p a M gap where
  anchor := anchor
  separated := hsep
  clearCarrier i := by
    obtain ⟨j, h | h⟩ := hclear i
    · exact ⟨j, Or.inl (h.trans (hprotected j).1)⟩
    · exact ⟨j, Or.inr (by have hh := (hprotected j).2.2; omega)⟩
  residue := hresidue

def poseAnchor (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (t : ℕ) (i : Fin occupied.card) : Site 2 :=
  if i.val < t then K.anchor i else denseAnchor E p a i

theorem dense_square_subset_carrier (E : PeelingOrder occupied axis) (p : Site 2)
    (a : ℕ) (ha : 0 < a) (i : Fin occupied.card) :
    (square a (denseAnchor E p a i)).finsetCells ⊆ (macroGridBox p a sizes).finsetCells := by
  change (macroCellBox p a (E.offset i)).finsetCells ⊆ _
  rw [macroCellBox_eq_regularCell p a ha sizes]
  exact regularBoxCell_subset _ _ ha (macroGrid_thick p a sizes) _

theorem pose_pairwiseDisjoint (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (ha : 0 < a) (t : ℕ) :
    ((Finset.univ : Finset (Fin occupied.card)) : Set (Fin occupied.card)).PairwiseDisjoint
      fun i => (square a (poseAnchor E K t i)).finsetCells := by
  intro i _ j _ hij
  change Disjoint (square a (poseAnchor E K t i)).finsetCells (square a (poseAnchor E K t j)).finsetCells
  simp only [poseAnchor]
  split_ifs with hi hj
  · exact (K.separated i j hij).disjoint_finsetCells (Int.natCast_nonneg _)
  · exact ((K.clearCarrier i).disjoint_finsetCells (Int.natCast_nonneg _)).mono_right
      (dense_square_subset_carrier E p a ha j)
  · exact (((K.clearCarrier j).disjoint_finsetCells (Int.natCast_nonneg _)).mono_right
      (dense_square_subset_carrier E p a ha i)).symm
  · exact macroGridCells_pairwiseDisjoint p a ha sizes trivial trivial
      (fun he => hij (E.offsetEmbedding.injective he))

theorem square_anchor_mem (a : ℕ) (ha : 0 < a) (p : Site 2) : p ∈ (square a p).finsetCells := by
  apply ((square a p).mem_finsetCells_iff p).mpr
  intro j
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  change p j ≤ p j ∧ p j < p j + (a : ℤ)
  exact ⟨le_rfl, by omega⟩

def poseEmbedding (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (ha : 0 < a) (t : ℕ) : Fin occupied.card ↪ Site 2 :=
  ⟨poseAnchor E K t, by
    intro i j he
    by_contra hij
    have hd := pose_pairwiseDisjoint E K ha t (Finset.mem_univ i) (Finset.mem_univ j) hij
    change Disjoint (square a (poseAnchor E K t i)).finsetCells (square a (poseAnchor E K t j)).finsetCells at hd
    rw [he] at hd
    exact Finset.disjoint_left.mp hd (square_anchor_mem a ha _) (square_anchor_mem a ha _)⟩

def pose (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (ha : 0 < a) (height : Offset sizes → ℕ) (t : ℕ) : Boundary a :=
  Boundary.ofIndexed a Finset.univ (poseEmbedding E K ha t) (fun i => height (E.offset i))
    (pose_pairwiseDisjoint E K ha t)





theorem pose_step_unchanged (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (t : Fin occupied.card) (i : Fin occupied.card) (hi : i ≠ t) :
    poseAnchor E K (t.val + 1) i = poseAnchor E K t.val i := by
  have hin : i.val ≠ t.val := fun h => hi (Fin.ext h)
  simp only [poseAnchor]
  split_ifs <;> first | rfl | omega

theorem pose_step_selected (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (t : Fin occupied.card) :
    poseAnchor E K t.val t = denseAnchor E p a t ∧
      poseAnchor E K (t.val + 1) t = K.anchor t := by
  simp [poseAnchor]

theorem pose_residue (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (t : ℕ) (i : Fin occupied.card) (j : Fin 2) :
    Int.ModEq (M : ℤ) (poseAnchor E K t i j) (denseAnchor E p a i j) := by
  simp only [poseAnchor]
  split_ifs
  · exact K.residue i j
  · exact Int.ModEq.refl _



def stable (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (ha : 0 < a) (height : Offset sizes → ℕ)
    (t : Fin occupied.card) : Boundary a :=
  Boundary.ofIndexed a ((Finset.univ : Finset (Fin occupied.card)).erase t)
    (poseEmbedding E K ha t.val) (fun i => height (E.offset i))
    (fun {_} _ {_} _ hij => pose_pairwiseDisjoint E K ha t.val (Finset.mem_univ _) (Finset.mem_univ _) hij)



theorem stable_height (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (ha : 0 < a) (height : Offset sizes → ℕ)
    (t : Fin occupied.card) (i : Fin occupied.card) :
    (stable E K ha height t).height (poseAnchor E K t.val i) = height (E.offset i) :=
  Boundary.ofIndexed_height _ _ _ _ _ _





theorem parkedIndices_step (t : Fin occupied.card) :
    parkedIndices occupied (t.val + 1) = insert t (parkedIndices occupied t.val) := by
  ext i
  simp only [parkedIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hi
    by_cases he : i = t
    · exact Or.inl he
    · right
      have hn : i.val ≠ t.val := fun h => he (Fin.ext h)
      omega
  · rintro (rfl | hi) <;> omega

theorem parkedIndices_card (t : ℕ) (ht : t ≤ occupied.card) :
    (parkedIndices occupied t).card = t := by
  induction t with
  | zero => simp [parkedIndices]
  | succ t ih =>
    have hlt : t < occupied.card := by omega
    rw [parkedIndices_step (occupied := occupied) ⟨t, hlt⟩,
      Finset.card_insert_of_notMem (by simp [parkedIndices]), ih (by omega)]

/-- Removal and reverse insertion share exactly this unchanged literal
context. The selected original cell and its parked target have the same
literal type height. -/
theorem step_context_agrees (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (ha : 0 < a) (height : Offset sizes → ℕ) (t : Fin occupied.card) :
    ∃ hOld : Disjoint (stable E K ha height t).footprints
        (Boundary.single a (denseAnchor E p a t) (height (E.offset t))).footprints,
      ∃ hNew : Disjoint (stable E K ha height t).footprints
        (Boundary.single a (K.anchor t) (height (E.offset t))).footprints,
        ((stable E K ha height t).append
          (Boundary.single a (denseAnchor E p a t) (height (E.offset t))) hOld).Agrees
            (pose E K ha height t.val) ∧
        ((stable E K ha height t).append
          (Boundary.single a (K.anchor t) (height (E.offset t))) hNew).Agrees
            (pose E K ha height (t.val + 1)) := by
  let f := poseEmbedding E K ha t.val
  let g := poseEmbedding E K ha (t.val + 1)
  let hh (i : Fin occupied.card) := height (E.offset i)
  have hf := pose_pairwiseDisjoint E K ha t.val
  have hg := pose_pairwiseDisjoint E K ha (t.val + 1)
  have hrest : (((Finset.univ : Finset (Fin occupied.card)).erase t) : Set (Fin occupied.card)).PairwiseDisjoint
      (fun i => (square a (f i)).finsetCells) :=
    fun {_} _ {_} _ hij => hf (Finset.mem_univ _) (Finset.mem_univ _) hij
  have hOld : Disjoint (stable E K ha height t).footprints
      (Boundary.single a (f t) (hh t)).footprints := by
    rw [Boundary.single_footprints, stable, Boundary.ofIndexed_footprints]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, hi, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp (hf (Finset.mem_univ i) (Finset.mem_univ t) (Finset.mem_erase.mp hi).1) hu hv
  have hNew : Disjoint (stable E K ha height t).footprints
      (Boundary.single a (g t) (hh t)).footprints := by
    rw [Boundary.single_footprints, stable, Boundary.ofIndexed_footprints]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, hi, hu⟩ := Finset.mem_biUnion.mp hu
    have hne := (Finset.mem_erase.mp hi).1
    have he : poseEmbedding E K ha t.val i = g i := (pose_step_unchanged E K t i hne).symm
    rw [he] at hu
    exact Finset.disjoint_left.mp (hg (Finset.mem_univ i) (Finset.mem_univ t) hne) hu hv
  have hbefore := indexed_erase_append_single_agrees (Finset.univ : Finset (Fin occupied.card)) t
    (Finset.mem_univ _) f f hh hh hrest hf (fun _ _ => ⟨rfl, rfl⟩) hOld
  have hafter := indexed_erase_append_single_agrees (Finset.univ : Finset (Fin occupied.card)) t
    (Finset.mem_univ _) f g hh hh hrest hg (fun i hi =>
      ⟨(pose_step_unchanged E K t i (Finset.mem_erase.mp hi).1).symm, rfl⟩) hNew
  have hft : f t = denseAnchor E p a t := (pose_step_selected E K t).1
  have hgt : g t = K.anchor t := (pose_step_selected E K t).2
  refine ⟨by simpa only [← hft] using hOld, by simpa only [← hgt] using hNew, ?_, ?_⟩
  · simpa only [← hft] using hbefore
  · simpa only [← hgt] using hafter

theorem pose_inventory (E : PeelingOrder occupied axis) {p : Site 2} {a gap : ℕ} (M : ℕ+)
    (K : ParkedTargets E p a (M : ℕ) gap) (ha : 0 < a) (height : Offset sizes → ℕ) (t : ℕ) :
    (pose E K ha height t).inventory M =
      placedInventory M (Finset.univ : Finset (Fin occupied.card))
        (fun i => ⟨denseAnchor E p a i, height (E.offset i)⟩) := by
  rw [pose, Boundary.ofIndexed_inventory]
  simp only [placedInventory_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  refine Fin.cases rfl (fun k => ?_) j
  exact phase_congr M (pose_residue E K t i k)

theorem pose_inventory_preserved (E : PeelingOrder occupied axis) {p : Site 2} {a gap : ℕ} (M : ℕ+)
    (K : ParkedTargets E p a (M : ℕ) gap) (ha : 0 < a) (height : Offset sizes → ℕ) (s t : ℕ) :
    (pose E K ha height s).inventory M = (pose E K ha height t).inventory M := by
  rw [pose_inventory, pose_inventory]

def reverseIndex (occupied : Finset (Offset sizes)) (t : Fin occupied.card) : Fin occupied.card :=
  ⟨occupied.card - (t.val + 1), by have := t.isLt; omega⟩



theorem pose_start_agrees_dense (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (ha : 0 < a) (height : Offset sizes → ℕ) :
    (pose E K ha height 0).Agrees (Boundary.macroSubset p a ha sizes occupied height) := by
  have hanchor (i : Fin occupied.card) : poseEmbedding E K ha 0 i = macroAnchorEmbedding p a ha sizes (E.offset i) := by
    simp [poseEmbedding, poseAnchor, denseAnchor, macroAnchorEmbedding]
  refine ⟨?_, ?_⟩
  · change (Finset.univ.map (poseEmbedding E K ha 0)) = occupied.map (macroAnchorEmbedding p a ha sizes)
    ext u
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨E.offset i, (E.enumeration i).property, (hanchor i).symm⟩
    · rintro ⟨o, ho, rfl⟩
      obtain ⟨i, hi⟩ := E.enumeration.surjective ⟨o, ho⟩
      have hi' : E.offset i = o := congrArg Subtype.val hi
      exact ⟨i, by rw [hanchor, hi']⟩
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    rw [hanchor]
    exact (Boundary.ofIndexed_height _ _ _ _ _ _).trans
      (Boundary.ofIndexed_height _ _ _ _ _ _).symm

def parkingEmbedding (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (ha : 0 < a) : Fin occupied.card ↪ Site 2 :=
  ⟨K.anchor, ParticleTransportPlan.separated_injective ha K.separated⟩

theorem parking_pairwiseDisjoint (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) :
    ((Finset.univ : Finset (Fin occupied.card)) : Set (Fin occupied.card)).PairwiseDisjoint
      fun i => (square a (K.anchor i)).finsetCells :=
  fun {_} _ {_} _ hij => (K.separated _ _ hij).disjoint_finsetCells (Int.natCast_nonneg _)

def parkedBoundary (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (ha : 0 < a) (height : Offset sizes → ℕ) (t : ℕ) : Boundary a :=
  Boundary.ofIndexed a (parkedIndices occupied t) (parkingEmbedding E K ha)
    (fun i => height (E.offset i))
    (fun {_} _ {_} _ hij => parking_pairwiseDisjoint E K (Finset.mem_univ _) (Finset.mem_univ _) hij)

theorem stable_agrees_parked_dense (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (ha : 0 < a) (height : Offset sizes → ℕ) (t : Fin occupied.card) :
    ∃ hc : Disjoint (parkedBoundary E K ha height t.val).footprints
        (Boundary.macroSubset p a ha sizes (remaining E (t.val + 1)) height).footprints,
      (stable E K ha height t).Agrees
        ((parkedBoundary E K ha height t.val).append
          (Boundary.macroSubset p a ha sizes (remaining E (t.val + 1)) height) hc) := by
  let P := parkedBoundary E K ha height t.val
  let D := Boundary.macroSubset p a ha sizes (remaining E (t.val + 1)) height
  have hc : Disjoint P.footprints D.footprints := by
    change Disjoint (parkedBoundary E K ha height t.val).footprints
      (Boundary.macroSubset p a ha sizes (remaining E (t.val + 1)) height).footprints
    rw [parkedBoundary, Boundary.ofIndexed_footprints, Boundary.macroSubset_footprints]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨o, ho, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ho
    exact Finset.disjoint_left.mp
      ((K.clearCarrier i).disjoint_finsetCells (Int.natCast_nonneg _)) hu
      (dense_square_subset_carrier E p a ha j hv)
  refine ⟨hc, ?_, ?_⟩
  · change ((Finset.univ.erase t).map (poseEmbedding E K ha t.val)) =
      (parkedIndices occupied t.val).map (parkingEmbedding E K ha) ∪
        (remaining E (t.val + 1)).map (macroAnchorEmbedding p a ha sizes)
    ext u
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hip : i.val < t.val
      · left
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip⟩, by
          simp [poseEmbedding, poseAnchor, parkingEmbedding, hip]⟩
      · right
        have hin : i.val ≠ t.val := fun he => hi (Fin.ext he)
        exact ⟨E.offset i, (mem_remaining E _ i).mpr (by omega), by
          simp [poseEmbedding, poseAnchor, macroAnchorEmbedding, denseAnchor, hip]⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨o, ho, rfl⟩)
      · have hip := (Finset.mem_filter.mp hi).2
        exact ⟨i, (fun he => by subst i; omega), by
          simp [poseEmbedding, poseAnchor, parkingEmbedding, hip]⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ho
        have hil := (Finset.mem_filter.mp hi).2
        exact ⟨i, (fun he => by subst i; omega), by
          simp [poseEmbedding, poseAnchor, macroAnchorEmbedding, denseAnchor, PeelingOrder.offsetEmbedding,
            show ¬i.val < t.val by omega]⟩
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    have hine := (Finset.mem_erase.mp hi).1
    change (stable E K ha height t).height (poseAnchor E K t.val i) =
      (P.append D hc).height (poseAnchor E K t.val i)
    rw [stable_height]
    change height (E.offset i) = if poseAnchor E K t.val i ∈ P.anchors then
      P.height (poseAnchor E K t.val i) else D.height (poseAnchor E K t.val i)
    by_cases hip : i.val < t.val
    · have hmem : poseAnchor E K t.val i ∈ P.anchors := by
        refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip⟩, ?_⟩
        simp [poseAnchor, parkingEmbedding, hip]
      rw [if_pos hmem]
      have hpos : poseAnchor E K t.val i = parkingEmbedding E K ha i := by
        simp [poseAnchor, parkingEmbedding, hip]
      rw [hpos]
      change height (E.offset i) = (parkedBoundary E K ha height t.val).height (parkingEmbedding E K ha i)
      unfold parkedBoundary
      rw [Boundary.ofIndexed_height]
    · have hnmem : poseAnchor E K t.val i ∉ P.anchors := by
        intro hmem
        obtain ⟨j, hj, hje⟩ := Finset.mem_map.mp hmem
        have hjt := (Finset.mem_filter.mp hj).2
        have he : poseEmbedding E K ha t.val j = poseEmbedding E K ha t.val i := by
          simpa only [poseEmbedding, poseAnchor, if_pos hjt, parkingEmbedding, Function.Embedding.coeFn_mk] using hje
        have hji := (poseEmbedding E K ha t.val).injective he
        subst j
        exact hip hjt
      rw [if_neg hnmem]
      have hpos : poseAnchor E K t.val i = macroAnchorEmbedding p a ha sizes (E.offset i) := by
        simp [poseAnchor, macroAnchorEmbedding, denseAnchor, hip]
      rw [hpos]
      exact (Boundary.ofIndexed_height _ _ _ _ _ _).symm

theorem pose_finish_agrees_parked (E : PeelingOrder occupied axis) {p : Site 2} {a M gap : ℕ}
    (K : ParkedTargets E p a M gap) (ha : 0 < a) (height : Offset sizes → ℕ) :
    (pose E K ha height occupied.card).Agrees (parkedBoundary E K ha height occupied.card) := by
  have he : poseEmbedding E K ha occupied.card = parkingEmbedding E K ha := by
    apply Function.Embedding.ext
    intro i
    change poseAnchor E K occupied.card i = K.anchor i
    exact if_pos i.isLt
  have hi : parkedIndices occupied occupied.card = Finset.univ := by
    ext i
    simp [parkedIndices]
  have hstate : pose E K ha height occupied.card = parkedBoundary E K ha height occupied.card := by
    unfold pose parkedBoundary
    simp only [he, hi]
  exact ⟨congrArg Boundary.anchors hstate, fun u _ => congrArg (fun S : Boundary a => S.height u) hstate⟩



end ContinuousRectangleTilings.DenseDispersalPlan


