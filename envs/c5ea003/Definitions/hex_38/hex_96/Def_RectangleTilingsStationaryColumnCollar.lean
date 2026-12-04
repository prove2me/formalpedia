-- Prove2me | Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
-- name    : RectangleTilingsStationaryColumnCollar
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:33:04.541775+00:00
-- url     : https://prove2.me/theorems/38963d62-cf75-56a4-b02c-18d4a287fc7e
-- title:
--   RectangleTilingsStationaryColumnCollar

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Pair the six available face collars with distinct edge extensions. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.StationaryColumnCollar

def nextAxis (i : Fin 3) : Fin 3 := i + 1

theorem nextAxis_ne (i : Fin 3) : nextAxis i ≠ i := by
  revert i
  decide

def faceCode (f : Fin 3 × Bool) : Fin 3 → Option Bool :=
  Function.update (fun _ => none) f.1 (some f.2)

def edgeCode (selected : Fin 3 → Bool) (f : Fin 3 × Bool) : Fin 3 → Option Bool :=
  Function.update (faceCode f) (nextAxis f.1) (some (selected (nextAxis f.1)))

theorem faceCode_present (f : Fin 3 × Bool) (k : Fin 3) : faceCode f k ≠ none ↔ k = f.1 := by
  by_cases h : k = f.1
  · subst k; simp [faceCode]
  · simp [faceCode, Function.update_of_ne h, h]

theorem edgeCode_present (selected : Fin 3 → Bool) (f : Fin 3 × Bool) (k : Fin 3) :
    edgeCode selected f k ≠ none ↔ k = f.1 ∨ k = nextAxis f.1 := by
  by_cases h : k = nextAxis f.1
  · subst k; simp [edgeCode]
  · simp [edgeCode, Function.update_of_ne h, faceCode_present, h]

theorem faceCode_injective : Function.Injective faceCode := by
  intro f g h
  have hAxis : f.1 = g.1 := (faceCode_present g f.1).mp (h ▸ (faceCode_present f f.1).mpr rfl)
  have hSide := congrFun h f.1
  rw [hAxis] at hSide
  have hSame : faceCode f g.1 = some f.2 := by rw [← hAxis]; simp [faceCode]
  rw [hSame] at hSide
  simp only [faceCode, Function.update_self, Option.some.injEq] at hSide
  exact Prod.ext hAxis hSide

theorem edgeCode_injective (selected : Fin 3 → Bool) : Function.Injective (edgeCode selected) := by
  intro f g h
  have hDist : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3,
      (k = i ∨ k = nextAxis i) ∧ k ≠ j ∧ k ≠ nextAxis j := by decide
  have hAxis : f.1 = g.1 := by
    by_contra hne
    obtain ⟨k, hk, h₁, h₂⟩ := hDist f.1 g.1 hne
    have hh : edgeCode selected g k ≠ none := h ▸ (edgeCode_present selected f k).mpr hk
    exact ((edgeCode_present selected g k).mp hh).elim h₁ h₂
  have hSide := congrFun h f.1
  have hNe : f.1 ≠ nextAxis f.1 := (nextAxis_ne f.1).symm
  rw [show edgeCode selected f f.1 = some f.2 by simp [edgeCode, faceCode, Function.update_of_ne hNe], hAxis] at hSide
  have hNe' : g.1 ≠ nextAxis g.1 := (nextAxis_ne g.1).symm
  simp only [edgeCode, faceCode, Function.update_of_ne hNe', Function.update_self, Option.some.injEq] at hSide
  exact Prod.ext hAxis hSide

theorem faceCode_ne_edgeCode (selected : Fin 3 → Bool) (f g : Fin 3 × Bool) :
    faceCode f ≠ edgeCode selected g := by
  intro h
  have h₁ := (faceCode_present f g.1).mp (h.symm ▸ (edgeCode_present selected g g.1).mpr (Or.inl rfl))
  have h₂ := (faceCode_present f (nextAxis g.1)).mp
    (h.symm ▸ (edgeCode_present selected g (nextAxis g.1)).mpr (Or.inr rfl))
  exact nextAxis_ne g.1 (h₂.trans h₁.symm)

def availableFaces (outer inner : HalfOpenLatticeBox 3) : Finset (Fin 3 × Bool) :=
  Finset.univ.filter fun f =>
    (annularGridInterval outer inner f.1 (some f.2)).1 < (annularGridInterval outer inner f.1 (some f.2)).2

theorem availableFaces_card_le (outer inner : HalfOpenLatticeBox 3) : (availableFaces outer inner).card ≤ 6 := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Fintype.card_prod]

theorem faceCode_mem_choices {outer inner : HalfOpenLatticeBox 3}
    (hInner : ∀ j, inner.lower j < inner.upper j) (f : Fin 3 × Bool) (hf : f ∈ availableFaces outer inner) :
    faceCode f ∈ annularGridChoices outer inner := by
  apply (mem_annularGridChoices _ _ _).mpr
  refine ⟨?_, ⟨f.1, (faceCode_present f f.1).mpr rfl⟩⟩
  intro j
  by_cases hj : j = f.1
  · subst j
    simpa [annularGridCell, faceCode] using (Finset.mem_filter.mp hf).2
  · simpa [annularGridCell, faceCode, Function.update_of_ne hj, annularGridInterval] using hInner j

theorem edgeCode_mem_choices {outer inner : HalfOpenLatticeBox 3}
    (hInner : ∀ j, inner.lower j < inner.upper j) (selected : Fin 3 → Bool)
    (hSelected : ∀ j, (j, selected j) ∈ availableFaces outer inner)
    (f : Fin 3 × Bool) (hf : f ∈ availableFaces outer inner) :
    edgeCode selected f ∈ annularGridChoices outer inner := by
  apply (mem_annularGridChoices _ _ _).mpr
  refine ⟨?_, ⟨f.1, (edgeCode_present selected f f.1).mpr (Or.inl rfl)⟩⟩
  intro j
  by_cases hj : j = nextAxis f.1
  · subst j
    simpa [annularGridCell, edgeCode] using (Finset.mem_filter.mp (hSelected (nextAxis f.1))).2
  · have h := ((mem_annularGridChoices _ _ _).mp (faceCode_mem_choices hInner f hf)).1 j
    simpa [annularGridCell, edgeCode, Function.update_of_ne hj] using h

def facePatch (outer inner : HalfOpenLatticeBox 3) (selected : Fin 3 → Bool) (f : Fin 3 × Bool) :
    HalfOpenLatticeBox 3 :=
  let B := annularGridCell outer inner (faceCode f)
  let j := nextAxis f.1
  B.axisSlab j (if selected j then inner.lower j else outer.lower j)
    (if selected j then outer.upper j else inner.upper j)

theorem facePatch_support (outer inner : HalfOpenLatticeBox 3) (selected : Fin 3 → Bool) (f : Fin 3 × Bool) :
    (facePatch outer inner selected f).lower f.1 = (annularGridInterval outer inner f.1 (some f.2)).1 ∧
    (facePatch outer inner selected f).upper f.1 = (annularGridInterval outer inner f.1 (some f.2)).2 := by
  have h := (nextAxis_ne f.1).symm
  simp [facePatch, HalfOpenLatticeBox.axisSlab, annularGridCell, faceCode, Function.update_of_ne h]

theorem facePatch_cells {outer inner : HalfOpenLatticeBox 3} (hNested : inner.IsNestedIn outer)
    (selected : Fin 3 → Bool) (f : Fin 3 × Bool) :
    (facePatch outer inner selected f).finsetCells =
      (annularGridCell outer inner (faceCode f)).finsetCells ∪
        (annularGridCell outer inner (edgeCode selected f)).finsetCells := by
  classical
  let B := annularGridCell outer inner (faceCode f)
  let E := annularGridCell outer inner (edgeCode selected f)
  let j := nextAxis f.1
  have hNe : j ≠ f.1 := nextAxis_ne f.1
  have hB : B = B.axisSlab j (inner.lower j) (inner.upper j) := by
    apply HalfOpenLatticeBox.ext <;> funext k <;> by_cases hk : k = j
    · subst k; simp [B, annularGridCell, annularGridInterval, faceCode, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hNe]
    · simp [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk]
    · subst k; simp [B, annularGridCell, annularGridInterval, faceCode, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hNe]
    · simp [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk]
  have hE : E = B.axisSlab j (annularGridInterval outer inner j (some (selected j))).1
      (annularGridInterval outer inner j (some (selected j))).2 := by
    apply HalfOpenLatticeBox.ext <;> funext k <;> by_cases hk : k = j
    · subst k; simp [E, edgeCode, annularGridCell, HalfOpenLatticeBox.axisSlab, j]
    · have hk' : k ≠ nextAxis f.1 := hk
      simp [E, B, edgeCode, annularGridCell, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk, Function.update_of_ne hk']
    · subst k; simp [E, edgeCode, annularGridCell, HalfOpenLatticeBox.axisSlab, j]
    · have hk' : k ≠ nextAxis f.1 := hk
      simp [E, B, edgeCode, annularGridCell, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk, Function.update_of_ne hk']
  change (B.axisSlab j _ _).finsetCells = B.finsetCells ∪ E.finsetCells
  have h₁ := hNested j
  cases hs : selected j
  · simp only [Bool.false_eq_true, if_false]
    rw [hE, hs]
    change (B.axisSlab j (outer.lower j) (inner.upper j)).finsetCells =
      B.finsetCells ∪ (B.axisSlab j (outer.lower j) (inner.lower j)).finsetCells
    have hh := B.axisSlab_finsetCells_split j (outer.lower j) (inner.lower j) (inner.upper j) h₁.1 h₁.2.1
    rw [← hB, Finset.union_comm] at hh
    exact hh.symm
  · simp only [if_true]
    rw [hE, hs]
    change (B.axisSlab j (inner.lower j) (outer.upper j)).finsetCells =
      B.finsetCells ∪ (B.axisSlab j (inner.upper j) (outer.upper j)).finsetCells
    have hh := B.axisSlab_finsetCells_split j (inner.lower j) (inner.upper j) (outer.upper j) h₁.2.1 h₁.2.2
    rw [← hB] at hh
    exact hh.symm

def unassignedCells (outer inner : HalfOpenLatticeBox 3) (selected : Fin 3 → Bool) : Finset (Fin 3 → Option Bool) :=
  annularGridChoices outer inner \ ((availableFaces outer inner).image faceCode ∪
    (availableFaces outer inner).image (edgeCode selected))



theorem unassignedCell_two_directions {outer inner : HalfOpenLatticeBox 3} {selected : Fin 3 → Bool}
    {c : Fin 3 → Option Bool} (hc : c ∈ unassignedCells outer inner selected) :
    ∃ i j : Fin 3, i ≠ j ∧ c i ≠ none ∧ c j ≠ none := by
  have h := Finset.mem_sdiff.mp hc
  obtain ⟨hValid, i, hi⟩ := (mem_annularGridChoices _ _ _).mp h.1
  by_contra hTwo
  cases he : c i with
  | none => exact hi he
  | some b =>
    have hEq : c = faceCode (i, b) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [faceCode, he]
      · have hNone : c j = none := by
          by_contra hn
          exact hTwo ⟨i, j, Ne.symm hj, hi, hn⟩
        simpa [faceCode, Function.update_of_ne hj] using hNone
    have hFace : (i, b) ∈ availableFaces outer inner := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hi := hValid i
      simpa [annularGridCell, he] using hi
    exact h.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, b), hFace, hEq.symm⟩))

/-- The paired face prisms and the unused edge and corner pieces cover the
whole literal collar exactly. None of the physical hole is in the cover. -/
theorem collar_partition {outer inner : HalfOpenLatticeBox 3} (hNested : inner.IsNestedIn outer)
    (hInner : ∀ j, inner.lower j < inner.upper j) (selected : Fin 3 → Bool)
    (hSelected : ∀ j, (j, selected j) ∈ availableFaces outer inner) :
    let F := availableFaces outer inner
    let U := unassignedCells outer inner selected
    let patch := fun f => (facePatch outer inner selected f).finsetCells
    let cell := fun c => (annularGridCell outer inner c).finsetCells
    (F : Set (Fin 3 × Bool)).PairwiseDisjoint patch ∧
    (U : Set (Fin 3 → Option Bool)).PairwiseDisjoint cell ∧
    Disjoint (F.biUnion patch) (U.biUnion cell) ∧
    F.biUnion patch ∪ U.biUnion cell = outer.finsetCells \ inner.finsetCells := by
  intro F U patch cell
  have hDisj := annularGridCells_pairwiseDisjoint hNested
  have hCell (f : Fin 3 × Bool) : patch f = cell (faceCode f) ∪ cell (edgeCode selected f) :=
    facePatch_cells hNested selected f
  have hFace (f : Fin 3 × Bool) (hf : f ∈ F) : faceCode f ∈ annularGridChoices outer inner :=
    faceCode_mem_choices hInner f hf
  have hEdge (f : Fin 3 × Bool) (hf : f ∈ F) : edgeCode selected f ∈ annularGridChoices outer inner :=
    edgeCode_mem_choices hInner selected hSelected f hf
  have hRest (c : Fin 3 → Option Bool) (hc : c ∈ U) : c ∈ annularGridChoices outer inner :=
    (Finset.mem_sdiff.mp hc).1
  refine ⟨?_, fun _ hc _ hd hne => hDisj (hRest _ hc) (hRest _ hd) hne, ?_, ?_⟩
  · intro f hf g hg hne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    rw [hCell] at hu hv
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.disjoint_left.mp (hDisj (hFace f hf) (hFace g hg) (faceCode_injective.ne hne)) hu hv
    · exact Finset.disjoint_left.mp (hDisj (hFace f hf) (hEdge g hg) (faceCode_ne_edgeCode selected f g)) hu hv
    · exact Finset.disjoint_left.mp (hDisj (hEdge f hf) (hFace g hg) (faceCode_ne_edgeCode selected g f).symm) hu hv
    · exact Finset.disjoint_left.mp (hDisj (hEdge f hf) (hEdge g hg) ((edgeCode_injective selected).ne hne)) hu hv
  · apply Finset.disjoint_left.mpr
    intro u hL hR
    obtain ⟨f, hf, hu⟩ := Finset.mem_biUnion.mp hL
    obtain ⟨c, hc, hv⟩ := Finset.mem_biUnion.mp hR
    have hNot := (Finset.mem_sdiff.mp hc).2
    rw [hCell] at hu
    rcases Finset.mem_union.mp hu with hu | hu
    · have hne : faceCode f ≠ c := fun he => hNot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f, hf, he⟩))
      exact Finset.disjoint_left.mp (hDisj (hFace f hf) (hRest c hc) hne) hu hv
    · have hne : edgeCode selected f ≠ c := fun he => hNot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, hf, he⟩))
      exact Finset.disjoint_left.mp (hDisj (hEdge f hf) (hRest c hc) hne) hu hv
  · rw [← annularGridCells_cover hNested]
    ext u
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with h | h
      · obtain ⟨f, hf, h⟩ := Finset.mem_biUnion.mp h
        rw [hCell] at h
        rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_biUnion.mpr ⟨_, hFace f hf, h⟩
        · exact Finset.mem_biUnion.mpr ⟨_, hEdge f hf, h⟩
      · obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_biUnion.mpr ⟨c, hRest c hc, h⟩
    · intro hu
      obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.mp hu
      by_cases hUsed : c ∈ F.image faceCode ∪ F.image (edgeCode selected)
      · apply Finset.mem_union_left
        rcases Finset.mem_union.mp hUsed with hf | hf
        · obtain ⟨f, hF, he⟩ := Finset.mem_image.mp hf
          rw [← he] at h
          exact Finset.mem_biUnion.mpr ⟨f, hF, (hCell f).symm ▸ Finset.mem_union_left _ h⟩
        · obtain ⟨f, hF, he⟩ := Finset.mem_image.mp hf
          rw [← he] at h
          exact Finset.mem_biUnion.mpr ⟨f, hF, (hCell f).symm ▸ Finset.mem_union_right _ h⟩
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_sdiff.mpr ⟨hc, hUsed⟩, h⟩)

end ContinuousRectangleTilings.StationaryColumnCollar


