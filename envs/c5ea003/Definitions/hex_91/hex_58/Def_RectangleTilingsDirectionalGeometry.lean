-- Prove2me | Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
-- name    : RectangleTilingsDirectionalGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:32:51.655491+00:00
-- url     : https://prove2.me/theorems/9158a742-4ba1-5c25-8804-cc74463830e6
-- title:
--   RectangleTilingsDirectionalGeometry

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
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Axis peeling for nested half-open boxes

Each site outside the inner box has a first coordinate outside its inner
interval. The sign of that failure selects the lower or upper slab. The
result also handles boundary contact through slabs with zero width.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Coordinatewise nesting, allowing coincident endpoints and zero widths. -/
def HalfOpenLatticeBox.IsNestedIn {d : ℕ} (inner outer : HalfOpenLatticeBox d) : Prop :=
  ∀ i, outer.lower i ≤ inner.lower i ∧ inner.lower i ≤ inner.upper i ∧ inner.upper i ≤ outer.upper i

/-- At the cut axis take the lower gap for `upper = false` and the upper
gap for `upper = true`. Earlier axes use the inner intervals. -/
def shellSlab {d : ℕ} (outer inner : HalfOpenLatticeBox d) (i : Fin d) (upper : Bool) :
    HalfOpenLatticeBox d where
  lower j := if j = i then (if upper then inner.upper j else outer.lower j)
    else if j < i then inner.lower j else outer.lower j
  upper j := if j = i then (if upper then outer.upper j else inner.lower j)
    else if j < i then inner.upper j else outer.upper j

theorem shellSlab_normal_width {d : ℕ} (outer inner : HalfOpenLatticeBox d)
    (i : Fin d) (upper : Bool) :
    (shellSlab outer inner i upper).upper i - (shellSlab outer inner i upper).lower i =
      if upper then outer.upper i - inner.upper i else inner.lower i - outer.lower i := by
  cases upper <;> simp [shellSlab]

theorem shellSlab_transverse_width {d : ℕ} (outer inner : HalfOpenLatticeBox d)
    {i j : Fin d} (hji : j ≠ i) (upper : Bool) :
    (shellSlab outer inner i upper).upper j - (shellSlab outer inner i upper).lower j =
      if j < i then inner.upper j - inner.lower j else outer.upper j - outer.lower j := by
  by_cases h : j < i <;> simp [shellSlab, hji, h]



theorem mem_shellSlab_cells_iff {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    (hnest : inner.IsNestedIn outer) (i : Fin d) (upper : Bool) (u : Site d) :
    u ∈ (shellSlab outer inner i upper).cells ↔
      u ∈ outer.cells ∧ (∀ j < i, inner.lower j ≤ u j ∧ u j < inner.upper j) ∧
        (if upper then inner.upper i ≤ u i else u i < inner.lower i) := by
  constructor
  · intro hu
    have hbefore (j : Fin d) (hji : j < i) : inner.lower j ≤ u j ∧ u j < inner.upper j := by
      simpa [shellSlab, ne_of_lt hji, hji] using hu j
    have hside : if upper then inner.upper i ≤ u i else u i < inner.lower i := by
      cases upper
      · exact (show outer.lower i ≤ u i ∧ u i < inner.lower i from by simpa [shellSlab] using hu i).2
      · exact (show inner.upper i ≤ u i ∧ u i < outer.upper i from by simpa [shellSlab] using hu i).1
    refine ⟨?_, hbefore, hside⟩
    intro j
    obtain ⟨hlo, hi, hhi⟩ := hnest j
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact ⟨hlo.trans (hbefore j hji).1, (hbefore j hji).2.trans_le hhi⟩
    · have hur := hu j
      cases upper <;> simp [shellSlab] at hur <;> omega
    · simpa [shellSlab, ne_of_gt hij, not_lt_of_ge hij.le] using hu j
  · rintro ⟨hu, hbefore, hside⟩ j
    rcases lt_trichotomy j i with hji | rfl | hij
    · simpa [shellSlab, ne_of_lt hji, hji] using hbefore j hji
    · have hur := hu j
      cases upper <;> simp [shellSlab] at hside ⊢ <;> omega
    · simpa [shellSlab, ne_of_gt hij, not_lt_of_ge hij.le] using hu j

/-- Distinct signed cut axes give disjoint slabs of the shell. -/
theorem shellSlabs_pairwiseDisjoint {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    (hnest : inner.IsNestedIn outer) :
    (Set.univ : Set (Fin d × Bool)).PairwiseDisjoint
      (fun p => (shellSlab outer inner p.1 p.2).finsetCells) := by
  rintro ⟨i, upper⟩ _ ⟨j, upper'⟩ _ hne
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hi := (mem_shellSlab_cells_iff hnest i upper u).mp
    ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hu)
  have hj := (mem_shellSlab_cells_iff hnest j upper' u).mp
    ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hv)
  have hnot_i : ¬ (inner.lower i ≤ u i ∧ u i < inner.upper i) := by
    have h := hi.2.2
    cases upper <;> simp at h <;> omega
  have hnot_j : ¬ (inner.lower j ≤ u j ∧ u j < inner.upper j) := by
    have h := hj.2.2
    cases upper' <;> simp at h <;> omega
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hnot_i (hj.2.1 i hij)
  · have hwidth := (hnest i).2.1
    have his := hi.2.2
    have hjs := hj.2.2
    cases upper <;> cases upper' <;> simp at his hjs
    · exact hne rfl
    · omega
    · omega
    · exact hne rfl
  · exact hnot_j (hi.2.1 j hji)

/-- The finite shell is the exact union of its signed-axis slabs. -/
theorem shellSlabs_finsetCells {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    (hnest : inner.IsNestedIn outer) :
    (Finset.univ : Finset (Fin d × Bool)).biUnion
      (fun p => (shellSlab outer inner p.1 p.2).finsetCells) =
      outer.finsetCells \ inner.finsetCells := by
  classical
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
    HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · rintro ⟨⟨i, upper⟩, hmem⟩
    have hs := (mem_shellSlab_cells_iff hnest i upper u).mp hmem
    refine ⟨hs.1, ?_⟩
    intro hu
    have hi := hu i
    have hside := hs.2.2
    cases upper <;> simp at hside <;> omega
  · rintro ⟨hu, hunot⟩
    let bad : Finset (Fin d) := Finset.univ.filter (fun i => ¬ (inner.lower i ≤ u i ∧ u i < inner.upper i))
    have hbad : bad.Nonempty := by
      by_contra hn
      apply hunot
      intro i
      by_contra hi
      exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := bad.min' hbad
    have hi : ¬ (inner.lower i ≤ u i ∧ u i < inner.upper i) :=
      (Finset.mem_filter.mp (Finset.min'_mem bad hbad)).2
    have hbefore (j : Fin d) (hji : j < i) : inner.lower j ≤ u j ∧ u j < inner.upper j := by
      by_contra hj
      have hmem : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact (not_lt_of_ge (bad.min'_le j hmem)) hji
    by_cases hside : inner.upper i ≤ u i
    · exact ⟨(i, true), (mem_shellSlab_cells_iff hnest i true u).mpr ⟨hu, hbefore, hside⟩⟩
    · have hlo : u i < inner.lower i := by omega
      exact ⟨(i, false), (mem_shellSlab_cells_iff hnest i false u).mpr ⟨hu, hbefore, hlo⟩⟩

open scoped BigOperators



/-- Finite tilings of pairwise disjoint regions combine into a tiling of their union. -/
theorem FiniteRegionTiling.biUnion {d : ℕ} {P : Finset (Box d)} {ι : Type*}
    (indices : Finset ι) (U : ι → Finset (Site d))
    (hdisj : (indices : Set ι).PairwiseDisjoint U)
    (htile : ∀ i ∈ indices, FiniteRegionTiling P (U i)) : FiniteRegionTiling P (indices.biUnion U) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa using FiniteRegionTiling.empty P
  | @insert i s hi ih =>
    have hsub : (s : Set ι) ⊆ (insert i s : Finset ι) :=
      fun _ h => Finset.mem_insert_of_mem h
    have hiDisj : Disjoint (U i) (s.biUnion U) := by
      apply Finset.disjoint_left.mpr
      intro u hui hu
      obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp hu
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      exact Finset.disjoint_left.mp (hdisj (Finset.mem_insert_self i s) (hsub hj) hne) hui huj
    have hs := ih (fun _ hj _ hk hne => hdisj (hsub hj) (hsub hk) hne)
      (fun j hj => htile j (hsub hj))
    rw [Finset.biUnion_insert]
    exact (htile i (Finset.mem_insert_self i s)).union hs hiDisj

theorem finiteRegionTiling_shell_of_slabs {d : ℕ} {P : Finset (Box d)}
    {outer inner : HalfOpenLatticeBox d} (hnest : inner.IsNestedIn outer)
    (htile : ∀ i upper, FiniteRegionTiling P (shellSlab outer inner i upper).finsetCells) :
    FiniteRegionTiling P (outer.finsetCells \ inner.finsetCells) := by
  rw [← shellSlabs_finsetCells hnest]
  apply FiniteRegionTiling.biUnion
  · simpa using shellSlabs_pairwiseDisjoint hnest
  · rintro ⟨i, upper⟩ _
    exact htile i upper





end ContinuousRectangleTilings


