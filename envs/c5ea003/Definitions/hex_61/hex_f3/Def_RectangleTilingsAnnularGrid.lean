-- Prove2me | Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
-- name    : RectangleTilingsAnnularGrid
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:35:10.027483+00:00
-- url     : https://prove2.me/theorems/61f380b9-e3c1-56f2-9502-b971ee17f035
-- title:
--   RectangleTilingsAnnularGrid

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
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# The grid of cells around a rectangular hole

Each coordinate uses the lower gap, the hole interval, or the upper gap.
Cells with an empty side are omitted, as is the central hole cell.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

def annularGridInterval {d : ℕ} (outer inner : HalfOpenLatticeBox d)
    (i : Fin d) : Option Bool → ℤ × ℤ
  | none => (inner.lower i, inner.upper i)
  | some false => (outer.lower i, inner.lower i)
  | some true => (inner.upper i, outer.upper i)

def annularGridCell {d : ℕ} (outer inner : HalfOpenLatticeBox d)
    (choice : Fin d → Option Bool) : HalfOpenLatticeBox d :=
  ⟨fun i => (annularGridInterval outer inner i (choice i)).1,
   fun i => (annularGridInterval outer inner i (choice i)).2⟩

def AnnularGridValid {d : ℕ} (outer inner : HalfOpenLatticeBox d)
    (c : Fin d → Option Bool) : Prop :=
  (∀ i, (annularGridCell outer inner c).lower i < (annularGridCell outer inner c).upper i) ∧
    ∃ i, c i ≠ none

noncomputable def annularGridChoices {d : ℕ} (outer inner : HalfOpenLatticeBox d) :
    Finset (Fin d → Option Bool) := by
  classical
  exact Finset.univ.filter (AnnularGridValid outer inner)

theorem mem_annularGridChoices {d : ℕ} (outer inner : HalfOpenLatticeBox d)
    (c : Fin d → Option Bool) :
    c ∈ annularGridChoices outer inner ↔ AnnularGridValid outer inner c := by
  classical
  simp [annularGridChoices]

private theorem in_annularGridInterval_imp_outer {d : ℕ}
    {outer inner : HalfOpenLatticeBox d} (h : inner.IsNestedIn outer) (i : Fin d)
    (c : Option Bool) {z : ℤ}
    (hz : (annularGridInterval outer inner i c).1 ≤ z ∧ z < (annularGridInterval outer inner i c).2) :
    outer.lower i ≤ z ∧ z < outer.upper i := by
  have hn := h i
  cases c with
  | none => simp only [annularGridInterval] at hz; omega
  | some b => cases b <;> simp only [annularGridInterval] at hz <;> omega

private theorem annularGridInterval_injective_at_site {d : ℕ}
    {outer inner : HalfOpenLatticeBox d} (h : inner.IsNestedIn outer) (i : Fin d)
    (c e : Option Bool) {z : ℤ}
    (hc : (annularGridInterval outer inner i c).1 ≤ z ∧ z < (annularGridInterval outer inner i c).2)
    (he : (annularGridInterval outer inner i e).1 ≤ z ∧ z < (annularGridInterval outer inner i e).2) :
    c = e := by
  have hn := h i
  cases c with
  | none =>
    cases e with
    | none => rfl
    | some b => cases b <;> simp only [annularGridInterval] at hc he <;> omega
  | some a =>
    cases e with
    | none => cases a <;> simp only [annularGridInterval] at hc he <;> omega
    | some b =>
      cases a <;> cases b <;> first | rfl | (simp only [annularGridInterval] at hc he; omega)

theorem annularGridCells_pairwiseDisjoint {d : ℕ}
    {outer inner : HalfOpenLatticeBox d} (h : inner.IsNestedIn outer) :
    (annularGridChoices outer inner : Set (Fin d → Option Bool)).PairwiseDisjoint
      (fun c => (annularGridCell outer inner c).finsetCells) := by
  intro c _ e _ hne
  apply Finset.disjoint_left.mpr
  intro u hc he
  apply hne
  funext i
  exact annularGridInterval_injective_at_site h i (c i) (e i)
    (((annularGridCell outer inner c).mem_finsetCells_iff u).mp hc i)
    (((annularGridCell outer inner e).mem_finsetCells_iff u).mp he i)

/-- The surviving cells give an exact finite partition of the shell. -/
theorem annularGridCells_cover {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    (h : inner.IsNestedIn outer) :
    (annularGridChoices outer inner).biUnion (fun c => (annularGridCell outer inner c).finsetCells) =
      outer.finsetCells \ inner.finsetCells := by
  classical
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_sdiff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · rintro ⟨c, hc, hu⟩
    refine ⟨fun i => in_annularGridInterval_imp_outer h i (c i) (hu i), ?_⟩
    intro hin
    obtain ⟨i, hi⟩ := ((mem_annularGridChoices outer inner c).mp hc).2
    have hu' := hu i
    have hi' := hin i
    change (annularGridInterval outer inner i (c i)).1 ≤ u i ∧
      u i < (annularGridInterval outer inner i (c i)).2 at hu'
    cases hc : c i with
    | none => exact hi hc
    | some b =>
      cases b <;> simp only [hc, annularGridInterval] at hu' <;> omega
  · rintro ⟨hout, hin⟩
    let c (i : Fin d) : Option Bool :=
      if u i < inner.lower i then some false else if u i < inner.upper i then none else some true
    have hu : u ∈ (annularGridCell outer inner c).cells := by
      intro i
      have hu' := hout i
      change (annularGridInterval outer inner i (c i)).1 ≤ u i ∧
        u i < (annularGridInterval outer inner i (c i)).2
      by_cases hlo : u i < inner.lower i
      · simpa [c, hlo, annularGridInterval] using And.intro hu'.1 hlo
      · by_cases hhi : u i < inner.upper i
        · simpa [c, hlo, hhi, annularGridInterval] using And.intro (le_of_not_gt hlo) hhi
        · simpa [c, hlo, hhi, annularGridInterval] using And.intro (le_of_not_gt hhi) hu'.2
    refine ⟨c, (mem_annularGridChoices outer inner c).mpr ⟨fun i => (hu i).1.trans_lt (hu i).2, ?_⟩, hu⟩
    by_contra! hc
    apply hin
    intro i
    have hu' := hu i
    change (annularGridInterval outer inner i (c i)).1 ≤ u i ∧
      u i < (annularGridInterval outer inner i (c i)).2 at hu'
    simpa only [hc i, annularGridInterval] using hu'

theorem annularGridChoices_card_le {d : ℕ} (outer inner : HalfOpenLatticeBox d) :
    (annularGridChoices outer inner).card ≤ 3 ^ d := by
  classical
  unfold annularGridChoices
  exact (Finset.card_filter_le _ _).trans (by simp)



/-- Adjacent nonempty shell cells differ at one coordinate, with the
hole interval used on one side of the step. -/
def AnnularGridAdjacent {d : ℕ} (outer inner : HalfOpenLatticeBox d)
    (a b : Fin d → Option Bool) : Prop :=
  AnnularGridValid outer inner a ∧ AnnularGridValid outer inner b ∧ ∃ i,
    ((a i = none ∧ b i ≠ none) ∨ (b i = none ∧ a i ≠ none)) ∧ ∀ j ≠ i, a j = b j

theorem annularGridAdjacent_symm {d : ℕ} (outer inner : HalfOpenLatticeBox d) :
    Symmetric (AnnularGridAdjacent outer inner) := by
  rintro a b ⟨ha, hb, i, hi, he⟩
  exact ⟨hb, ha, i, hi.symm, fun j hj => (he j hj).symm⟩

/-- Adjacent choices share an entire transverse face, not just a corner. -/
theorem annularGridAdjacent_share_face {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    {a b : Fin d → Option Bool} (h : AnnularGridAdjacent outer inner a b) :
    ∃ i, ((annularGridCell outer inner a).upper i = (annularGridCell outer inner b).lower i ∨
        (annularGridCell outer inner b).upper i = (annularGridCell outer inner a).lower i) ∧
      ∀ j ≠ i, (annularGridCell outer inner a).lower j = (annularGridCell outer inner b).lower j ∧
        (annularGridCell outer inner a).upper j = (annularGridCell outer inner b).upper j := by
  obtain ⟨_, _, i, hi, he⟩ := h
  refine ⟨i, ?_, fun j hj => ?_⟩
  · rcases hi with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · cases hc : b i with
      | none => exact (hb hc).elim
      | some c => cases c <;> simp [annularGridCell, annularGridInterval, ha, hc]
    · cases hc : a i with
      | none => exact (ha hc).elim
      | some c => cases c <;> simp [annularGridCell, annularGridInterval, hb, hc]
  · simp [annularGridCell, he j hj]

private def annularSingleChoice {d : ℕ} (j : Fin d) (s : Option Bool) : Fin d → Option Bool :=
  Function.update (fun _ => none) j s

private theorem annularSingleChoice_valid {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    (hinner : ∀ i, inner.lower i < inner.upper i) (j : Fin d) (s : Option Bool) (hs : s ≠ none)
    (hw : (annularGridInterval outer inner j s).1 < (annularGridInterval outer inner j s).2) :
    AnnularGridValid outer inner (annularSingleChoice j s) := by
  refine ⟨fun i => ?_, ⟨j, by simpa [annularSingleChoice] using hs⟩⟩
  by_cases hi : i = j
  · subst i
    simpa [annularGridCell, annularSingleChoice] using hw
  · simpa [annularGridCell, annularSingleChoice, Function.update_of_ne hi, annularGridInterval]
      using hinner i

private theorem annularGrid_from_single {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    (hinner : ∀ i, inner.lower i < inner.upper i)
    (c : Fin d → Option Bool) (hc : AnnularGridValid outer inner c)
    (j : Fin d) (hj : c j ≠ none) :
    Relation.ReflTransGen (AnnularGridAdjacent outer inner) (annularSingleChoice j (c j)) c := by
  classical
  let mask (s : Finset (Fin d)) (i : Fin d) : Option Bool :=
    if i = j ∨ i ∈ s then c i else none
  have hvalid (s : Finset (Fin d)) : AnnularGridValid outer inner (mask s) := by
    refine ⟨fun i => ?_, ⟨j, by simpa [mask] using hj⟩⟩
    by_cases hi : i = j ∨ i ∈ s
    · simpa [annularGridCell, mask, hi] using hc.1 i
    · simpa [annularGridCell, mask, hi, annularGridInterval] using hinner i
  have hreach (s : Finset (Fin d)) :
      Relation.ReflTransGen (AnnularGridAdjacent outer inner) (mask ∅) (mask s) := by
    induction s using Finset.induction_on with
    | empty => exact .refl
    | @insert i s his ih =>
      have he (k : Fin d) (hk : k ≠ i) : mask s k = mask (insert i s) k := by
        simp [mask, Finset.mem_insert, hk]
      by_cases hij : i = j
      · have heq : mask s = mask (insert i s) := by
          funext k
          by_cases hk : k = i
          · subst k
            simp [mask, hij]
          · exact he k hk
        rwa [← heq]
      · by_cases hci : c i = none
        · have heq : mask s = mask (insert i s) := by
            funext k
            by_cases hk : k = i
            · subst k
              simp [mask, hci]
            · exact he k hk
          rwa [← heq]
        · apply Relation.ReflTransGen.tail ih
          refine ⟨hvalid s, hvalid (insert i s), i, Or.inl ⟨?_, ?_⟩, he⟩
          · simp [mask, hij, his]
          · simpa [mask] using hci
  have h0 : mask ∅ = annularSingleChoice j (c j) := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [mask, annularSingleChoice]
    · simp [mask, annularSingleChoice, hk]
  have h1 : mask Finset.univ = c := by funext k; simp [mask]
  rw [← h0, ← h1]
  exact hreach Finset.univ

private theorem annularGrid_single_to_distinct_single {d : ℕ}
    {outer inner : HalfOpenLatticeBox d} (hinner : ∀ i, inner.lower i < inner.upper i)
    {j k : Fin d} (hjk : j ≠ k) (a b : Option Bool) (ha : a ≠ none) (hb : b ≠ none)
    (hA : (annularGridInterval outer inner j a).1 < (annularGridInterval outer inner j a).2)
    (hB : (annularGridInterval outer inner k b).1 < (annularGridInterval outer inner k b).2) :
    Relation.ReflTransGen (AnnularGridAdjacent outer inner) (annularSingleChoice j a)
      (annularSingleChoice k b) := by
  let x := annularSingleChoice j a
  let y := annularSingleChoice k b
  let z := Function.update x k b
  have hX := annularSingleChoice_valid hinner j a ha hA
  have hY := annularSingleChoice_valid hinner k b hb hB
  have hZ : AnnularGridValid outer inner z := by
    refine ⟨fun i => ?_, ⟨k, by simpa [z] using hb⟩⟩
    by_cases hi : i = k
    · subst i
      simpa [annularGridCell, z] using hB
    · simpa [annularGridCell, z, Function.update_of_ne hi] using hX.1 i
  have hXZ : AnnularGridAdjacent outer inner x z := by
    refine ⟨hX, hZ, k, Or.inl ⟨?_, ?_⟩, fun i hi => ?_⟩
    · simp [x, annularSingleChoice, Function.update_of_ne hjk.symm]
    · simpa [z] using hb
    · simp [z, Function.update_of_ne hi]
  have hZY : AnnularGridAdjacent outer inner z y := by
    refine ⟨hZ, hY, j, Or.inr ⟨?_, ?_⟩, fun i hi => ?_⟩
    · simp [y, annularSingleChoice, Function.update_of_ne hjk]
    · simpa [z, x, annularSingleChoice, Function.update_of_ne hjk] using ha
    · by_cases hk : i = k
      · subst i
        simp [z, y, annularSingleChoice]
      · simp [z, x, y, annularSingleChoice, Function.update_of_ne hi, Function.update_of_ne hk]
  exact (Relation.ReflTransGen.single hXZ).tail hZY

/-- The shell-cell graph is connected when the hole leaves a genuine
gap in each of two different coordinate directions. -/
theorem annularGrid_connected {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    (hinner : ∀ i, inner.lower i < inner.upper i)
    (j k : Fin d) (hjk : j ≠ k) (a b : Bool)
    (hA : (annularGridInterval outer inner j (some a)).1 <
      (annularGridInterval outer inner j (some a)).2)
    (hB : (annularGridInterval outer inner k (some b)).1 <
      (annularGridInterval outer inner k (some b)).2)
    (x y : Fin d → Option Bool) (hx : AnnularGridValid outer inner x)
    (hy : AnnularGridValid outer inner y) :
    Relation.ReflTransGen (AnnularGridAdjacent outer inner) x y := by
  have hs := Relation.ReflTransGen.symmetric (annularGridAdjacent_symm outer inner)
  have hroot (c : Fin d → Option Bool) (hc : AnnularGridValid outer inner c) :
      Relation.ReflTransGen (AnnularGridAdjacent outer inner) c (annularSingleChoice j (some a)) := by
    obtain ⟨i, hi⟩ := hc.2
    have horigin := hs (annularGrid_from_single hinner c hc i hi)
    have hw := hc.1 i
    change (annularGridInterval outer inner i (c i)).1 <
      (annularGridInterval outer inner i (c i)).2 at hw
    refine horigin.trans ?_
    by_cases hij : i = j
    · subst i
      have hspare := annularGrid_single_to_distinct_single hinner hjk (c j) (some b)
        hi (by simp) hw hB
      exact hspare.trans (annularGrid_single_to_distinct_single hinner hjk.symm (some b) (some a)
        (by simp) (by simp) hB hA)
    · exact annularGrid_single_to_distinct_single hinner hij (c i) (some a)
        hi (by simp) hw hA
  exact (hroot x hx).trans (hs (hroot y hy))

end ContinuousRectangleTilings


