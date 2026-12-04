-- Prove2me | Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
-- name    : RectangleTilingsRoutedFragmentHoles
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:25:29.670895+00:00
-- url     : https://prove2.me/theorems/bb12a89d-db4f-5be6-a130-bebf6dac494d
-- title:
--   RectangleTilingsRoutedFragmentHoles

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_0e.hex_d6.Def_RectangleTilingsRoutedFatComplex
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes

/-!
# Literal rectangular punctures from routed face packets

Outer face windows are retained. Routing uses their canonical trimmed
windows, so the resulting packet boxes have a real positive collar.
Clipping at the original shared face produces the exact holes in each cell.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
namespace RoutedFragmentHoles

open scoped BigOperators

theorem clipBoxAtFace_bounds (B : HalfOpenLatticeBox 3) (axis : Fin 3) (level : ℤ)
    (positive : Bool) (hl : B.lower axis ≤ level) (hu : level ≤ B.upper axis) (j : Fin 3) :
    B.lower j ≤ (clipBoxAtFace B axis level positive).lower j ∧
      (clipBoxAtFace B axis level positive).upper j ≤ B.upper j := by
  cases positive <;> rcases eq_or_ne j axis with rfl | hj
  · simpa only [clipBoxAtFace, Bool.false_eq_true, if_false, Function.update_self, le_refl, true_and] using hu
  · simp [clipBoxAtFace, Function.update_of_ne hj]
  · simpa only [clipBoxAtFace, if_true, Function.update_self, le_refl, and_true] using hl
  · simp [clipBoxAtFace, Function.update_of_ne hj]

/-- Each datum is a checked positive packet in the canonical inner window
of its supplied, unchanged outer window. -/
structure Family {V E : Type} (P : Finset (Box 3)) (cell : V → HalfOpenLatticeBox 3)
    (M a K gap : ℕ) where
  source : E → V
  target : E → V
  outer : ∀ e, OrientedFatFaceFrame cell (a * M + gap) (source e) (target e)
  charge : E → RectangleChargeRing P
  packet : ∀ e, DirectedFacePacket (M := M) (a := a) (K := K) P
    ((outer e).trim (a * M) gap le_rfl) (charge e) gap

namespace Family

variable {V E : Type} {P : Finset (Box 3)} {cell : V → HalfOpenLatticeBox 3} {M a K gap : ℕ}
    (F : Family (E := E) P cell M a K gap)

abbrev Index := Σ e : E, Fin (F.packet e).count

def positive (v : V) (e : E) : Bool := by
  classical
  exact decide (v = (F.outer e).frame.upperCell)

def indices [Fintype E] (v : V) : Finset F.Index := by
  classical
  exact Finset.univ.filter (fun p =>
    v = (F.outer p.1).frame.lowerCell ∨ v = (F.outer p.1).frame.upperCell)

def box (v : V) (p : F.Index) : HalfOpenLatticeBox 3 :=
  clipBoxAtFace ((F.packet p.1).boxes p.2) (F.outer p.1).frame.axis
    (F.outer p.1).frame.level (F.positive v p.1)

@[simp] theorem mem_indices [Fintype E] (v : V) (p : F.Index) :
    p ∈ F.indices v ↔ v = (F.outer p.1).frame.lowerCell ∨ v = (F.outer p.1).frame.upperCell := by
  classical
  simp [indices]

theorem owner_eq (v : V) (e : E)
    (h : v = (F.outer e).frame.lowerCell ∨ v = (F.outer e).frame.upperCell) :
    (if F.positive v e then (F.outer e).frame.upperCell else (F.outer e).frame.lowerCell) = v := by
  classical
  by_cases hu : v = (F.outer e).frame.upperCell
  · simp [positive, hu]
  · have hl := h.resolve_right hu
    simp [positive, hu, hl.symm]

theorem literal (v : V) (e : E)
    (h : v = (F.outer e).frame.lowerCell ∨ v = (F.outer e).frame.upperCell) :
    (cell v).finsetCells ∩ (F.packet e).region =
      Finset.univ.biUnion (fun j => (F.box v ⟨e, j⟩).finsetCells) := by
  have ht := ((F.packet e).literalFragments (F.positive v e)).1
  change (cell (if F.positive v e then (F.outer e).frame.upperCell else (F.outer e).frame.lowerCell)).finsetCells ∩
    (F.packet e).region = _ at ht
  rw [F.owner_eq v e h] at ht
  exact ht

theorem thickness (v : V) (p : F.Index) (j : Fin 3) :
    (a : ℤ) ≤ (F.box v p).upper j - (F.box v p).lower j ∧
      (F.box v p).upper j - (F.box v p).lower j ≤ 2 * ((a * M : ℕ) : ℤ) ∧
      (a : ℤ) ∣ (F.box v p).upper j - (F.box v p).lower j :=
  ((F.packet p.1).literalFragments (F.positive v p.1)).2.1 p.2 j

theorem count_le [Fintype E] (v : V) : (F.indices v).card ≤ Fintype.card E * K := by
  classical
  calc
    (F.indices v).card ≤ Fintype.card F.Index := Finset.card_le_univ _
    _ = ∑ e : E, (F.packet e).count := by simp [Index, Fintype.card_sigma]
    _ ≤ ∑ _e : E, K := Finset.sum_le_sum (fun e _ => (F.packet e).count_le)
    _ = Fintype.card E * K := by simp

theorem full_box_margin (ha : 0 < a) (e : E) (j : Fin (F.packet e).count) (k : Fin 3) :
    (F.outer e).frame.box.lower k + (gap : ℤ) ≤ ((F.packet e).boxes j).lower k ∧
      ((F.packet e).boxes j).upper k + (gap : ℤ) ≤ (F.outer e).frame.box.upper k := by
  let inner := (F.outer e).trim (a * M) gap le_rfl
  have hsub : ((F.packet e).boxes j).finsetCells ⊆ inner.frame.box.finsetCells := fun _ hu =>
    (F.packet e).inside (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩)
  have hpos (k : Fin 3) : ((F.packet e).boxes j).lower k < ((F.packet e).boxes j).upper k := by
    have ht := ((F.packet e).thickness j k).1
    omega
  have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hpos hsub k
  have hm := (F.outer e).frame.trim_clearance (a * M) gap le_rfl k
  change _ ≤ inner.frame.box.lower k ∧ inner.frame.box.upper k + (gap : ℤ) ≤ _ at hm
  omega

theorem box_margin (ha : 0 < a) (v : V) (p : F.Index) (k : Fin 3) :
    (F.outer p.1).frame.box.lower k + (gap : ℤ) ≤ (F.box v p).lower k ∧
      (F.box v p).upper k + (gap : ℤ) ≤ (F.outer p.1).frame.box.upper k := by
  have hc : ((F.packet p.1).boxes p.2).lower (F.outer p.1).frame.axis ≤
      (F.outer p.1).frame.level - (a : ℤ) ∧
      (F.outer p.1).frame.level + (a : ℤ) ≤ ((F.packet p.1).boxes p.2).upper (F.outer p.1).frame.axis :=
    ⟨((F.packet p.1).cross p.2).1, ((F.packet p.1).cross p.2).2.1⟩
  have hn := clipBoxAtFace_bounds ((F.packet p.1).boxes p.2) (F.outer p.1).frame.axis
    (F.outer p.1).frame.level (F.positive v p.1) (by omega) (by omega) k
  have hm := F.full_box_margin ha p.1 p.2 k
  change _ ≤ (F.box v p).lower k ∧ (F.box v p).upper k ≤ _ at hn
  omega



theorem box_nested [Fintype E] (ha : 0 < a) (v : V) (p : F.Index) (hp : p ∈ F.indices v) :
    (F.box v p).IsNestedIn (cell v) := by
  have hsub : (F.box v p).finsetCells ⊆ (cell v).finsetCells := by
    intro u hu
    have hmem : u ∈ Finset.univ.biUnion (fun j => (F.box v ⟨p.1, j⟩).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hu⟩
    exact (Finset.mem_inter.mp ((F.literal v p.1 (F.mem_indices v p |>.mp hp)).symm ▸ hmem)).1
  have hpos (j : Fin 3) : (F.box v p).lower j < (F.box v p).upper j := by
    have ht := (F.thickness v p j).1
    omega
  have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hpos hsub
  intro j
  exact ⟨(hb j).1, (hpos j).le, (hb j).2⟩

theorem union_eq_inter [Fintype E] (hcell : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells)
    (v : V) :
    (F.indices v).biUnion (fun p => (F.box v p).finsetCells) =
      (cell v).finsetCells ∩ Finset.univ.biUnion (fun e : E => (F.packet e).region) := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    have hi : u ∈ (cell v).finsetCells ∩ (F.packet p.1).region := by
      rw [F.literal v p.1 ((F.mem_indices v p).mp hp)]
      exact Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hu⟩
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,
      Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, (Finset.mem_inter.mp hi).2⟩⟩
  · intro hu
    obtain ⟨hcellv, hr⟩ := Finset.mem_inter.mp hu
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hr
    have hIncident : v = (F.outer e).frame.lowerCell ∨ v = (F.outer e).frame.upperCell := by
      apply ((F.outer e).key_pair v).mpr
      rcases Finset.mem_union.mp ((F.packet e).incident he) with hs | ht
      · exact Or.inl (by
          by_contra hn
          exact Set.disjoint_left.mp (hcell hn) (((cell v).mem_finsetCells_iff u).mp hcellv)
            (((cell (F.source e)).mem_finsetCells_iff u).mp hs))
      · exact Or.inr (by
          by_contra hn
          exact Set.disjoint_left.mp (hcell hn) (((cell v).mem_finsetCells_iff u).mp hcellv)
            (((cell (F.target e)).mem_finsetCells_iff u).mp ht))
    have hl : u ∈ Finset.univ.biUnion (fun j => (F.box v ⟨e, j⟩).finsetCells) :=
      F.literal v e hIncident ▸ Finset.mem_inter.mpr ⟨hcellv, he⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨⟨e, j⟩, (F.mem_indices v _).mpr hIncident, hj⟩

theorem clip_boundary_clearance (ha : 0 < a) (e : E) (j : Fin (F.packet e).count) (positive : Bool)
    (k : Fin 3) :
    let B := clipBoxAtFace ((F.packet e).boxes j) (F.outer e).frame.axis (F.outer e).frame.level positive
    let owner := if positive then (F.outer e).frame.upperCell else (F.outer e).frame.lowerCell
    (B.lower k = (cell owner).lower k ∨ (gap : ℤ) ≤ B.lower k - (cell owner).lower k) ∧
      (B.upper k = (cell owner).upper k ∨ (gap : ℤ) ≤ (cell owner).upper k - B.upper k) := by
  dsimp only
  have hm := F.full_box_margin ha e j k
  have hD : (0 : ℤ) ≤ (a * M + gap : ℕ) := Int.natCast_nonneg _
  cases positive <;> by_cases hk : k = (F.outer e).frame.axis
  · subst k
    have hl := (F.outer e).frame.lowerDepth
    have hf := (F.outer e).frame.lowerFace
    simp only [Bool.false_eq_true, if_false, clipBoxAtFace, Function.update_self]
    exact ⟨Or.inr (by omega), Or.inl hf.symm⟩
  · have hi := (F.outer e).frame.inset k hk
    simp only [Bool.false_eq_true, if_false, clipBoxAtFace, Function.update_of_ne hk]
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · subst k
    have hu := (F.outer e).frame.upperDepth
    have hf := (F.outer e).frame.upperFace
    simp only [if_true, clipBoxAtFace, Function.update_self]
    exact ⟨Or.inl hf.symm, Or.inr (by omega)⟩
  · have hi := (F.outer e).frame.inset k hk
    simp only [if_true, clipBoxAtFace, Function.update_of_ne hk]
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

theorem boundary_clearance [Fintype E] (ha : 0 < a) (v : V) (p : F.Index) (hp : p ∈ F.indices v)
    (k : Fin 3) :
    ((F.box v p).lower k = (cell v).lower k ∨ (gap : ℤ) ≤ (F.box v p).lower k - (cell v).lower k) ∧
      ((F.box v p).upper k = (cell v).upper k ∨ (gap : ℤ) ≤ (cell v).upper k - (F.box v p).upper k) := by
  have ht := F.clip_boundary_clearance ha p.1 p.2 (F.positive v p.1) k
  change ((F.box v p).lower k = (cell (if F.positive v p.1 then (F.outer p.1).frame.upperCell else
    (F.outer p.1).frame.lowerCell)).lower k ∨ _) ∧ (_ ∨ _) at ht
  rw [F.owner_eq v p.1 ((F.mem_indices v p).mp hp)] at ht
  exact ht

theorem separated [Fintype E] (ha : 0 < a)
    (hOuter : Pairwise fun e f => Disjoint (F.outer e).frame.box.cells (F.outer f).frame.box.cells)
    (v : V) : (F.indices v : Set F.Index).Pairwise fun p q => (F.box v p).SeparatedBy (F.box v q) (gap : ℤ) := by
  intro p _ q _ hpq
  rcases p with ⟨e, j⟩
  rcases q with ⟨f, k⟩
  by_cases hef : e = f
  · subst f
    have hjk : j ≠ k := by rintro rfl; exact hpq rfl
    exact ((F.packet e).literalFragments (F.positive v e)).2.2.2 hjk
  · have hpos (r : F.Index) (s : Fin 3) : (F.box v r).lower s < (F.box v r).upper s := by
      have ht := (F.thickness v r s).1
      omega
    obtain ⟨s, hs⟩ := separatedBy_of_disjoint_margin_boxes gap (hpos ⟨e, j⟩) (hpos ⟨f, k⟩)
      (F.box_margin ha v ⟨e, j⟩) (F.box_margin ha v ⟨f, k⟩) (hOuter hef)
    exact ⟨s, hs.imp (fun hx => by omega) (fun hx => by omega)⟩





def allIndices {ι : Type} [Fintype E] (old : Finset ι) (v : V) : Finset (ι ⊕ F.Index) :=
  old.disjSum (F.indices v)

def allBox {ι : Type} (H : ι → HalfOpenLatticeBox 3) (v : V) : ι ⊕ F.Index → HalfOpenLatticeBox 3 :=
  Sum.elim H (F.box v)

theorem all_union {ι : Type} [Fintype E] (old : Finset ι) (H : ι → HalfOpenLatticeBox 3) (v : V) :
    (F.allIndices old v).biUnion (fun p => (F.allBox H v p).finsetCells) =
      old.biUnion (fun p => (H p).finsetCells) ∪ (F.indices v).biUnion (fun p => (F.box v p).finsetCells) := by
  classical
  ext u
  simp only [allIndices, allBox, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p, hp, hu⟩
    cases p with
    | inl p => exact Or.inl ⟨p, (by simpa only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hp), hu⟩
    | inr p => exact Or.inr ⟨p, (by simpa only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hp), hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
    · exact ⟨Sum.inr p, Finset.inr_mem_disjSum.mpr hp, hu⟩

/-- Every cell's literal residual is a punctured rectangle with the old
holes and the newly clipped face-packet boxes as its actual punctures. -/
theorem residual_eq {ι : Type} [Fintype E]
    (hcell : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells)
    (old : Finset ι) (H : ι → HalfOpenLatticeBox 3) (v : V) :
    ((cell v).finsetCells \ old.biUnion (fun p => (H p).finsetCells)) \
        Finset.univ.biUnion (fun e : E => (F.packet e).region) =
      (cell v).finsetCells \ (F.allIndices old v).biUnion (fun p => (F.allBox H v p).finsetCells) := by
  classical
  rw [F.all_union, F.union_eq_inter hcell]
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
  tauto

theorem all_count_le {ι : Type} [Fintype E] (old : Finset ι) (v : V) :
    (F.allIndices old v).card ≤ old.card + Fintype.card E * K := by
  rw [allIndices, Finset.card_disjSum]
  exact Nat.add_le_add_left (F.count_le v) _

theorem all_nested {ι : Type} [Fintype E] (ha : 0 < a) (old : Finset ι)
    (H : ι → HalfOpenLatticeBox 3) (v : V) (hOld : ∀ p ∈ old, (H p).IsNestedIn (cell v)) :
    ∀ p ∈ F.allIndices old v, (F.allBox H v p).IsNestedIn (cell v) := by
  intro p hp
  cases p with
  | inl p => exact hOld p (by simpa only [allIndices, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hp)
  | inr p => exact F.box_nested ha v p (by simpa only [allIndices, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hp)



theorem all_boundary_clearance {ι : Type} [Fintype E] (ha : 0 < a) (old : Finset ι)
    (H : ι → HalfOpenLatticeBox 3) (v : V)
    (hOld : ∀ p ∈ old, ∀ j,
      ((H p).lower j = (cell v).lower j ∨ (gap : ℤ) ≤ (H p).lower j - (cell v).lower j) ∧
      ((H p).upper j = (cell v).upper j ∨ (gap : ℤ) ≤ (cell v).upper j - (H p).upper j)) :
    ∀ p ∈ F.allIndices old v, ∀ j,
      ((F.allBox H v p).lower j = (cell v).lower j ∨
        (gap : ℤ) ≤ (F.allBox H v p).lower j - (cell v).lower j) ∧
      ((F.allBox H v p).upper j = (cell v).upper j ∨
        (gap : ℤ) ≤ (cell v).upper j - (F.allBox H v p).upper j) := by
  intro p hp j
  cases p with
  | inl p => exact hOld p (by simpa only [allIndices, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hp) j
  | inr p => exact F.boundary_clearance ha v p (by simpa only [allIndices, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hp) j

end Family

theorem separatedBy_of_one_margin {d : ℕ} {A B outer : HalfOpenLatticeBox d} (gap : ℕ)
    (hA : ∀ j, A.lower j < A.upper j) (hB : ∀ j, B.lower j < B.upper j)
    (hm : ∀ j, outer.lower j + (gap : ℤ) ≤ A.lower j ∧ A.upper j + (gap : ℤ) ≤ outer.upper j)
    (hD : Disjoint outer.cells B.cells) : A.SeparatedBy B (gap : ℤ) := by
  have hOuter (j : Fin d) : outer.lower j < outer.upper j := by
    have hp := hA j
    have hg := hm j
    omega
  obtain ⟨j, hj⟩ := HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint hOuter hB hD
  exact ⟨j, hj.imp (fun hx => by have := hm j; omega) (fun hx => by have := hm j; omega)⟩

namespace Family

variable {V E : Type} {P : Finset (Box 3)} {cell : V → HalfOpenLatticeBox 3} {M a K gap : ℕ}
    (F : Family (E := E) P cell M a K gap)

theorem fragment_old_separated {ι : Type} [Fintype E] (ha : 0 < a) (old : Finset ι)
    (H : ι → HalfOpenLatticeBox 3) (v : V)
    (hOld : ∀ p ∈ old, ∀ j, (H p).lower j < (H p).upper j)
    (hAvoid : ∀ e, (v = (F.outer e).frame.lowerCell ∨ v = (F.outer e).frame.upperCell) →
      Disjoint (F.outer e).frame.box.finsetCells (old.biUnion (fun p => (H p).finsetCells))) :
    ∀ p ∈ F.indices v, ∀ q ∈ old, (F.box v p).SeparatedBy (H q) (gap : ℤ) := by
  intro p hp q hq
  have hDisjoint : Disjoint (F.outer p.1).frame.box.cells (H q).cells := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hAvoid p.1 ((F.mem_indices v p).mp hp))
      (((F.outer p.1).frame.box.mem_finsetCells_iff u).mpr hu)
      (Finset.mem_biUnion.mpr ⟨q, hq, ((H q).mem_finsetCells_iff u).mpr hv⟩)
  apply separatedBy_of_one_margin gap ?_ (hOld q hq) (F.box_margin ha v p) hDisjoint
  intro j
  have ht := (F.thickness v p j).1
  omega

theorem all_separated {ι : Type} [Fintype E] (ha : 0 < a) (old : Finset ι)
    (H : ι → HalfOpenLatticeBox 3) (v : V)
    (hOld : ∀ p ∈ old, ∀ j, (H p).lower j < (H p).upper j)
    (hOldSep : (old : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (gap : ℤ))
    (hOuter : Pairwise fun e f => Disjoint (F.outer e).frame.box.cells (F.outer f).frame.box.cells)
    (hAvoid : ∀ e, (v = (F.outer e).frame.lowerCell ∨ v = (F.outer e).frame.upperCell) →
      Disjoint (F.outer e).frame.box.finsetCells (old.biUnion (fun p => (H p).finsetCells))) :
    (F.allIndices old v : Set (ι ⊕ F.Index)).Pairwise fun p q =>
      (F.allBox H v p).SeparatedBy (F.allBox H v q) (gap : ℤ) := by
  intro p hp q hq hpq
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      exact hOldSep (by simpa only [allIndices, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hp) (by simpa only [allIndices, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hq)
        (fun he => hpq (congrArg Sum.inl he))
    | inr q =>
      obtain ⟨j, hj⟩ := F.fragment_old_separated ha old H v hOld hAvoid q (by simpa only [allIndices, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hq)
        p (by simpa only [allIndices, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hp)
      exact ⟨j, hj.symm⟩
  | inr p =>
    cases q with
    | inl q =>
      exact F.fragment_old_separated ha old H v hOld hAvoid p (by simpa only [allIndices, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hp)
        q (by simpa only [allIndices, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hq)
    | inr q =>
      exact F.separated ha hOuter v (by simpa only [allIndices, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hp) (by simpa only [allIndices, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] using hq)
        (fun he => hpq (congrArg Sum.inr he))



theorem outer_disjoint_of_ordered [LinearOrder V] (hD : 0 < a * M + gap)
    (hwidth : ∀ v j, 2 * ((a * M + gap : ℕ) : ℤ) ≤ (cell v).upper j - (cell v).lower j)
    (hcell : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells)
    (hOrder : ∀ e, F.source e < F.target e)
    (hEdges : Function.Injective (fun e => (F.source e, F.target e))) :
    Pairwise fun e f => Disjoint (F.outer e).frame.box.cells (F.outer f).frame.box.cells := by
  intro e f hef
  exact (F.outer e).disjoint_of_ordered_ne (F.outer f) hD hwidth hcell (hOrder e) (hOrder f)
    (fun he => hef (hEdges he))

theorem avoids_incident_holes (hole : V → Finset (Site 3))
    (hAvoid : ∀ e, Disjoint (F.outer e).frame.box.finsetCells (hole (F.source e) ∪ hole (F.target e)))
    (e : E) (v : V) (hIncident : v = (F.outer e).frame.lowerCell ∨ v = (F.outer e).frame.upperCell) :
    Disjoint (F.outer e).frame.box.finsetCells (hole v) := by
  rcases ((F.outer e).key_pair v).mp hIncident with rfl | rfl
  · exact (hAvoid e).mono_right Finset.subset_union_left
  · exact (hAvoid e).mono_right Finset.subset_union_right



end Family



theorem trim_box_subset {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a gap : ℕ} {u v : V} (W : OrientedFatFaceFrame cell (a * M + gap) u v) :
    (W.trim (a * M) gap le_rfl).frame.box.finsetCells ⊆ W.frame.box.finsetCells := by
  intro u hu
  apply (W.frame.box.mem_finsetCells_iff u).mpr
  intro k
  have hc := W.frame.trim_clearance (a * M) gap le_rfl k
  have hm := (((W.trim (a * M) gap le_rfl).frame.box).mem_finsetCells_iff u).mp hu k
  change _ ≤ (W.trim (a * M) gap le_rfl).frame.box.lower k ∧
    (W.trim (a * M) gap le_rfl).frame.box.upper k + (gap : ℤ) ≤ _ at hc
  omega
end RoutedFragmentHoles

/-- Route through the canonical inner windows of the supplied outer face
windows. The local assembly receives the actual packets, including their
positive collars and a finite active-edge count, rather than an unspecified
collection of removed cells. No outer window choice is replaced. -/
theorem TwoAxisCondition.exists_routedFatComplex_fill_with_margin {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a)
    (haM : Nat.ModEq M a 1) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (N : ℕ) (C : Finset (RectangleChargeRing P)) :
    ∃ K : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V],
      Fintype.card V ≤ N → ∀ (cell : V → HalfOpenLatticeBox 3) (hole : V → Finset (Site 3)),
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
      ∀ (adj : V → V → Prop) (root : V), Symmetric adj →
      (∀ v, Relation.ReflTransGen adj root v) →
      (∀ v, finiteRegionCharge P ((cell v).finsetCells \ hole v) ∈ C) →
      finiteRegionCharge P (Finset.univ.biUnion (fun v => (cell v).finsetCells \ hole v)) = 0 →
      ∀ (gap : ℕ)
        (frame : ∀ u v, u < v → adj u v → OrientedFatFaceFrame cell (a * M + gap) u v),
      (∀ v j, 2 * ((a * M + gap : ℕ) : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
      (∀ u v huv hAdj j, j ≠ (frame u v huv hAdj).frame.axis →
        2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
          (frame u v huv hAdj).frame.box.upper j - (frame u v huv hAdj).frame.box.lower j) →
      (∀ u v huv hAdj, Disjoint (frame u v huv hAdj).frame.box.finsetCells (hole u ∪ hole v)) →
      (∀ {E : Type} [Fintype E] (F : RoutedFragmentHoles.Family (E := E) P cell M a K gap),
        Fintype.card E ≤ N * N →
        (Pairwise fun e f => Disjoint (F.outer e).frame.box.cells (F.outer f).frame.box.cells) →
        (∀ e, Disjoint (F.outer e).frame.box.finsetCells (hole (F.source e) ∪ hole (F.target e))) →
        ∀ v, finiteRegionCharge P (((cell v).finsetCells \ hole v) \
            Finset.univ.biUnion (fun e : E => (F.packet e).region)) = 0 →
          FiniteRegionTiling P (((cell v).finsetCells \ hole v) \
            Finset.univ.biUnion (fun e : E => (F.packet e).region))) →
      FiniteRegionTiling P (Finset.univ.biUnion (fun v => (cell v).finsetCells \ hole v)) := by
  classical
  obtain ⟨K, hRoute⟩ := hP.exists_routedFatComplex_fill M a hMpos ha haM hM N C
  refine ⟨K, fun {V} _ _ hN cell hole hcell adj root hSymm hConn hCharge hZero gap frame hWide hSlot hClear hFill => ?_⟩
  let inner := fun u v huv hAdj => (frame u v huv hAdj).trim (a * M) gap le_rfl
  have hInnerWidth (v : V) (j : Fin 3) :
      2 * ((a * M : ℕ) : ℤ) ≤ (cell v).upper j - (cell v).lower j := by
    have hw := hWide v j
    push_cast at hw
    omega
  apply hRoute hN cell hole hcell hInnerWidth adj root hSymm hConn hCharge hZero inner gap
  · intro u v huv hAdj j hj
    change _ ≤ ((frame u v huv hAdj).frame.trim (a * M) gap le_rfl).box.upper j -
      ((frame u v huv hAdj).frame.trim (a * M) gap le_rfl).box.lower j
    rw [(frame u v huv hAdj).frame.trim_tangent_width (a * M) gap le_rfl hj]
    have hs := hSlot u v huv hAdj j hj
    omega
  · intro u v huv hAdj
    exact (hClear u v huv hAdj).mono_left (RoutedFragmentHoles.trim_box_subset (frame u v huv hAdj))
  · intro cross hFrom _ v hResidual
    let edges := (Finset.univ : Finset (V × V)).filter (fun e => cross e ≠ ∅)
    have hActive (e : ↥edges) : ∃ (huv : e.val.1 < e.val.2) (hAdj : adj e.val.1 e.val.2)
        (q : RectangleChargeRing P)
        (T : DirectedFacePacket (M := M) (a := a) (K := K) P (inner e.val.1 e.val.2 huv hAdj) q gap),
        cross e.val = T.region := by
      exact (hFrom e.val.1 e.val.2).resolve_left (Finset.mem_filter.mp e.property).2
    choose ordered adjacent charge packet hRegion using hActive
    let F : RoutedFragmentHoles.Family (E := ↥edges) P cell M a K gap :=
      { source := fun e => e.val.1
        target := fun e => e.val.2
        outer := fun e => frame e.val.1 e.val.2 (ordered e) (adjacent e)
        charge := charge
        packet := packet }
    have hEdgeCount : Fintype.card ↥edges ≤ N * N := by
      calc
        Fintype.card ↥edges = edges.card := Fintype.card_coe _
        _ ≤ Fintype.card (V × V) := Finset.card_le_univ _
        _ = Fintype.card V * Fintype.card V := Fintype.card_prod _ _
        _ ≤ N * N := Nat.mul_le_mul hN hN
    have hRegions : Finset.univ.biUnion (fun e : ↥edges => (F.packet e).region) =
        Finset.univ.biUnion cross := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, hu⟩
        exact ⟨e.val, (hRegion e).symm ▸ hu⟩
      · rintro ⟨e, hu⟩
        have he : e ∈ edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro hz; simp [hz] at hu⟩
        exact ⟨⟨e, he⟩, (hRegion ⟨e, he⟩) ▸ hu⟩
    rw [← hRegions] at hResidual ⊢
    apply hFill F hEdgeCount
    · exact F.outer_disjoint_of_ordered (by have hp := Nat.mul_pos ha hMpos; omega)
        hWide hcell ordered (fun e f he => Subtype.ext he)
    · exact fun e => hClear e.val.1 e.val.2 (ordered e) (adjacent e)
    · exact hResidual

end ContinuousRectangleTilings


