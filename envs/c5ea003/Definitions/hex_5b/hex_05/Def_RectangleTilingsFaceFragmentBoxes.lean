-- Prove2me | Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
-- name    : RectangleTilingsFaceFragmentBoxes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:24:15.530377+00:00
-- url     : https://prove2.me/theorems/5b056c44-7c5d-52fe-a0a9-96801bb90a55
-- title:
--   RectangleTilingsFaceFragmentBoxes

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_0e.hex_d6.Def_RectangleTilingsRoutedFatComplex
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_58.hex_aa.Def_RectangleTilingsFatFacePackets
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The literal fat rectangular holes cut out by one positive face packet. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def clipBoxAtFace (B : HalfOpenLatticeBox 3) (axis : Fin 3) (level : ℤ)
    (positive : Bool) : HalfOpenLatticeBox 3 :=
  if positive then ⟨Function.update B.lower axis level, B.upper⟩
  else ⟨B.lower, Function.update B.upper axis level⟩

theorem clipBoxAtFace_cells (B : HalfOpenLatticeBox 3) (axis : Fin 3) (level : ℤ)
    (positive : Bool) (hlo : B.lower axis ≤ level) (hhi : level ≤ B.upper axis) :
    (clipBoxAtFace B axis level positive).finsetCells =
      B.finsetCells.filter fun u => if positive then level ≤ u axis else u axis < level := by
  ext u
  simp only [Finset.mem_filter, HalfOpenLatticeBox.mem_finsetCells_iff]
  cases positive
  · change (∀ k, B.lower k ≤ u k ∧ u k < (Function.update B.upper axis level) k) ↔ _
    constructor
    · intro hu
      have hn := hu axis
      rw [Function.update_self] at hn
      refine ⟨fun k => ?_, hn.2⟩
      rcases eq_or_ne k axis with rfl | hk
      · exact ⟨hn.1, hn.2.trans_le hhi⟩
      · simpa only [Function.update_of_ne hk] using hu k
    · rintro ⟨hu, hn⟩ k
      rcases eq_or_ne k axis with rfl | hk
      · simpa only [Function.update_self] using And.intro (hu k).1 hn
      · simpa only [Function.update_of_ne hk] using hu k
  · change (∀ k, (Function.update B.lower axis level) k ≤ u k ∧ u k < B.upper k) ↔ _
    constructor
    · intro hu
      have hn := hu axis
      rw [Function.update_self] at hn
      refine ⟨fun k => ?_, hn.1⟩
      rcases eq_or_ne k axis with rfl | hk
      · exact ⟨hlo.trans hn.1, hn.2⟩
      · simpa only [Function.update_of_ne hk] using hu k
    · rintro ⟨hu, hn⟩ k
      rcases eq_or_ne k axis with rfl | hk
      · simpa only [Function.update_self] using And.intro hn (hu k).2
      · simpa only [Function.update_of_ne hk] using hu k

theorem clipBoxAtFace_width_lower (B : HalfOpenLatticeBox 3) (axis : Fin 3) (level w : ℤ)
    (positive : Bool) (hwidth : ∀ k, w ≤ B.upper k - B.lower k)
    (hlo : B.lower axis ≤ level - w) (hhi : level + w ≤ B.upper axis) :
    ∀ k, w ≤ (clipBoxAtFace B axis level positive).upper k -
      (clipBoxAtFace B axis level positive).lower k := by
  intro k
  cases positive <;> rcases eq_or_ne k axis with rfl | hk
  · simp only [clipBoxAtFace, Bool.false_eq_true, if_false, Function.update_self]
    omega
  · simpa only [clipBoxAtFace, Bool.false_eq_true, if_false, Function.update_of_ne hk] using hwidth k
  · simp only [clipBoxAtFace, if_true, Function.update_self]
    omega
  · simpa only [clipBoxAtFace, if_true, Function.update_of_ne hk] using hwidth k

theorem clipBoxAtFace_width_upper (B : HalfOpenLatticeBox 3) (axis : Fin 3) (level w : ℤ)
    (positive : Bool) (hwidth : ∀ k, B.upper k - B.lower k ≤ w)
    (hlo : B.lower axis ≤ level) (hhi : level ≤ B.upper axis) :
    ∀ k, (clipBoxAtFace B axis level positive).upper k -
      (clipBoxAtFace B axis level positive).lower k ≤ w := by
  intro k
  cases positive <;> rcases eq_or_ne k axis with rfl | hk
  · have h := hwidth k
    simp only [clipBoxAtFace, Bool.false_eq_true, if_false, Function.update_self]
    omega
  · simpa only [clipBoxAtFace, Bool.false_eq_true, if_false, Function.update_of_ne hk] using hwidth k
  · have h := hwidth k
    simp only [clipBoxAtFace, if_true, Function.update_self]
    omega
  · simpa only [clipBoxAtFace, if_true, Function.update_of_ne hk] using hwidth k

theorem DirectedFacePacket.literalFragments {V : Type*} {P : Finset (Box 3)}
    {cell : V → HalfOpenLatticeBox 3} {M a K : ℕ} {src dst : V}
    {W : OrientedFatFaceFrame cell (a * M) src dst} {q : RectangleChargeRing P} {gap : ℕ}
    (T : DirectedFacePacket (K := K) P W q gap) (positive : Bool) :
    let B := fun j => clipBoxAtFace (T.boxes j) W.frame.axis W.frame.level positive
    let owner := if positive then W.frame.upperCell else W.frame.lowerCell
    ((cell owner).finsetCells ∩ T.region =
      Finset.univ.biUnion fun j => (B j).finsetCells) ∧
    (∀ j k, (a : ℤ) ≤ (B j).upper k - (B j).lower k ∧
      (B j).upper k - (B j).lower k ≤ 2 * ((a * M : ℕ) : ℤ) ∧
      (a : ℤ) ∣ (B j).upper k - (B j).lower k) ∧
    (Pairwise fun j k => Disjoint (B j).finsetCells (B k).finsetCells) ∧
    (Pairwise fun j k => (B j).SeparatedBy (B k) (gap : ℤ)) := by
  classical
  intro B owner
  let F := W.frame
  have hfat (j : Fin T.count) :
      (T.boxes j).lower F.axis ≤ F.level ∧ F.level ≤ (T.boxes j).upper F.axis := by
    have ht : (T.boxes j).lower F.axis ≤ F.level - (a : ℤ) ∧
      F.level + (a : ℤ) ≤ (T.boxes j).upper F.axis := ⟨(T.cross j).1, (T.cross j).2.1⟩
    omega
  have hclips (j : Fin T.count) : (B j).finsetCells =
      (T.boxes j).finsetCells.filter (fun u => if positive then F.level ≤ u F.axis else u F.axis < F.level) :=
    clipBoxAtFace_cells _ _ _ _ (hfat j).1 (hfat j).2
  have hmar (k : Fin 3) (hk : k ≠ F.axis) :
      (cell F.lowerCell).lower k ≤ F.box.lower k ∧ (cell F.upperCell).lower k ≤ F.box.lower k ∧
      F.box.upper k ≤ (cell F.lowerCell).upper k ∧ F.box.upper k ≤ (cell F.upperCell).upper k := by
    have hi := F.inset k hk
    omega
  obtain ⟨hL, hU, _⟩ := fatFacePacket_frame_intersections F.axis F.level
    (cell F.lowerCell) (cell F.upperCell) F.box T.region F.lowerFace F.upperFace F.lowerDepth F.upperDepth
    hmar T.inside
  refine ⟨?_, ?_, ?_, ?_⟩
  · have howner : ((cell owner).finsetCells ∩ T.region) =
        T.region.filter (fun u => if positive then F.level ≤ u F.axis else u F.axis < F.level) := by
      cases positive
      · exact hL
      · exact hU
    rw [howner, DirectedFacePacket.region, Finset.filter_biUnion]
    simp only [hclips]
  · intro j k
    have h₁ := (clipBoxAtFace_width_lower (T.boxes j) F.axis F.level a positive
      (fun t => (T.thickness j t).1) (T.cross j).1 (T.cross j).2.1) k
    have h₂ := (clipBoxAtFace_width_upper (T.boxes j) F.axis F.level (2 * ((a * M : ℕ) : ℤ))
      positive (fun t => (T.thickness j t).2.1) (hfat j).1 (hfat j).2) k
    refine ⟨h₁, h₂, ?_⟩
    change (a : ℤ) ∣ (clipBoxAtFace (T.boxes j) F.axis F.level positive).upper k -
      (clipBoxAtFace (T.boxes j) F.axis F.level positive).lower k
    cases positive <;> rcases eq_or_ne k F.axis with rfl | hk
    · simpa only [clipBoxAtFace, Bool.false_eq_true, if_false, Function.update_self] using (T.cross j).2.2.1
    · simpa only [clipBoxAtFace, Bool.false_eq_true, if_false, Function.update_of_ne hk] using (T.thickness j k).2.2
    · simpa only [clipBoxAtFace, if_true, Function.update_self] using (T.cross j).2.2.2
    · simpa only [clipBoxAtFace, if_true, Function.update_of_ne hk] using (T.thickness j k).2.2
  · intro j k hjk
    rw [hclips, hclips]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Set.disjoint_left.mp (T.disjoint hjk)
      (((T.boxes j).mem_finsetCells_iff u).mp (Finset.mem_filter.mp hu).1)
      (((T.boxes k).mem_finsetCells_iff u).mp (Finset.mem_filter.mp hv).1)
  · have hBounds (j : Fin T.count) (s : Fin 3) :
        (T.boxes j).lower s ≤ (B j).lower s ∧ (B j).upper s ≤ (T.boxes j).upper s := by
      change (T.boxes j).lower s ≤ (clipBoxAtFace (T.boxes j) F.axis F.level positive).lower s ∧
        (clipBoxAtFace (T.boxes j) F.axis F.level positive).upper s ≤ (T.boxes j).upper s
      cases positive <;> rcases eq_or_ne s F.axis with rfl | hs
      · simpa only [clipBoxAtFace, Bool.false_eq_true, if_false, Function.update_self, le_refl, true_and]
          using (hfat j).2
      · simp [clipBoxAtFace, Function.update_of_ne hs]
      · simpa only [clipBoxAtFace, if_true, Function.update_self, le_refl, and_true] using (hfat j).1
      · simp [clipBoxAtFace, Function.update_of_ne hs]
    intro j k hjk
    obtain ⟨s, ht | ht⟩ := T.separated hjk
    · exact ⟨s, Or.inl (by have := hBounds j s; have := hBounds k s; omega)⟩
    · exact ⟨s, Or.inr (by have := hBounds j s; have := hBounds k s; omega)⟩

end ContinuousRectangleTilings


