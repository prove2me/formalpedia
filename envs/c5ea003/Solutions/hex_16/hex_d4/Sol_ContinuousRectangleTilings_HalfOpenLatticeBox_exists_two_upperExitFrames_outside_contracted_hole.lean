-- Prove2me | solution 1 for ContinuousRectangleTilings.HalfOpenLatticeBox.exists_two_upperExitFrames_outside_contracted_hole
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:10:01.707693+00:00
-- url     : https://prove2.me/submissions/8ad5f440-c613-40e8-910e-755aa27b627d

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_67.hex_58.Def_RectangleTilingsContractionFreeRunFrames
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! Allocate the actual shared export window at a prescribed upper face. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule

theorem HalfOpenLatticeBox.exists_upperExitFrame (B : HalfOpenLatticeBox 3) (axis : Fin 3) (D : ℕ)
    (hB : (D : ℤ) ≤ B.upper axis - B.lower axis) :
    ∃ cap : HalfOpenLatticeBox 3,
      ∃ W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) D false true,
        W.frame.axis = axis ∧ W.frame.level = B.upper axis ∧
        W.frame.box.lower axis = B.upper axis - (D : ℤ) ∧
        (∀ j ≠ axis, W.frame.box.upper j - W.frame.box.lower j = B.upper j - B.lower j - 2 * (D : ℤ)) ∧
        cap.lower axis = B.upper axis ∧ cap.upper axis = B.upper axis + (D : ℤ) ∧
        (∀ j ≠ axis, cap.lower j = B.lower j ∧ cap.upper j = B.upper j) := by
  let cap := B.axisSlab axis (B.upper axis) (B.upper axis + (D : ℤ))
  let cell (b : Bool) := if b then cap else B
  have hCapLower : cap.lower axis = B.upper axis := by simp [cap, HalfOpenLatticeBox.axisSlab]
  have hCapUpper : cap.upper axis = B.upper axis + (D : ℤ) := by simp [cap, HalfOpenLatticeBox.axisSlab]
  have hCapSide (j : Fin 3) (hj : j ≠ axis) : cap.lower j = B.lower j ∧ cap.upper j = B.upper j := by
    simp [cap, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  let W : OrientedFatFaceFrame cell D false true :=
    ⟨FatFaceFrame.of_sharedFace (cell := cell) false true axis (B.upper axis) rfl hCapLower
      (by change B.lower axis ≤ B.upper axis - (D : ℤ); omega)
      hCapUpper.ge, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨cap, W, rfl, rfl, W.frame.boxLower, ?_, hCapLower, hCapUpper, hCapSide⟩
  intro j hj
  have hEnds := hCapSide j hj
  simp only [W, FatFaceFrame.of_sharedFace, if_neg hj, cell, Bool.false_eq_true, Bool.true_eq, if_false, if_true,
    hEnds.1, hEnds.2, max_self, min_self]
  omega



end ContinuousRectangleTilings

end

/-! Select the export windows wholly on one side of each contracted
physical interval. Stretching then preserves the literal outlet widths. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_interval_outside_physical (wallLo wallHi oldLo oldHi inset width : ℤ)
    (hIn : 0 ≤ inset) (hW : 0 ≤ width)
    (hLo : wallLo ≤ oldLo) (hOld : oldLo ≤ oldHi) (hHi : oldHi ≤ wallHi)
    (hSpace : 2 * (width + 2 * inset) ≤ (oldLo - wallLo) + (wallHi - oldHi)) :
    ∃ x : ℤ, wallLo + inset ≤ x ∧ x + width ≤ wallHi - inset ∧
      (x + width ≤ oldLo ∨ oldHi ≤ x) := by
  by_cases h : width + 2 * inset ≤ oldLo - wallLo
  · exact ⟨wallLo + inset, le_rfl, by omega, Or.inl (by omega)⟩
  · exact ⟨wallHi - inset - width, by omega, by omega, Or.inr (by omega)⟩

namespace OrientedFatFaceFrame



end OrientedFatFaceFrame



theorem HalfOpenLatticeBox.exists_two_upperExitFrames_outside_contracted_hole_p2mProof_291f6a10eb55
    (B H : HalfOpenLatticeBox 3) (exit tangent : Fin 3) (hTan : tangent ≠ exit)
    (D : ℕ) (width guard : ℤ) (hWidth : 0 ≤ width) (hGuard : 0 ≤ guard)
    (hNested : H.IsNestedIn B) (hFront : H.upper exit + (D : ℤ) ≤ B.upper exit)
    (hSides : ∀ j ≠ exit, 2 * ((if j = tangent then 2 * width + guard else width) + 2 * (D : ℤ)) ≤
      (H.lower j - B.lower j) + (B.upper j - H.upper j)) :
    ∃ cap : HalfOpenLatticeBox 3,
      ∃ L R : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) D false true,
        L.frame.axis = exit ∧ R.frame.axis = exit ∧
        L.frame.level = B.upper exit ∧ R.frame.level = B.upper exit ∧
        (∀ j, (L.frame.box.upper j ≤ H.lower j ∧ R.frame.box.upper j ≤ H.lower j) ∨
          (H.upper j ≤ L.frame.box.lower j ∧ H.upper j ≤ R.frame.box.lower j)) ∧
        (∀ j ≠ exit, width = L.frame.box.upper j - L.frame.box.lower j) ∧
        (∀ j ≠ exit, width = R.frame.box.upper j - R.frame.box.lower j) ∧
        L.frame.box.upper tangent + guard ≤ R.frame.box.lower tangent := by
  have hDepth : (D : ℤ) ≤ B.upper exit - B.lower exit := by
    obtain ⟨h₁, h₂, _⟩ := hNested exit
    omega
  obtain ⟨cap, F, hAxis, hLevel, hLower, hWidthF, _, _, _⟩ := B.exists_upperExitFrame exit D hDepth
  let span (j : Fin 3) := if j = tangent then 2 * width + guard else width
  have hSpan (j : Fin 3) : width ≤ span j := by
    unfold span
    split <;> omega
  have hFree (j : Fin 3) (hj : j ≠ exit) :
      ∃ x : ℤ, B.lower j + (D : ℤ) ≤ x ∧ x + span j ≤ B.upper j - (D : ℤ) ∧
        (x + span j ≤ H.lower j ∨ H.upper j ≤ x) :=
    exists_interval_outside_physical (B.lower j) (B.upper j) (H.lower j) (H.upper j)
      D (span j) (Int.natCast_nonneg _) (hWidth.trans (hSpan j))
      (hNested j).1 (hNested j).2.1 (hNested j).2.2 (hSides j hj)
  let x (j : Fin 3) : ℤ := if hj : j ≠ exit then (hFree j hj).choose else 0
  have hx (j : Fin 3) (hj : j ≠ exit) :
      B.lower j + (D : ℤ) ≤ x j ∧ x j + span j ≤ B.upper j - (D : ℤ) ∧
        (x j + span j ≤ H.lower j ∨ H.upper j ≤ x j) := by
    simpa only [x, dif_pos hj] using (hFree j hj).choose_spec
  have hEnds (j : Fin 3) (hj : j ≠ exit) :
      F.frame.box.lower j = B.lower j + (D : ℤ) ∧ F.frame.box.upper j = B.upper j - (D : ℤ) := by
    have ha : j ≠ F.frame.axis := hAxis.symm ▸ hj
    have hInset := F.frame.inset j ha
    have hRoom : B.lower j + (D : ℤ) ≤ F.frame.box.lower j ∧
        F.frame.box.upper j + (D : ℤ) ≤ B.upper j := by
      rcases F.incident with h | h
      · simpa only [h.1, Bool.false_eq_true, if_false] using And.intro hInset.1 hInset.2.2.1
      · simpa only [h.2, Bool.false_eq_true, if_false] using And.intro hInset.2.1 hInset.2.2.2
    have hw := hWidthF j hj
    obtain ⟨h₁, h₂⟩ := hRoom
    omega
  let right (j : Fin 3) := x j + if j = tangent then width + guard else 0
  have hRight (j : Fin 3) : x j ≤ right j ∧ right j + width ≤ x j + span j := by
    by_cases h : j = tangent
    · simp only [right, span, if_pos h]
      omega
    · simp [right, span, h]
  have hLLo (j : Fin 3) (hj : j ≠ F.frame.axis) : F.frame.box.lower j ≤ x j := by
    rw [hAxis] at hj
    rw [(hEnds j hj).1]
    exact (hx j hj).1
  have hLHi (j : Fin 3) (hj : j ≠ F.frame.axis) : x j + width ≤ F.frame.box.upper j := by
    rw [hAxis] at hj
    rw [(hEnds j hj).2]
    have h := (hx j hj).2.1
    have hw := hSpan j
    omega
  have hRLo (j : Fin 3) (hj : j ≠ F.frame.axis) : F.frame.box.lower j ≤ right j :=
    (hLLo j hj).trans (hRight j).1
  have hRHi (j : Fin 3) (hj : j ≠ F.frame.axis) : right j + width ≤ F.frame.box.upper j := by
    rw [hAxis] at hj
    rw [(hEnds j hj).2]
    exact (hRight j).2.trans (hx j hj).2.1
  let L := F.restrictTangents x (fun j => x j + width) hLLo hLHi
  let R := F.restrictTangents right (fun j => right j + width) hRLo hRHi
  have hLR (j : Fin 3) (hj : j ≠ exit) :
      L.frame.box.lower j = x j ∧ L.frame.box.upper j = x j + width ∧
      R.frame.box.lower j = right j ∧ R.frame.box.upper j = right j + width := by
    have ha : j ≠ F.frame.axis := hAxis.symm ▸ hj
    simp only [L, R, OrientedFatFaceFrame.restrictTangents, if_neg ha, and_self]
  refine ⟨cap, L, R, hAxis, hAxis, hLevel, hLevel, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = exit
    · subst j
      right
      have hL : L.frame.box.lower exit = B.upper exit - (D : ℤ) := by
        simp only [L, OrientedFatFaceFrame.restrictTangents, if_pos hAxis.symm, hLower]
      have hR : R.frame.box.lower exit = B.upper exit - (D : ℤ) := by
        simp only [R, OrientedFatFaceFrame.restrictTangents, if_pos hAxis.symm, hLower]
      omega
    · obtain ⟨hLl, hLu, hRl, hRu⟩ := hLR j hj
      rw [hLl, hLu, hRl, hRu]
      have hW := hSpan j
      have hR := hRight j
      rcases (hx j hj).2.2 with h | h
      · exact Or.inl ⟨by omega, hR.2.trans h⟩
      · exact Or.inr ⟨h, h.trans hR.1⟩
  · intro j hj
    rw [(hLR j hj).1, (hLR j hj).2.1, add_sub_cancel_left]
  · intro j hj
    rw [(hLR j hj).2.2.1, (hLR j hj).2.2.2, add_sub_cancel_left]
  · rw [(hLR tangent hTan).2.1, (hLR tangent hTan).2.2.1]
    have hR : right tangent = x tangent + (width + guard) := by
      dsimp only [right]
      rw [if_pos rfl]
    omega







end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.HalfOpenLatticeBox.exists_two_upperExitFrames_outside_contracted_hole_p2mProof_291f6a10eb55 := @ContinuousRectangleTilings.HalfOpenLatticeBox.exists_two_upperExitFrames_outside_contracted_hole_p2mProof_291f6a10eb55
