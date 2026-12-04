-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_arrayGrid_endpointRooms
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:01:01.960482+00:00
-- url     : https://prove2.me/submissions/b2f3af7c-e658-439e-9b07-0d5463f0c501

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A fixed grid groups the same physical arrays by birth rows and death columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}





theorem arrayGridCell_width (B : HalfOpenLatticeBox 3) (width row col : ℕ) (j : Fin 3) :
    (arrayGridCell B width row col).upper j - (arrayGridCell B width row col).lower j =
      if j = 2 then B.upper 2 - B.lower 2 else (width : ℤ) := by
  fin_cases j <;> simp [arrayGridCell, arrayGridStrip, HalfOpenLatticeBox.axisSlab, add_mul]

theorem arrayGridCell_nested_row (B : HalfOpenLatticeBox 3) (width row col cols : ℕ)
    (hCol : col < cols) (hSpace : (cols : ℤ) * (width : ℤ) ≤ B.upper 1 - B.lower 1)
    (hDepth : B.lower 2 ≤ B.upper 2) :
    (arrayGridCell B width row col).IsNestedIn (arrayGridStrip B 0 width row) := by
  have hw : (0 : ℤ) ≤ width := Int.natCast_nonneg _
  have hlo := mul_nonneg (Int.natCast_nonneg col) hw
  have hhi := mul_le_mul_of_nonneg_right (show (col : ℤ) + 1 ≤ cols by omega) hw
  have hl := mul_le_mul_of_nonneg_right (show (row : ℤ) ≤ (row : ℤ) + 1 by omega) hw
  have hr := mul_le_mul_of_nonneg_right (show (col : ℤ) ≤ (col : ℤ) + 1 by omega) hw
  intro j
  fin_cases j <;>
    simp [arrayGridCell, arrayGridStrip, HalfOpenLatticeBox.axisSlab] <;> omega

theorem arrayGridCell_nested_column (B : HalfOpenLatticeBox 3) (width row col rows : ℕ)
    (hRow : row < rows) (hSpace : (rows : ℤ) * (width : ℤ) ≤ B.upper 0 - B.lower 0)
    (hDepth : B.lower 2 ≤ B.upper 2) :
    (arrayGridCell B width row col).IsNestedIn (arrayGridStrip B 1 width col) := by
  have hw : (0 : ℤ) ≤ width := Int.natCast_nonneg _
  have hlo := mul_nonneg (Int.natCast_nonneg row) hw
  have hhi := mul_le_mul_of_nonneg_right (show (row : ℤ) + 1 ≤ rows by omega) hw
  have hl := mul_le_mul_of_nonneg_right (show (row : ℤ) ≤ (row : ℤ) + 1 by omega) hw
  have hr := mul_le_mul_of_nonneg_right (show (col : ℤ) ≤ (col : ℤ) + 1 by omega) hw
  intro j
  fin_cases j <;>
    simp [arrayGridCell, arrayGridStrip, HalfOpenLatticeBox.axisSlab] <;> omega



end ContinuousRectangleTilings.ProjectedArray

end

/-! Reserve the actual periodic output rooms for the grid endpoints. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

/-- Give every endpoint cohort a separate all-period room in its
assigned grid cell, preserving its two grid labels. -/
theorem exists_arrayGrid_endpointRooms_p2mProof_f9ee70c8ac0e
    (B : HalfOpenLatticeBox 3) (M : ℕ+) (width side margin n rows cols : ℕ)
    (row : Fin n → Fin rows) (col : Fin n → Fin cols)
    (hWidth : 2 * margin + side ≤ width)
    (hDepth : ((2 * margin + side + n * (side + margin) : ℕ) : ℤ) ≤ B.upper 2 - B.lower 2)
    (hRows : (rows : ℤ) * (width : ℤ) ≤ B.upper 0 - B.lower 0)
    (hCols : (cols : ℤ) * (width : ℤ) ≤ B.upper 1 - B.lower 1)
    (hSide : 0 < side) (hPeriod : (M : ℕ) ∣ side) :
    ∃ room : Fin n → HalfOpenLatticeBox 3,
      (∀ p j, (room p).upper j - (room p).lower j = (side : ℤ)) ∧
      (∀ p j, (M : ℤ) ∣ (room p).upper j - (room p).lower j) ∧
      (∀ p j (C : HalfOpenLatticeBox 3),
        (C = arrayGridStrip B 0 width (row p).val ∨ C = arrayGridStrip B 1 width (col p).val) →
        C.lower j + (margin : ℤ) ≤ (room p).lower j ∧
        (room p).upper j + (margin : ℤ) ≤ C.upper j) ∧
      Pairwise (fun p q => (room p).SeparatedBy (room q) (margin : ℤ)) := by
  let C (p : Fin n) := arrayGridCell B width (row p).val (col p).val
  let pitch := (side : ℤ) + (margin : ℤ)
  let lo (p : Fin n) (j : Fin 3) := (C p).lower j + (margin : ℤ) +
    if j = 2 then (p.val : ℤ) * pitch else 0
  let room (p : Fin n) : HalfOpenLatticeBox 3 := ⟨lo p, fun j => lo p j + (side : ℤ)⟩
  have hGap : (0 : ℤ) ≤ pitch := by dsimp [pitch]; positivity
  have hDepth' : ((2 : ℤ) * margin + side + (n : ℤ) * pitch) ≤ B.upper 2 - B.lower 2 := by
    simpa only [pitch, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hDepth
  have hInside (p : Fin n) (j : Fin 3) :
      (C p).lower j + (margin : ℤ) ≤ (room p).lower j ∧
      (room p).upper j + (margin : ℤ) ≤ (C p).upper j := by
    change _ ≤ lo p j ∧ lo p j + (side : ℤ) + (margin : ℤ) ≤ _
    dsimp only [lo]
    have hDims := arrayGridCell_width B width (row p).val (col p).val j
    change (C p).upper j - (C p).lower j = _ at hDims
    by_cases h : j = 2
    · simp only [h, if_true] at hDims ⊢
      have hp : (p.val : ℤ) ≤ (n : ℤ) := by omega
      have hMul := mul_le_mul_of_nonneg_right hp hGap
      have hPos := mul_nonneg (Int.natCast_nonneg p.val) hGap
      omega
    · simp only [h, if_false, add_zero] at hDims ⊢
      have hW : (2 : ℤ) * margin + side ≤ width := by exact_mod_cast hWidth
      omega
  have hBDepth : B.lower 2 ≤ B.upper 2 := by
    have h : (0 : ℤ) ≤ (2 : ℤ) * margin + side + (n : ℤ) * pitch := by positivity
    omega
  refine ⟨room, fun p j => add_sub_cancel_left (lo p j) (side : ℤ), ?_, ?_, ?_⟩
  · intro p j
    change (M : ℤ) ∣ lo p j + (side : ℤ) - lo p j
    rw [add_sub_cancel_left]
    exact Int.natCast_dvd_natCast.mpr hPeriod
  · intro p j G hG
    have hNest : (C p).IsNestedIn G := by
      rcases hG with rfl | rfl
      · exact arrayGridCell_nested_row B width _ _ cols (col p).isLt hCols hBDepth
      · exact arrayGridCell_nested_column B width _ _ rows (row p).isLt hRows hBDepth
    have h := hInside p j
    have hN := hNest j
    omega
  · have before (p q : Fin n) (h : p.val < q.val) :
        (room p).upper 2 + (margin : ℤ) ≤ (room q).lower 2 := by
      change lo p 2 + (side : ℤ) + (margin : ℤ) ≤ lo q 2
      have hIndex : (p.val : ℤ) + 1 ≤ (q.val : ℤ) := by omega
      have hMul := mul_le_mul_of_nonneg_right hIndex hGap
      rw [add_mul, one_mul] at hMul
      simp [lo, C, arrayGridCell, arrayGridStrip, HalfOpenLatticeBox.axisSlab]
      dsimp only [pitch] at hMul ⊢
      omega
    intro p q hne
    rcases lt_or_gt_of_ne (fun h : p.val = q.val => hne (Fin.ext h)) with hp | hq
    · exact ⟨2, Or.inl (before p q hp)⟩
    · exact ⟨2, Or.inr (before q p hq)⟩

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_arrayGrid_endpointRooms_p2mProof_f9ee70c8ac0e := @ContinuousRectangleTilings.ProjectedArray.exists_arrayGrid_endpointRooms_p2mProof_f9ee70c8ac0e
