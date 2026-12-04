-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_arrayGridPlacement
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:09:51.624637+00:00
-- url     : https://prove2.me/submissions/f0369450-37a0-4814-8c63-0961ba432fb4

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
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge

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

/-- The same placed atoms lie in their assigned birth and death rooms.
Changing the active coordinate during the movie does not move an anchor.
When the strip width is periodic, both types of rooms have periodic sides
provided the original space does. -/
theorem exists_arrayGridPlacement_p2mProof_65f9568743a8 (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (n scale g rows cols width : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1)
    (B : HalfOpenLatticeBox 3) (atoms : Fin n → Atom P)
    (row : Fin n → Fin rows) (col : Fin n → Fin cols)
    (hWide : footprintPackingWidth (M : ℕ) scale g n ≤ width)
    (hDepth : (footprintPackingWidth (M : ℕ) scale g n : ℤ) ≤ B.upper 2 - B.lower 2)
    (hRows : (rows : ℤ) * (width : ℤ) ≤ B.upper 0 - B.lower 0)
    (hCols : (cols : ℤ) * (width : ℤ) ≤ B.upper 1 - B.lower 1) :
    ∃ placed : Fin n → Atom P,
      (∀ j, (placed j).tile = (atoms j).tile ∧ (placed j).height = (atoms j).height ∧
        ∀ k, Int.ModEq ((M : ℕ) : ℤ) ((placed j).anchor k) ((atoms j).anchor k)) ∧
      (∀ j k (G : HalfOpenLatticeBox 3),
        (G = arrayGridStrip B 0 width (row j).val ∨ G = arrayGridStrip B 1 width (col j).val) →
        G.lower k + (g : ℤ) ≤ (arrayFootprint i (placed j) scale).lower k ∧
        (arrayFootprint i (placed j) scale).upper k + (g : ℤ) ≤ G.upper k) ∧
      Pairwise (fun j k => (arrayFootprint i (placed j) scale).SeparatedBy
        (arrayFootprint i (placed k) scale) (g : ℤ)) := by
  classical
  let room (r : Fin rows) (c : Fin cols) := arrayGridCell B width r.val c.val
  have hAvail (r : Fin rows) (c : Fin cols) (j : Fin 3) :
      (footprintPackingWidth (M : ℕ) scale g n : ℤ) ≤ (room r c).upper j - (room r c).lower j := by
    rw [show room r c = _ from rfl, arrayGridCell_width]
    split
    · exact hDepth
    · exact Int.ofNat_le.mpr hWide
  have ready (r : Fin rows) (c : Fin cols) :=
    exists_positiveFootprintPlacement M i hM n scale g ha (room r c) atoms (hAvail r c)
  choose arrangement hAtom hInside hApart using ready
  let placed (j : Fin n) := arrangement (row j) (col j) j
  have hBdepth : B.lower 2 ≤ B.upper 2 := by
    have h := Int.natCast_nonneg (footprintPackingWidth (M : ℕ) scale g n)
    omega
  refine ⟨placed, fun j => hAtom (row j) (col j) j, ?_, ?_⟩
  · intro j k G hG
    have hNest : (room (row j) (col j)).IsNestedIn G := by
      rcases hG with rfl | rfl
      · exact arrayGridCell_nested_row B width _ _ cols (col j).isLt hCols hBdepth
      · exact arrayGridCell_nested_column B width _ _ rows (row j).isLt hRows hBdepth
    have h := hInside (row j) (col j) j k
    have hl := (hNest k).1
    have hu := (hNest k).2.2
    change G.lower k + (g : ℤ) ≤ (arrayFootprint i (arrangement (row j) (col j) j) scale).lower k ∧
      (arrayFootprint i (arrangement (row j) (col j) j) scale).upper k + (g : ℤ) ≤ G.upper k
    exact ⟨by omega, by omega⟩
  · intro j k hne
    have hgap : (0 : ℤ) ≤ g := Int.natCast_nonneg _
    have hw : (0 : ℤ) ≤ width := Int.natCast_nonneg _
    have hSepRow (s t : Fin n) (h : (row s).val < (row t).val) :
        (arrayFootprint i (placed s) scale).upper 0 + (g : ℤ) ≤ (arrayFootprint i (placed t) scale).lower 0 := by
      have hS := (hInside (row s) (col s) s 0).2
      have hT := (hInside (row t) (col t) t 0).1
      have hOrder := mul_le_mul_of_nonneg_right (show ((row s).val : ℤ) + 1 ≤ (row t).val by omega) hw
      simp [room, arrayGridCell, arrayGridStrip, HalfOpenLatticeBox.axisSlab] at hS hT
      change (arrayFootprint i (arrangement (row s) (col s) s) scale).upper 0 + (g : ℤ) ≤
        (arrayFootprint i (arrangement (row t) (col t) t) scale).lower 0
      omega
    have hSepCol (s t : Fin n) (h : (col s).val < (col t).val) :
        (arrayFootprint i (placed s) scale).upper 1 + (g : ℤ) ≤ (arrayFootprint i (placed t) scale).lower 1 := by
      have hS := (hInside (row s) (col s) s 1).2
      have hT := (hInside (row t) (col t) t 1).1
      have hOrder := mul_le_mul_of_nonneg_right (show ((col s).val : ℤ) + 1 ≤ (col t).val by omega) hw
      simp [room, arrayGridCell, arrayGridStrip, HalfOpenLatticeBox.axisSlab] at hS hT
      change (arrayFootprint i (arrangement (row s) (col s) s) scale).upper 1 + (g : ℤ) ≤
        (arrayFootprint i (arrangement (row t) (col t) t) scale).lower 1
      omega
    rcases lt_trichotomy (row j).val (row k).val with hn | hn | hn
    · exact ⟨0, Or.inl (hSepRow j k hn)⟩
    · rcases lt_trichotomy (col j).val (col k).val with hc | hc | hc
      · exact ⟨1, Or.inl (hSepCol j k hc)⟩
      · have hr := Fin.ext hn
        have hs := Fin.ext hc
        simpa only [placed, ← hr, ← hs] using (hApart (row j) (col j)).1 j k hne
      · exact ⟨1, Or.inr (hSepCol k j hc)⟩
    · exact ⟨0, Or.inr (hSepRow k j hn)⟩

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_arrayGridPlacement_p2mProof_65f9568743a8 := @ContinuousRectangleTilings.ProjectedArray.exists_arrayGridPlacement_p2mProof_65f9568743a8
