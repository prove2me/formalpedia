-- Prove2me | Definitions.hex_31.hex_3b.Def_RectangleTilingsCapLeadSliceShapes
-- name    : RectangleTilingsCapLeadSliceShapes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:12:32.987772+00:00
-- url     : https://prove2.me/theorems/313b9d24-5cdd-554b-b561-5157faca0195
-- title:
--   RectangleTilingsCapLeadSliceShapes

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_36.hex_3f.Def_RectangleTilingsCapLeadSliceClassification
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_04.hex_62.Def_RectangleTilingsProducerSliceShapes
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_db.hex_da.Def_RectangleTilingsClippedBoxRemoval
import Definitions.hex_37.hex_0a.Def_RectangleTilingsCapWallTurnSliceShape
import Definitions.hex_35.hex_15.Def_RectangleTilingsCapCornerEscapePlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual cap relay slice is empty, a rectangle, or one oriented
wall-turn. Its collar components retain their exact active literal boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours
open scoped Classical

def optionalProducerRegion {A : HalfOpenLatticeBox 2}
    (S : Option (ProducerSliceShape A)) : Set (Site 2) := S.elim ∅ ProducerSliceShape.region

def optionalProducerComponents {A : HalfOpenLatticeBox 2}
    (S : Option (ProducerSliceShape A)) : Finset (HalfOpenLatticeBox 2) :=
  S.elim ∅ ProducerSliceShape.components

def capEscapeTopologyComponentAt (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (t : ℤ) (R : HalfOpenLatticeBox 2) : Prop :=
  (R = C ∧ capEscapeColumnActive cut z height upper t) ∨
  (R = capEscapeWallStrip C (q 0) wide ∧ z ≤ t ∧ t < z + (height : ℤ)) ∨
  (R = capEscapeWholeStem C q wide lowerWall ∧ z ≤ t ∧ t < z + (height : ℤ)) ∨
  (R = square wide q ∧ capEscapeLeadActive z height lead upper t)

theorem exists_capEscapeLeadSliceShape (A C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper : Bool) (flip : Fin 2 → Bool) (t : ℤ)
    (hWide : 0 < wide) (hC : ∀ j, C.lower j < C.upper j)
    (hNestC : C.IsNestedIn A)
    (hWall : ∀ j, if flip j then C.upper j = A.upper j else C.lower j = A.lower j)
    (hFar : ∀ j, if flip j then q j + (wide : ℤ) < C.lower j else C.upper j < q j)
    (hInside : ∀ j, A.lower j < q j ∧ q j + (wide : ℤ) < A.upper j) :
    ∃ S : Option (ProducerSliceShape A),
      capEscapeLeadSlice C q cut z height wide lead upper (!(flip 1)) t = optionalProducerRegion S ∧
      ∀ R ∈ optionalProducerComponents S,
        capEscapeTopologyComponentAt C q cut z height wide lead upper (!(flip 1)) t R := by
  have hWideZ : (0 : ℤ) < wide := Int.natCast_pos.mpr hWide
  have hNonspanC : TwoNonspanningCoordinates A C := by
    refine ⟨0, 1, by decide, ?_, ?_⟩
    · have hf := hFar 0
      have hi := hInside 0
      cases h : flip 0 <;> simp [h] at hf <;> omega
    · have hf := hFar 1
      have hi := hInside 1
      cases h : flip 1 <;> simp [h] at hf <;> omega
  have hNestQ : (square wide q).IsNestedIn A := by
    intro j
    change A.lower j ≤ q j ∧ q j ≤ q j + (wide : ℤ) ∧ q j + (wide : ℤ) ≤ A.upper j
    exact ⟨(hInside j).1.le, by omega, (hInside j).2.le⟩
  have hPosQ : ∀ j, (square wide q).lower j < (square wide q).upper j := by
    intro j
    change q j < q j + (wide : ℤ)
    omega
  have hNonspanQ : TwoNonspanningCoordinates A (square wide q) :=
    ⟨0, 1, by decide, Or.inl (hInside 0).1, Or.inl (hInside 1).1⟩
  by_cases hBand : z ≤ t ∧ t < z + (height : ℤ)
  · obtain ⟨S, hRegion, hComp⟩ := exists_capEscapeBandSliceShape A C q wide flip hWide hC hWall hFar hInside
    refine ⟨some S, ?_, ?_⟩
    · change _ = S.region
      rw [capEscapeLeadSlice_at_band C q cut z height wide lead upper (!(flip 1)) t hBand, hRegion]
      have hf := hFar 1
      cases h : flip 1 <;> simp [h] at hf ⊢ <;> omega
    · intro R hR
      change R ∈ S.components at hR
      rcases (hComp R).mp hR with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, hBand⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hBand⟩))
  · rw [capEscapeLeadSlice_outside_band C q cut z height wide lead upper (!(flip 1)) t hBand]
    by_cases hColumn : capEscapeColumnActive cut z height upper t
    · let S : ProducerSliceShape A := .rectangle C hNestC hC hNonspanC
      refine ⟨some S, by simp [hColumn, optionalProducerRegion, S, ProducerSliceShape.region], ?_⟩
      intro R hR
      have hEq : R = C := by simpa [optionalProducerComponents, S, ProducerSliceShape.components] using hR
      exact Or.inl ⟨hEq, hColumn⟩
    · by_cases hLead : capEscapeLeadActive z height lead upper t
      · let S : ProducerSliceShape A := .rectangle (square wide q) hNestQ hPosQ hNonspanQ
        refine ⟨some S, by simp [hColumn, hLead, optionalProducerRegion, S, ProducerSliceShape.region], ?_⟩
        intro R hR
        have hEq : R = square wide q := by simpa [optionalProducerComponents, S, ProducerSliceShape.components] using hR
        exact Or.inr (Or.inr (Or.inr ⟨hEq, hLead⟩))
      · exact ⟨none, by simp [hColumn, hLead, optionalProducerRegion], by simp [optionalProducerComponents]⟩

end ContinuousRectangleTilings


