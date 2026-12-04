-- Prove2me | Definitions.hex_78.hex_f1.Def_RectangleTilingsCapLeadTopologyRegistry
-- name    : RectangleTilingsCapLeadTopologyRegistry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:17:39.485146+00:00
-- url     : https://prove2.me/theorems/78f1321e-2ca8-5b99-af8c-ccf98a703b8b
-- title:
--   RectangleTilingsCapLeadTopologyRegistry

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
import Definitions.hex_31.hex_3b.Def_RectangleTilingsCapLeadSliceShapes
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_04.hex_62.Def_RectangleTilingsProducerSliceShapes
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_36.hex_3f.Def_RectangleTilingsCapLeadSliceClassification
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_37.hex_0a.Def_RectangleTilingsCapWallTurnSliceShape
import Definitions.hex_92.hex_63.Def_RectangleTilingsCapCornerLeadTail
import Definitions.hex_35.hex_15.Def_RectangleTilingsCapCornerEscapePlacement
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_4c.hex_33.Def_RectangleTilingsCapCornerEscapeChain

/-! A cap relay has a finite rod registry for its derived slice collars.
The whole stem replaces the two touching turn/room rectangles only for
topology; the literal positive relay remains unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours
open scoped Classical

def capEscapeTopologyCell (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) : Fin 4 → HalfOpenLatticeBox 3 :=
  ![capEscapeInitialColumn C cut z height upper,
    tailPrismBox z height (capEscapeWallStrip C (q 0) wide),
    tailPrismBox z height (capEscapeWholeStem C q wide lowerWall),
    capEscapeLeadTail q z height wide lead upper]

theorem capEscapeTopologyComponentAt_iff (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (t : ℤ) (R : HalfOpenLatticeBox 2) :
    capEscapeTopologyComponentAt C q cut z height wide lead upper lowerWall t R ↔
      ∃ v : Fin 4, R = RodPrivateColumns.transverse
        (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v) ∧
        (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).lower 0 ≤ t ∧
        t < (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).upper 0 := by
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · refine ⟨0, rfl, ?_⟩
      cases upper <;> exact h
    · exact ⟨1, rfl, h⟩
    · exact ⟨2, rfl, h⟩
    · refine ⟨3, rfl, ?_⟩
      rcases capEscapeLeadTail_endpoints q z height wide lead upper with ⟨hl, hu, _⟩
      change (capEscapeLeadTail q z height wide lead upper).lower 0 ≤ t ∧
        t < (capEscapeLeadTail q z height wide lead upper).upper 0
      rw [hl, hu]
      exact h
  · rintro ⟨v, rfl, hl, hu⟩
    fin_cases v
    · apply Or.inl
      refine ⟨rfl, ?_⟩
      cases upper <;> exact ⟨hl, hu⟩
    · exact Or.inr (Or.inl ⟨rfl, hl, hu⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hl, hu⟩))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      refine ⟨rfl, ?_⟩
      change (capEscapeLeadTail q z height wide lead upper).lower 0 ≤ t at hl
      change t < (capEscapeLeadTail q z height wide lead upper).upper 0 at hu
      rcases capEscapeLeadTail_endpoints q z height wide lead upper with ⟨hlo, hup, _⟩
      rw [hlo] at hl
      rw [hup] at hu
      exact ⟨hl, hu⟩

theorem exists_capEscapeLeadSliceShape_registered (A C : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z : ℤ) (height wide lead : ℕ) (upper : Bool) (flip : Fin 2 → Bool) (t : ℤ)
    (hWide : 0 < wide) (hC : ∀ j, C.lower j < C.upper j) (hNestC : C.IsNestedIn A)
    (hWall : ∀ j, if flip j then C.upper j = A.upper j else C.lower j = A.lower j)
    (hFar : ∀ j, if flip j then q j + (wide : ℤ) < C.lower j else C.upper j < q j)
    (hInside : ∀ j, A.lower j < q j ∧ q j + (wide : ℤ) < A.upper j) :
    ∃ S : Option (ProducerSliceShape A),
      capEscapeLeadSlice C q cut z height wide lead upper (!(flip 1)) t = optionalProducerRegion S ∧
      ∀ R ∈ optionalProducerComponents S, ∃ v : Fin 4,
        R = RodPrivateColumns.transverse (capEscapeTopologyCell C q cut z height wide lead upper (!(flip 1)) v) ∧
        (capEscapeTopologyCell C q cut z height wide lead upper (!(flip 1)) v).lower 0 ≤ t ∧
        t < (capEscapeTopologyCell C q cut z height wide lead upper (!(flip 1)) v).upper 0 := by
  obtain ⟨S, hS, hComponents⟩ := exists_capEscapeLeadSliceShape A C q cut z height wide lead upper flip t
    hWide hC hNestC hWall hFar hInside
  exact ⟨S, hS, fun R hR => (capEscapeTopologyComponentAt_iff C q cut z height wide lead upper (!(flip 1)) t R).mp
    (hComponents R hR)⟩

end ContinuousRectangleTilings


