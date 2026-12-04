-- Prove2me | Definitions.hex_0d.hex_1a.Def_RectangleTilingsLiteralCapCornerCatalogue
-- name    : RectangleTilingsLiteralCapCornerCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:28:52.95449+00:00
-- url     : https://prove2.me/theorems/0d1a4302-d2a8-5127-a553-afb01b375a41
-- title:
--   RectangleTilingsLiteralCapCornerCatalogue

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
import Definitions.hex_81.hex_4b.Def_RectangleTilingsLiteralProducerCatalogue
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A literal cap corner and the actual selected q margin determine its
orientation and all strict wall-turn inequalities. No reflection flag is
chosen by the caller. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours
open scoped Classical

def capCornerFlip (A C : HalfOpenLatticeBox 2) : Fin 2 → Bool :=
  fun j => decide (C.lower j ≠ A.lower j)

@[simp] theorem capCornerFlip_lowerWall (A C : HalfOpenLatticeBox 2) (j : Fin 2) :
    (!(capCornerFlip A C j)) = decide (C.lower j = A.lower j) := by
  simp [capCornerFlip]

theorem capCornerFlip_wall (A C : HalfOpenLatticeBox 2)
    (hCorner : ∀ j, C.lower j = A.lower j ∨ C.upper j = A.upper j) :
    ∀ j, if capCornerFlip A C j then C.upper j = A.upper j else C.lower j = A.lower j := by
  intro j
  by_cases h : C.lower j = A.lower j
  · simp [capCornerFlip, h]
  · simpa [capCornerFlip, h] using (hCorner j).resolve_left h

theorem capCornerFlip_far (A B C : HalfOpenLatticeBox 2) (q : Site 2)
    (mesh wide margin : ℕ) (hB : B.IsNestedIn A)
    (hCorner : ∀ j, C.lower j = A.lower j ∨ C.upper j = A.upper j)
    (hWidth : ∀ j, C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hMargin : 3 * mesh ≤ margin)
    (hQ : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    ∀ j, if capCornerFlip A C j then q j + (wide : ℤ) < C.lower j else C.upper j < q j := by
  intro j
  have hb := hB j
  have hw := hWidth j
  have hq := hQ j
  have hm : ((3 * mesh : ℕ) : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  by_cases h : C.lower j = A.lower j
  · simp [capCornerFlip, h]
    omega
  · have hu := (hCorner j).resolve_left h
    simp [capCornerFlip, h]
    omega

def literalCapCornerProducer (A B C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (mesh height wide lead margin : ℕ) (upper : Bool)
    (hMesh : 0 < mesh) (hWide : 0 < wide) (hB : B.IsNestedIn A)
    (hC : ∀ j, C.lower j < C.upper j) (hNestC : C.IsNestedIn A)
    (hCorner : ∀ j, C.lower j = A.lower j ∨ C.upper j = A.upper j)
    (hWidth : ∀ j, C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hMargin : 3 * mesh ≤ margin)
    (hQ : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    LiteralProducer A :=
  .cap C q cut z height wide lead upper (capCornerFlip A C) hWide hC hNestC
    (capCornerFlip_wall A C hCorner)
    (capCornerFlip_far A B C q mesh wide margin hB hCorner hWidth hMargin hQ)
    (by
      have hm : (0 : ℤ) < margin := Int.natCast_pos.mpr (by omega)
      intro j
      have hb := hB j
      have hq := hQ j
      exact ⟨by omega, by omega⟩)



end ContinuousRectangleTilings


