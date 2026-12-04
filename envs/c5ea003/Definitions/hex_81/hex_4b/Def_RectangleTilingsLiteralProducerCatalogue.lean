-- Prove2me | Definitions.hex_81.hex_4b.Def_RectangleTilingsLiteralProducerCatalogue
-- name    : RectangleTilingsLiteralProducerCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:22:27.581481+00:00
-- url     : https://prove2.me/theorems/814b1657-2841-5418-b572-508a37befc05
-- title:
--   RectangleTilingsLiteralProducerCatalogue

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
import Definitions.hex_78.hex_f1.Def_RectangleTilingsCapLeadTopologyRegistry
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_04.hex_62.Def_RectangleTilingsProducerSliceShapes
import Definitions.hex_6c.hex_b6.Def_RectangleTilingsPrismConnectivity
import Definitions.hex_31.hex_3b.Def_RectangleTilingsCapLeadSliceShapes
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_1a.hex_5a.Def_RectangleTilingsRegisteredRibSliceExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_db.hex_da.Def_RectangleTilingsClippedBoxRemoval
import Definitions.hex_36.hex_3f.Def_RectangleTilingsCapLeadSliceClassification
import Definitions.hex_92.hex_63.Def_RectangleTilingsCapCornerLeadTail

/-! Literal native prisms and cap relays give a geometric producer
catalogue. Slice shapes, exact regions, and active registry readback are
proved from these literal constructors. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours
open scoped Classical

inductive LiteralProducer (A : HalfOpenLatticeBox 2) : Type
  | native (R : HalfOpenLatticeBox 3)
      (nested : (RodPrivateColumns.transverse R).IsNestedIn A)
      (positive : ∀ j : Fin 2, R.lower j.succ < R.upper j.succ)
      (nonspanning : TwoNonspanningCoordinates A (RodPrivateColumns.transverse R))
  | cap (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ) (height wide lead : ℕ)
      (upper : Bool) (flip : Fin 2 → Bool)
      (width : 0 < wide) (positive : ∀ j, C.lower j < C.upper j) (nested : C.IsNestedIn A)
      (wall : ∀ j, if flip j then C.upper j = A.upper j else C.lower j = A.lower j)
      (far : ∀ j, if flip j then q j + (wide : ℤ) < C.lower j else C.upper j < q j)
      (inside : ∀ j, A.lower j < q j ∧ q j + (wide : ℤ) < A.upper j)

def LiteralProducer.cells {A : HalfOpenLatticeBox 2} (P : LiteralProducer A) : Finset (Site 3) := by
  cases P with
  | native R _ _ _ => exact R.finsetCells
  | cap C q cut z height wide lead upper flip _ _ _ _ _ _ =>
    exact Finset.univ.biUnion fun v => (capEscapeLeadCell C q cut z height wide lead upper (!(flip 1)) v).finsetCells

def LiteralProducer.registry {A : HalfOpenLatticeBox 2} (P : LiteralProducer A) : Finset (HalfOpenLatticeBox 3) := by
  cases P with
  | native R _ _ _ => exact {R}
  | cap C q cut z height wide lead upper flip _ _ _ _ _ _ =>
    exact Finset.univ.image (capEscapeTopologyCell C q cut z height wide lead upper (!(flip 1)))

theorem LiteralProducer.exists_sliceShape {A : HalfOpenLatticeBox 2} (P : LiteralProducer A) (t : ℤ) :
    ∃ S : Option (ProducerSliceShape A),
      {p | liftSite t p ∈ P.cells} = optionalProducerRegion S ∧
      ∀ Q ∈ optionalProducerComponents S, ∃ R ∈ P.registry,
        Q = RodPrivateColumns.transverse R ∧ R.lower 0 ≤ t ∧ t < R.upper 0 := by
  cases P with
  | native R hNest hPos hNonspan =>
    by_cases hActive : R.lower 0 ≤ t ∧ t < R.upper 0
    · let S : ProducerSliceShape A := .rectangle (RodPrivateColumns.transverse R) hNest hPos hNonspan
      refine ⟨some S, ?_, ?_⟩
      · ext p
        change liftSite t p ∈ R.finsetCells ↔ p ∈ (RodPrivateColumns.transverse R).cells
        rw [mem_liftSite_box]
        exact ⟨fun h => h.2.2, fun h => ⟨hActive.1, hActive.2, h⟩⟩
      · intro Q hQ
        have hEq : Q = RodPrivateColumns.transverse R := by
          simpa [S, optionalProducerComponents, ProducerSliceShape.components] using hQ
        exact ⟨R, Finset.mem_singleton_self _, hEq, hActive⟩
    · refine ⟨none, ?_, by simp [optionalProducerComponents]⟩
      ext p
      change liftSite t p ∈ R.finsetCells ↔ p ∈ (∅ : Set (Site 2))
      rw [mem_liftSite_box]
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hl, hu, _⟩
      exact hActive ⟨hl, hu⟩
  | cap C q cut z height wide lead upper flip hWide hPos hNest hWall hFar hInside =>
    obtain ⟨S, hRead, hComponents⟩ := exists_capEscapeLeadSliceShape_registered A C q cut z height wide lead
      upper flip t hWide hPos hNest hWall hFar hInside
    refine ⟨S, ?_, ?_⟩
    · rw [← hRead]
      ext p
      change liftSite t p ∈ Finset.univ.biUnion (fun v =>
        (capEscapeLeadCell C q cut z height wide lead upper (!(flip 1)) v).finsetCells) ↔
          ∃ v : Fin 4, liftSite t p ∈ (capEscapeLeadCell C q cut z height wide lead upper (!(flip 1)) v).finsetCells
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    · intro Q hQ
      obtain ⟨v, hEq, hActive⟩ := hComponents Q hQ
      exact ⟨capEscapeTopologyCell C q cut z height wide lead upper (!(flip 1)) v,
        Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, hEq, hActive⟩

def LiteralProducer.sliceShape {A : HalfOpenLatticeBox 2} (P : LiteralProducer A) (t : ℤ) :
    Option (ProducerSliceShape A) := (P.exists_sliceShape t).choose





end ContinuousRectangleTilings


