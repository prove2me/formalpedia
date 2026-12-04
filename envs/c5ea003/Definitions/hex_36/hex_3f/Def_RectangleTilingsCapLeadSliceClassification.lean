-- Prove2me | Definitions.hex_36.hex_3f.Def_RectangleTilingsCapLeadSliceClassification
-- name    : RectangleTilingsCapLeadSliceClassification
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:10:54.998901+00:00
-- url     : https://prove2.me/theorems/363f1920-0a37-592d-bf81-5a998daf5f3f
-- title:
--   RectangleTilingsCapLeadSliceClassification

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
import Definitions.hex_1a.hex_5a.Def_RectangleTilingsRegisteredRibSliceExterior
import Definitions.hex_92.hex_63.Def_RectangleTilingsCapCornerLeadTail
import Definitions.hex_37.hex_0a.Def_RectangleTilingsCapWallTurnSliceShape
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_35.hex_15.Def_RectangleTilingsCapCornerEscapePlacement
import Definitions.hex_4c.hex_33.Def_RectangleTilingsCapCornerEscapeChain
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_6c.hex_b6.Def_RectangleTilingsPrismConnectivity
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! Exact height-by-height readback of the literal cap relay with its
extended last receiver. The touching strip, turn, and room constitute one
oriented wall-turn; the initial column and outgoing lead are rectangles. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours
open scoped Classical

def capEscapeColumnActive (cut z : ℤ) (height : ℕ) (upper : Bool) (t : ℤ) : Prop :=
  if upper then z + (height : ℤ) ≤ t ∧ t < cut else cut ≤ t ∧ t < z

def capEscapeLeadActive (z : ℤ) (height lead : ℕ) (upper : Bool) (t : ℤ) : Prop :=
  (if upper then z - (lead : ℤ) else z) ≤ t ∧
    t < (if upper then z + (height : ℤ) else z + (height : ℤ) + lead)

def capEscapeLeadSlice (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (t : ℤ) : Set (Site 2) :=
  {p | ∃ v : Fin 4, liftSite t p ∈
    (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).finsetCells}

theorem capEscapeLeadSlice_union (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (t : ℤ) :
    capEscapeLeadSlice C q cut z height wide lead upper lowerWall t =
      (if capEscapeColumnActive cut z height upper t then C.cells else ∅) ∪
      (if z ≤ t ∧ t < z + (height : ℤ) then
        (capEscapeWallStrip C (q 0) wide).cells ∪ (capEscapeTrimmedTurn C q wide lowerWall).cells else ∅) ∪
      (if capEscapeLeadActive z height lead upper t then (square wide q).cells else ∅) := by
  classical
  ext p
  have ex4 (P : Fin 4 → Prop) : (∃ v, P v) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
    constructor
    · rintro ⟨v, hv⟩; fin_cases v <;> tauto
    · rintro (h | h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
  have h0 : liftSite t p ∈ (capEscapeLeadCell C q cut z height wide lead upper lowerWall 0).finsetCells ↔
      capEscapeColumnActive cut z height upper t ∧ p ∈ C.cells := by
    change liftSite t p ∈ (capEscapeInitialColumn C cut z height upper).finsetCells ↔ _
    rw [mem_liftSite_box]
    cases upper <;> change (_ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ _) <;> exact and_assoc.symm
  have h1 : liftSite t p ∈ (capEscapeLeadCell C q cut z height wide lead upper lowerWall 1).finsetCells ↔
      (z ≤ t ∧ t < z + (height : ℤ)) ∧ p ∈ (capEscapeWallStrip C (q 0) wide).cells := by
    change liftSite t p ∈ (tailPrismBox z height (capEscapeWallStrip C (q 0) wide)).finsetCells ↔ _
    rw [mem_liftSite_box]
    change (z ≤ t ∧ t < z + (height : ℤ) ∧ p ∈ (capEscapeWallStrip C (q 0) wide).cells) ↔ _
    exact and_assoc.symm
  have h2 : liftSite t p ∈ (capEscapeLeadCell C q cut z height wide lead upper lowerWall 2).finsetCells ↔
      (z ≤ t ∧ t < z + (height : ℤ)) ∧ p ∈ (capEscapeTrimmedTurn C q wide lowerWall).cells := by
    change liftSite t p ∈ (tailPrismBox z height (capEscapeTrimmedTurn C q wide lowerWall)).finsetCells ↔ _
    rw [mem_liftSite_box]
    change (z ≤ t ∧ t < z + (height : ℤ) ∧ p ∈ (capEscapeTrimmedTurn C q wide lowerWall).cells) ↔ _
    exact and_assoc.symm
  have h3 : liftSite t p ∈ (capEscapeLeadCell C q cut z height wide lead upper lowerWall 3).finsetCells ↔
      capEscapeLeadActive z height lead upper t ∧ p ∈ (square wide q).cells := by
    change liftSite t p ∈ (capEscapeLeadTail q z height wide lead upper).finsetCells ↔ _
    rw [mem_liftSite_box]
    rcases capEscapeLeadTail_endpoints q z height wide lead upper with ⟨hl, hu, _⟩
    rw [hl, hu]
    change _ ↔ (_ ∧ _) ∧ _
    exact and_assoc.symm
  change (∃ v, _) ↔ _
  rw [ex4, h0, h1, h2, h3]
  clear h0 h1 h2 h3 ex4
  split_ifs <;> simp_all only [Set.mem_union, Set.mem_empty_iff_false] <;> tauto

theorem capEscapeLeadSlice_at_band (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (t : ℤ)
    (hBand : z ≤ t ∧ t < z + (height : ℤ))
    (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    capEscapeLeadSlice C q cut z height wide lead upper lowerWall t =
      (capEscapeWallStrip C (q 0) wide).cells ∪ (capEscapeWholeStem C q wide lowerWall).cells := by
  have hNotColumn : ¬capEscapeColumnActive cut z height upper t := by
    cases upper <;> simp [capEscapeColumnActive] <;> omega
  have hLead : capEscapeLeadActive z height lead upper t := by
    have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
    cases upper <;> simp [capEscapeLeadActive] <;> omega
  rw [capEscapeLeadSlice_union, if_neg hNotColumn, if_pos hBand, if_pos hLead,
    capEscapeWholeStem_union_exact C q wide lowerWall hTurn]
  ext p
  simp only [Set.mem_union, Set.mem_empty_iff_false]
  tauto

theorem capEscapeLeadSlice_outside_band (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (t : ℤ)
    (hBand : ¬(z ≤ t ∧ t < z + (height : ℤ))) :
    capEscapeLeadSlice C q cut z height wide lead upper lowerWall t =
      if capEscapeColumnActive cut z height upper t then C.cells
      else if capEscapeLeadActive z height lead upper t then (square wide q).cells else ∅ := by
  have hExclusive : ¬(capEscapeColumnActive cut z height upper t ∧ capEscapeLeadActive z height lead upper t) := by
    cases upper <;> simp [capEscapeColumnActive, capEscapeLeadActive] <;> omega
  rw [capEscapeLeadSlice_union, if_neg hBand]
  split_ifs <;> simp_all

end ContinuousRectangleTilings


