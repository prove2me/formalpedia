-- Prove2me | Definitions.hex_aa.hex_6b.Def_RectangleTilingsSparseParkedBoundaries
-- name    : RectangleTilingsSparseParkedBoundaries
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:42:02.048956+00:00
-- url     : https://prove2.me/theorems/aa6bb15a-03ed-533a-9be1-36bde358cbc3
-- title:
--   RectangleTilingsSparseParkedBoundaries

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_e0.hex_a9.Def_RectangleTilingsBoundaryHeightNormalization
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization

/-! The sparse parking invariants track the actual parked anchors. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization

open TypedParticle ParticleBoundaryStages SparseDetours

/-- Literal endpoint height offsets do not affect the normalized
parking geometry. -/
theorem Boundary_normalized_isSparse {a g S : ℕ} {M : ℕ+} {base : HalfOpenLatticeBox 2}
    (B : Boundary a)
    (hMargin : ∀ p ∈ B.anchors, BoundaryMargin a g base p)
    (hSep : ∀ p ∈ B.anchors, ∀ q ∈ B.anchors, p ≠ q → (square a p).SeparatedBy (square a q) (S : ℤ)) :
    IsSparse M base S g (B.normalizeHeights M) :=
  ⟨fun p _ => phaseHeight_bounds M (B.height p), hMargin, hSep⟩

/-- The union of old and new parked packets has the exact sum of their
anchor counts. -/
theorem IsSparse.append_with_count {a g S : ℕ} {M : ℕ+} {base : HalfOpenLatticeBox 2}
    {A B : Boundary a} (hA : IsSparse M base S g A) (hB : IsSparse M base S g B)
    (ha : 0 < a) (hd : Disjoint A.footprints B.footprints)
    (hCross : ∀ p ∈ B.anchors, ∀ q ∈ A.anchors, (square a p).SeparatedBy (square a q) (S : ℤ)) :
    IsSparse M base S g (A.append B hd) ∧ (A.append B hd).anchors.card = A.anchors.card + B.anchors.card :=
  ⟨hA.append hB hd hCross, Finset.card_union_of_disjoint (A.anchor_disjoint B ha hd)⟩

/-- Strict sparse margins give the thick-or-contact geometry for the
stationary squares in a physical absorption stage. -/
theorem IsSparse.bottomPortClearance {a g S C : ℕ} {M : ℕ+} {base : HalfOpenLatticeBox 2} {X : Boundary a}
    (h : IsSparse M base S g X) (ha : C ≤ a) (hg : 6 * C ≤ g) (hS : g ≤ S)
    (hBase : ∀ j, (C : ℤ) ≤ base.upper j - base.lower j) :
    BottomPortClearance C base X.anchors (square a) := by
  have hc : (C : ℤ) ≤ g := Int.ofNat_le.mpr (by omega)
  have ha' : (C : ℤ) ≤ a := Int.ofNat_le.mpr ha
  have hsep : 6 * (C : ℤ) ≤ S := by exact_mod_cast hg.trans hS
  refine ⟨hBase, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp j
    have hm := h.margin p hp j
    change base.lower j ≤ p j ∧ p j ≤ p j + (a : ℤ) ∧ p j + (a : ℤ) ≤ base.upper j
    omega
  · intro p _ j
    change (C : ℤ) ≤ p j + (a : ℤ) - p j
    omega
  · intro p hp j
    have hm := (h.margin p hp j).1
    exact Or.inr (by change (C : ℤ) ≤ p j - base.lower j; omega)
  · intro p hp j
    have hm := (h.margin p hp j).2
    exact Or.inr (by change (C : ℤ) ≤ base.upper j - (p j + (a : ℤ)); omega)
  · exact fun p hp q hq hn => (h.separated p hp q hq hn).lower_gap hsep

end ContinuousRectangleTilings.SparseRelationRealization


