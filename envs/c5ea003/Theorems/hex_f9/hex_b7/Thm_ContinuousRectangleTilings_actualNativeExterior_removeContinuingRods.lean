-- Prove2me | Theorems.hex_f9.hex_b7.Thm_ContinuousRectangleTilings_actualNativeExterior_removeContinuingRods
-- name    : ContinuousRectangleTilings.actualNativeExterior_removeContinuingRods
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:07:03.282013+00:00
-- url     : https://prove2.me/theorems/f9b7b00e-a471-5247-919e-0d228265dce8
-- title:
--   Connected exterior after removing continuing rods
-- statement:
--   Inside a three-dimensional box, remove native pieces with a connected nonempty complement. A finite separated family of nested, nonspanning continuing rods can also be removed while the complement remains connected and nonempty.
-- source:
--   Lean project Theorems/RectangleTilingsActualNativeContinuingExterior.lean, lines 16–89. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Removing the exact continuing rods from an already connected native
exterior preserves its connectivity. Adjacent native primitives may
occur, and all detours stay clear of the actual native union. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

theorem ContinuousRectangleTilings.actualNativeExterior_removeContinuingRods {ι κ : Type}
    (B : HalfOpenLatticeBox 3) (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset κ) (R : κ → HalfOpenLatticeBox 3) :
    let native := I.biUnion fun p => (W p).finsetCells
    let foreign := J.biUnion fun p => (R p).finsetCells
    RegionPathConnected LatticeUnitAdjacent (B.cells \ (native : Set (Site 3))) →
    (B.finsetCells \ native).Nonempty →
    (∀ r ∈ J, (R r).IsNestedIn B) →
    (∀ r ∈ J, ∀ j, (R r).lower j < (R r).upper j) →
    (∀ r ∈ J, NonspanningTwo B (R r)) →
    ((J : Set κ).Pairwise fun r s => (R r).SeparatedBy (R s) 1) →
    (∀ r ∈ J, ∀ w ∈ I, (R r).SeparatedBy (W w) 1) →
    RegionPathConnected LatticeUnitAdjacent (B.cells \ ((native ∪ foreign : Finset (Site 3)) : Set (Site 3))) ∧
      (B.finsetCells \ (native ∪ foreign)).Nonempty := by sorry
