-- Prove2me | Theorems.hex_75.hex_28.Thm_ContinuousRectangleTilings_actual_singletonParkedBlockGeometry
-- name    : ContinuousRectangleTilings.actual_singletonParkedBlockGeometry
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:02:34.277256+00:00
-- url     : https://prove2.me/theorems/752861e1-fb9e-5340-9bec-c606320048da
-- title:
--   Boundary-grouped geometry for singleton parked boxes
-- statement:
--   In a three-dimensional ambient box, consider regular native regions, separated foreign boxes and parked boxes anchored to one of the two normal ends. Given the stated size, clearance and connectivity assumptions, the parked boxes form valid boundary groups with one member per group and transverse frames obtained by padding each parked footprint.
-- source:
--   Lean project Theorems/RectangleTilingsSingletonParkedCollectorBlocks.lean, lines 20–127.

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_04.hex_e2.Def_RectangleTilingsSingletonParkedCollectorBlocks
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Once the actual sources have been parked at the required spacing,
each old terminal has its own frame. Enlarge just its lateral footprint
by the early local clearance and keep the original terminal unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

theorem ContinuousRectangleTilings.actual_singletonParkedBlockGeometry {ν ε τ : Type}
    (minimum oldBound oldClear C mesh : ℕ)
    (B : HalfOpenLatticeBox 3) (N : Finset ν) (F : Finset ε) (T : Finset τ)
    (W : ν → HalfOpenLatticeBox 3) (foreign : ε → HalfOpenLatticeBox 3)
    (old : τ → HalfOpenLatticeBox 3) (upper : τ → Bool) :
    let members := fun p => T.filter fun q => q = p
    let frame := fun p => parkedTerminalFrame oldClear (old p)
    (∀ j : Fin 2, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ) →
    ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0 →
    (∀ v ∈ N, HasRegularEndpoints B C (W v)) →
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((N.biUnion fun v => (W v).finsetCells) : Set (Site 3))) →
    (B.finsetCells \ N.biUnion (fun v => (W v).finsetCells)).Nonempty →
    (∀ p ∈ F, (foreign p).IsNestedIn B ∧ NonspanningTwo B (foreign p) ∧
      (∀ j, (C : ℤ) ≤ (foreign p).upper j - (foreign p).lower j) ∧
      (∀ j, ((foreign p).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (foreign p).lower j - B.lower j) ∧
        ((foreign p).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (foreign p).upper j))) →
    ((F : Set ε).Pairwise fun p q => (foreign p).SeparatedBy (foreign q) (6 * (C : ℤ) + 1)) →
    (∀ p ∈ F, ∀ v ∈ N, (foreign p).SeparatedBy (W v) (3 * (C : ℤ) + 1)) →
    (∀ p ∈ T, (old p).IsNestedIn B ∧
      (if upper p then (old p).upper 0 = B.upper 0 else (old p).lower 0 = B.lower 0) ∧
      (∀ j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) ∧
      (∀ j : Fin 2, B.lower j.succ + (oldClear : ℤ) ≤ (old p).lower j.succ ∧
        (old p).upper j.succ + (oldClear : ℤ) ≤ B.upper j.succ)) →
    ((T : Set τ).Pairwise fun p q => upper p = upper q →
      (tailLatticeBox (old p)).SeparatedBy (tailLatticeBox (old q))
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ))) →
    (∀ p ∈ T, ∀ q ∈ F, (tailLatticeBox (old p)).SeparatedBy (tailLatticeBox (foreign q))
      (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    (∀ p ∈ T, ∀ q ∈ N, (tailLatticeBox (old p)).SeparatedBy (tailLatticeBox (W q))
      (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    ActualBoundaryGroupedGeometry minimum 1 oldBound oldClear C mesh (oldBound + 2 * oldClear)
      B N F T W foreign members old frame upper := by sorry
