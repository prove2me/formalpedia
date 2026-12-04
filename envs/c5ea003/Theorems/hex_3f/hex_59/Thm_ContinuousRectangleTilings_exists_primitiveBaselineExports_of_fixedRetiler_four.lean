-- Prove2me | Theorems.hex_3f.hex_59.Thm_ContinuousRectangleTilings_exists_primitiveBaselineExports_of_fixedRetiler_four
-- name    : ContinuousRectangleTilings.exists_primitiveBaselineExports_of_fixedRetiler_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:57:36.715069+00:00
-- url     : https://prove2.me/theorems/3f599bbd-c5da-5c04-88d9-27b98f66de85
-- title:
--   Protected residue-baseline outlets using a fixed primitive retiler
-- statement:
--   For a given positive outlet width, common period and primitive retiler, the theorem selects protected windows above prescribed residue baselines for a finite disjoint family of projected primitives. The literal outputs span each normal side, end at the emission face, and retain the prism's charge while admitting a positive tiling of the remaining cells.
-- source:
--   Lean project Theorems/RectangleTilingsFixedWindowExportSelectors.lean, lines 196–369. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and count-first bounds (lines 194–204).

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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose one narrow primitive retiler before imposing any spatial guard. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_primitiveBaselineExports_of_fixedRetiler_four {P : Finset (Box 4)}
    (M : ℕ+) (C : ℕ) (hC : 0 < C) (build : PrimitiveWindowRetiler P M C)
    (G : ℤ) (hG : 0 ≤ G) :
    ∃ radius : ℤ, 0 < radius ∧
    ∀ {ι : Type} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
      (normal : ι → Fin 3) (baseline : ι → Site 3) (movie : Fin 4) (start : ι → ℤ) (height : ι → ℕ),
    ((I : Set ι).PairwiseDisjoint fun p => (B p).cells) →
    (∀ p ∈ I, ∀ j ≠ normal p, (B p).lower j + radius ≤ baseline p j ∧
      baseline p j + radius < (B p).upper j ∧ (M : ℤ) ∣ baseline p j - (B p).lower j) →
    (∀ p ∈ I, (B p).lower (normal p) < (B p).upper (normal p)) →
    (∀ p ∈ I, (M : ℤ) ∣ (B p).upper (normal p) - (B p).lower (normal p)) →
    (∀ p ∈ I, 2 * C + (M : ℕ) ≤ height p) →
    ∃ Q : ι → HalfOpenLatticeBox 4,
      (∀ p ∈ I,
        let axis := movie.succAbove (normal p)
        let full := extrudedRegion movie (start p) (height p) (B p).finsetCells
        (Q p).lower axis = (B p).lower (normal p) ∧
        (Q p).upper axis = (B p).upper (normal p) ∧
        (Q p).upper movie = start p + (height p : ℤ) ∧
        (∀ j ≠ axis, (C : ℤ) ≤ (Q p).upper j - (Q p).lower j ∧
          (Q p).upper j - (Q p).lower j < (C : ℤ) + (M : ℤ)) ∧
        (Q p).finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ (Q p).finsetCells) ∧
        finiteRegionCharge P (Q p).finsetCells = finiteRegionCharge P full ∧
        (∀ j ≠ normal p, baseline p j ≤ (Q p).lower (movie.succAbove j) ∧
          (Q p).upper (movie.succAbove j) ≤ baseline p j + radius)) ∧
      ((I : Set ι).Pairwise fun p q => (projectedLatticeBox (Q p) movie).SeparatedBy
        (projectedLatticeBox (Q q) movie) G) ∧
      (∀ p ∈ I, ∀ j ≠ normal p,
        (B p).lower j + G ≤ (Q p).lower (movie.succAbove j) ∧
        (Q p).upper (movie.succAbove j) + G ≤ (B p).upper j) := by sorry
