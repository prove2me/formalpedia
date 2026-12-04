-- Prove2me | Theorems.hex_48.hex_ce.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_protectedPrimitiveExports_at_baselines_widthFirst_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_protectedPrimitiveExports_at_baselines_widthFirst_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:06:57.18555+00:00
-- url     : https://prove2.me/theorems/48cef46d-96f0-58d3-970f-679d0001b46f
-- title:
--   Protected primitive outlets from prescribed residue baselines
-- statement:
--   For a four-dimensional palette satisfying the two-axis condition, the theorem first chooses a positive outlet width at least the requested floor. Given a nonnegative separation demand and disjoint projected primitive boxes with the specified residue baselines, normal periods and extrusion heights, it gives one literal outlet per box. Each residue-compatible outlet preserves the charge of its prism and the prism outside it tiles.
-- source:
--   Lean project Theorems/RectangleTilingsWidthFirstPrescribedWindows.lean, lines 11–187. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and count-first bounds (lines 194–204).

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
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Prescribed residue-correct outlet neighborhoods for protected primitive families. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_protectedPrimitiveExports_at_baselines_widthFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (G : ℤ), 0 ≤ G →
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
