-- Prove2me | Theorems.hex_1a.hex_aa.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_insetPhaseCapGridPieces_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_insetPhaseCapGridPieces_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:41:18.281265+00:00
-- url     : https://prove2.me/theorems/1aaa8e2c-bed5-5912-a7dd-2665b0bf251f
-- title:
--   Periodic grid pieces of an inset phase cap
-- statement:
--   Decompose the prism over a wall-trimmed two-dimensional phase cap outside its grid-aligned reserves into disjoint ordinary pieces and at most four corner pieces. The ordinary pieces have a positive tiling. Each corner contains a full mesh square in the inset rectangle.
-- source:
--   Lean project Theorems/RectangleTilingsInsetPhaseCapGrid.lean, lines 85–229. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Data.Finset.Max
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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_49.hex_1a.Def_RectangleTilingsInsetPhaseCapGrid
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Coalesce the near-wall intervals using existing fine phase cuts. Every
uncovered cap corner then has an entire fine-grid interval inside the
aligned inner base in each lateral coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_insetPhaseCapGridPieces_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ M) :
    ∃ minimum : ℕ, ∀ {ι : Type} (A B : HalfOpenLatticeBox 2) (I : Finset ι)
      (reserve : ι → HalfOpenLatticeBox 2) (phase : Site 2) (mesh : ℕ),
    let levels := insetPhaseCapCuts A B phase mesh
    0 < mesh → minimum ≤ mesh → M ∣ mesh →
    (∀ j, (mesh : ℤ) ≤ B.lower j - A.lower j ∧ (mesh : ℤ) ≤ A.upper j - B.upper j) →
    (∀ j, B.lower j - A.lower j < ((2 * mesh : ℕ) : ℤ) ∧ A.upper j - B.upper j < ((2 * mesh : ℕ) : ℤ)) →
    (∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
    (∀ j, ((2 * mesh : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ i ∈ I, ∀ j, (reserve i).lower j ∈ levels j ∧ (reserve i).upper j ∈ levels j) →
    ∀ start : ℤ, ∀ height : ℕ, minimum ≤ height →
    ∃ ordinary corners : Finset (HalfOpenLatticeBox 2), corners.card ≤ 4 ∧
      (∀ C ∈ corners, C.IsGridCell levels ∧
        (∀ j, (C.lower j = A.lower j ∨ C.upper j = A.upper j) ∧
          (mesh : ℤ) ≤ C.upper j - C.lower j ∧ C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ)) ∧
        ∃ F : HalfOpenLatticeBox 2, F.IsNestedIn C ∧ F.IsNestedIn B ∧
          ∀ j, F.upper j - F.lower j = (mesh : ℤ)) ∧
      let prism := fun C => (tailPrismBox start height C).finsetCells
      (↑(ordinary ∪ corners) : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint prism ∧
      Disjoint ordinary corners ∧
      ((ordinary ∪ corners).biUnion prism) = prism A \ I.biUnion (fun i => prism (reserve i)) ∧
      FiniteRegionTiling P (ordinary.biUnion prism) := by sorry
