-- Prove2me | Theorems.hex_54.hex_34.Thm_ContinuousRectangleTilings_exists_inwardRegularCombShelves
-- name    : ContinuousRectangleTilings.exists_inwardRegularCombShelves
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:07:39.776504+00:00
-- url     : https://prove2.me/theorems/5434c22f-d019-5062-90d6-e07d1b69e973
-- title:
--   Interior grid shelves for a regular comb
-- statement:
--   Find a grid enclosure inside the actual physical box with a common interior fat margin and enough reserved upper levels in every coordinate. Already placed rooms satisfying the stronger margin bounds lie on the lower, unreserved part of that grid.
-- source:
--   Lean project Theorems/RectangleTilingsRegularCombShelves.lean, lines 12–76. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select actual deck and spine intervals in a possibly unaligned ambient box. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.exists_inwardRegularCombShelves (B : HalfOpenLatticeBox 3)
    (T fat : ℕ) (reserve : Fin 3 → ℕ) (hT : 0 < T)
    (hWidth : ∀ j, 2 * (fat : ℤ) + ((reserve j : ℤ) + 2) * gridPitch T ≤ B.upper j - B.lower j) :
    ∃ grid : HalfOpenLatticeBox 3,
      (∀ j, B.lower j + (fat : ℤ) ≤ grid.lower j * gridPitch T ∧
        grid.upper j * gridPitch T + (fat : ℤ) ≤ B.upper j) ∧
      (∀ j, grid.lower j ≤ grid.upper j - (reserve j : ℤ)) ∧
      ∀ p : Site 3,
        (∀ j, B.lower j + (fat : ℤ) + gridPitch T ≤ (placedGridRoom T p).lower j ∧
          (placedGridRoom T p).upper j + (fat : ℤ) + ((reserve j : ℤ) + 1) * gridPitch T ≤ B.upper j) →
        p ∈ grid.cells ∧ ∀ j, p j < grid.upper j - (reserve j : ℤ) := by sorry
