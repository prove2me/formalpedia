-- Prove2me | Theorems.hex_c6.hex_d3.Thm_ContinuousRectangleTilings_exists_extendingDiagonalCapShoulder
-- name    : ContinuousRectangleTilings.exists_extendingDiagonalCapShoulder
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:08:56.975874+00:00
-- url     : https://prove2.me/theorems/c6d34183-f9a8-5efb-875d-9afb0172331d
-- title:
--   Widening both shoulders of diagonal cap carriers
-- statement:
--   For diagonally ordered carrier boxes with disjoint original shoulders and enough period-compatible extra room, enlarge both shoulders to the requested width. The modified coordinate stretches keep the surrounding cuts and all residues fixed, and each carrier's own widths are unchanged.
-- source:
--   Lean project Theorems/RectangleTilingsCapShoulderStretch.lean, lines 14–121. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Stretch each cap array's two shoulders and keep the array itself literal. -/

set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators

theorem ContinuousRectangleTilings.exists_extendingDiagonalCapShoulder (M : ℕ+) (n : ℕ) (box : Fin n → HalfOpenLatticeBox 3)
    (low high : Site 3) (hRoom : ∀ j, low j < high j)
    (f : Fin 3 → ℤ → ℤ) (hf : ∀ j, StrictMono (f j)) (hM : ∀ j u, f j u ≡ u [ZMOD (M : ℤ)])
    (W0 W : ℤ) (hW0 : 0 < W0) (hW : W0 ≤ W) (hPer : (M : ℤ) ∣ W - W0)
    (hIn : ∀ p j, low j < (box p).lower j - W0 ∧ (box p).upper j + W0 < high j)
    (hPos : ∀ p j, (box p).lower j < (box p).upper j)
    (hPair : ∀ p q : Fin n, p.val < q.val → ∀ j, (box p).upper j + W0 ≤ (box q).lower j - W0)
    (hExtra : ∀ j, (2 * (n : ℤ)) * (W - W0) ≤ f j (high j) - f j (low j) - (high j - low j)) :
    ∃ g : Fin 3 → ℤ → ℤ, (∀ j, StrictMono (g j)) ∧ (∀ j u, g j u ≡ u [ZMOD (M : ℤ)]) ∧
    (∀ j u, u ≤ low j ∨ high j ≤ u → g j u = f j u) ∧
    (∀ p j, g j ((box p).upper j) - g j ((box p).lower j) = (box p).upper j - (box p).lower j ∧
      g j ((box p).lower j - W0) = g j ((box p).lower j) - W ∧
      g j ((box p).upper j + W0) = g j ((box p).upper j) + W) := by sorry
