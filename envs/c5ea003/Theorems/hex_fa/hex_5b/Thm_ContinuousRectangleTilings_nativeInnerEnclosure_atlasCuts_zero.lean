-- Prove2me | Theorems.hex_fa.hex_5b.Thm_ContinuousRectangleTilings_nativeInnerEnclosure_atlasCuts_zero
-- name    : ContinuousRectangleTilings.nativeInnerEnclosure_atlasCuts_zero
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:03:24.805806+00:00
-- url     : https://prove2.me/theorems/fa5b5b67-df82-544d-9e2d-82ad62b26e97
-- title:
--   Absolute grid cuts for the actual inner native enclosure
-- statement:
--   For an oriented inner box nested in a coarse-cut outer guard, the theorem proves that both endpoints in every axis are allowed absolute coarse atlas cuts. It assumes the inner endpoint phases, width and far-wall bounds, with an explicit branch for copying the near guard endpoint.
-- source:
--   Lean project Theorems/RectangleTilingsNativeInnerAtlasCuts.lean, lines 10–85. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, geometric filling on periodic cuts (lines 194–204).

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Coarse readback for the inner native enclosure at its literal wall. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.nativeInnerEnclosure_atlasCuts_zero
    (B G : HalfOpenLatticeBox 3) (a : Site 3) (s : Fin 3 → Bool)
    (lo hi : Site 3) (mesh fat : ℕ) (hFat : 0 < fat)
    (hG : G.IsNestedIn B)
    (hCut : ∀ j, IsCoarseAtlasCut B 0 mesh fat j (G.lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j (G.upper j))
    (hFar : ∀ j, if s j then B.lower j + (fat : ℤ) ≤ G.lower j else G.upper j + (fat : ℤ) ≤ B.upper j)
    (hWall : ∀ j, (if s j then G.upper j = B.upper j else G.lower j = B.lower j) →
      openCornerAmbientLo a s G j = 0)
    (hLo : ∀ j, lo j ≤ 0)
    (hWidth : ∀ j, (fat : ℤ) ≤ hi j - lo j)
    (hPhaseHigh : ∀ j, (mesh : ℤ) ∣ physicalChartCut a s j (hi j))
    (hPhaseLow : ∀ j, lo j = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j (lo j)) :
    let R := openCornerBox a s lo hi
    R.IsNestedIn G →
    ∀ j, IsCoarseAtlasCut B 0 mesh fat j (R.lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j (R.upper j) := by sorry
