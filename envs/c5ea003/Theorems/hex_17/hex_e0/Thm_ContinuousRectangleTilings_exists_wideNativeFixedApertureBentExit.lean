-- Prove2me | Theorems.hex_17.hex_e0.Thm_ContinuousRectangleTilings_exists_wideNativeFixedApertureBentExit
-- name    : ContinuousRectangleTilings.exists_wideNativeFixedApertureBentExit
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:10:18.319789+00:00
-- url     : https://prove2.me/theorems/17e032f6-cd0a-58bf-8ccb-1c0fe25f100b
-- title:
--   Late wide-mesh bent exit with a fixed native aperture
-- statement:
--   Starting with a native exit of fixed aperture and transverse offsets, choose a bent exit whose far coordinates lie on the late wide mesh and avoid the given finite exclusions. The original offsets are preserved, and the late mesh affects the required outward travel.
-- source:
--   Lean project Theorems/RectangleTilingsWideNativeExitSelection.lean, lines 13–127. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select actual fixed-aperture exits whose widened rooms land on the late mesh. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.exists_wideNativeFixedApertureBentExit {J : Type} [Fintype J]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra enlargement : ℕ)
    (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool) (axis : Fin 3) (cut : ℤ)
    {oldMin oldExtra : ℕ} (old : StackedPhysicalExit T oldMin oldExtra F f L s axis)
    (hT : 0 < T) (hAxis : axis ≠ 2)
    (hFit : ∀ j ≠ axis, openCornerNativeOffset T pad axis j ≤ old.offset j ∧
      old.offset j < openCornerNativeOffset T pad axis j + 4 * T ∧ old.offset j + 3 * T + pad ≤ f j)
    (hCut : (f (openCornerTurnAxis axis) : ℤ) ≤ cut)
    (hSlots : ∀ j ≠ (2 : Fin 3),
      ((banned j).card + 1) * (8 * enlargement + 1) ≤ (banned j).card + Fintype.card J + 1)
    (hBudget : minSpan + ((banned axis).card + 1) * (4 * wideNativeGridScale T enlargement) + 3 * T ≤ extra) :
    ∃ X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut,
      ∃ coarse : Site 3, X.native.offset = old.offset ∧
        ∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j) ∧ X.far j ∉ banned j := by sorry
