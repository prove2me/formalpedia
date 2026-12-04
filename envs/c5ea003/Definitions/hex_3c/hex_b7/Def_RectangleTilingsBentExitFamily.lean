-- Prove2me | Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
-- name    : RectangleTilingsBentExitFamily
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:57:24.400743+00:00
-- url     : https://prove2.me/theorems/3cb78659-1783-5f9b-b053-602af27e3f82
-- title:
--   RectangleTilingsBentExitFamily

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
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Jointly select private far columns after fixed-width native F/G exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

def openCornerTurnAxis (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

theorem openCornerTurnAxis_ne (i : Fin 3) : openCornerTurnAxis i ≠ i := by
  fin_cases i <;> decide







structure FixedApertureBentExit (I : Type*) [Fintype I] (banned : Fin 3 → Finset ℤ)
    (T fat minSpan turnMargin extra : ℕ) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : Fin 3) (cut : ℤ) where
  native : StackedPhysicalExit T minSpan extra F f L s axis
  far : Site 3
  turn : ℕ
  transverse : ∀ j ≠ axis, openCornerNativeOffset T fat axis j ≤ native.offset j ∧
    native.offset j < openCornerNativeOffset T fat axis j + 4 * T ∧ native.offset j + 3 * T + fat ≤ f j
  same : ∀ j ≠ openCornerTurnAxis axis, far j = native.site j
  span_lt : native.span < minSpan + ((banned axis).card + Fintype.card I + 1) * (4 * T)
  turn_min : turnMargin ≤ turn
  turn_lt : turn < turnMargin + ((banned (openCornerTurnAxis axis)).card + Fintype.card I + 1) * (4 * T)
  turn_plane : let j := openCornerTurnAxis axis
    if s j then (placedGridRoom T far).upper j = openCornerAnchor F s j - cut - turn
      else (placedGridRoom T far).lower j = openCornerAnchor F s j + cut + turn
  turn_width : let j := openCornerTurnAxis axis
    let B := placedGridBend T native.site far j (s j) false
    (turnMargin : ℤ) ≤ B.upper j - B.lower j



namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T fat minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T fat minSpan turnMargin extra F f L s axis cut)





end FixedApertureBentExit



end ContinuousRectangleTilings


