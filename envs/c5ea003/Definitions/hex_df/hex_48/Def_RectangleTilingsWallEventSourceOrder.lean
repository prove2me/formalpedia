-- Prove2me | Definitions.hex_df.hex_48.Def_RectangleTilingsWallEventSourceOrder
-- name    : RectangleTilingsWallEventSourceOrder
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:03:09.464065+00:00
-- url     : https://prove2.me/theorems/df483f5e-20b2-5af1-884a-9df425e5563d
-- title:
--   RectangleTilingsWallEventSourceOrder

import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_b1.hex_d4.Def_RectangleTilingsActualEventCountBudget

/-! The source count is independent of the size of the stationary registry. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- The same local event solver in its source-first and legacy quantifier
orders. The boundary packet rule adds further tests where needed. -/
abbrev WallEventSourceOrder (sourceFirst : Bool) (nativeClear scaledPeriod : ℕ)
    (packetRule : ℕ → ℕ → Prop → Prop)
    (body : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  if sourceFirst then
    ∃ arrayBound regularFat regularClear : ℕ, 0 < regularFat ∧ 0 < regularClear ∧
    ∃ sourceBound : ℕ → ℕ → ℕ,
    ∀ stationaryBound : ℕ, ∃ qFat qClear : ℕ, 0 < qFat ∧ 0 < qClear ∧
    ∀ packetGap receiverDepth chartFat nativeGap nativeDepth : ℕ,
      qClear ≤ packetGap → qFat ≤ chartFat →
      packetRule packetGap receiverDepth
        (nativeClear ≤ nativeGap → regularClear ≤ nativeGap → scaledPeriod + nativeGap ≤ nativeDepth →
          body stationaryBound arrayBound regularFat regularClear packetGap receiverDepth chartFat nativeGap nativeDepth
            (sourceBound nativeGap nativeDepth))
  else
    ∀ stationaryBound : ℕ, ∃ arrayBound qFat qClear regularFat regularClear : ℕ,
      0 < qFat ∧ 0 < qClear ∧ 0 < regularFat ∧ 0 < regularClear ∧
    ∀ packetGap receiverDepth chartFat nativeGap nativeDepth : ℕ,
      qClear ≤ packetGap → qFat ≤ chartFat →
      packetRule packetGap receiverDepth
        (nativeClear ≤ nativeGap → regularClear ≤ nativeGap → scaledPeriod + nativeGap ≤ nativeDepth →
          ∃ bound : ℕ, body stationaryBound arrayBound regularFat regularClear packetGap receiverDepth chartFat
            nativeGap nativeDepth bound)



end ContinuousRectangleTilings.LiteralCohortTags


