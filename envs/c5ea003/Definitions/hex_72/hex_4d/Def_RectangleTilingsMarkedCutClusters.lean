-- Prove2me | Definitions.hex_72.hex_4d.Def_RectangleTilingsMarkedCutClusters
-- name    : RectangleTilingsMarkedCutClusters
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:52:00.366103+00:00
-- url     : https://prove2.me/theorems/724d3af3-7853-5dab-b4da-ab73df429b3b
-- title:
--   RectangleTilingsMarkedCutClusters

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
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_ca.hex_ef.Def_RectangleTilingsTwoScaleCutCompression

/-! A finite family of raw cuts splits at its marked adjacent gaps.
Every short raw interval stays within a single resulting cluster. -/

set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings





structure MarkedCutCluster (S : Finset ℤ) (threshold : ℕ) (u v : ℤ) where
  leftBefore : ℤ
  lower : ℤ
  upper : ℤ
  rightAfter : ℤ
  leftAdjacent : AdjacentLatticeCuts S leftBefore lower
  rightAdjacent : AdjacentLatticeCuts S upper rightAfter
  leftLarge : (threshold : ℤ) < lower - leftBefore
  rightLarge : (threshold : ℤ) < rightAfter - upper
  lower_le : lower ≤ u
  upper_le : v ≤ upper
  lower_nearest : ∀ a b, AdjacentLatticeCuts S a b → (threshold : ℤ) < b - a → b ≤ u → b ≤ lower
  upper_nearest : ∀ a b, AdjacentLatticeCuts S a b → (threshold : ℤ) < b - a → v ≤ a → upper ≤ a





end ContinuousRectangleTilings


