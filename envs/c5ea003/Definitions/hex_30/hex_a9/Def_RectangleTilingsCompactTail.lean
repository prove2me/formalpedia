-- Prove2me | Definitions.hex_30.hex_a9.Def_RectangleTilingsCompactTail
-- name    : RectangleTilingsCompactTail
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:04:51.127265+00:00
-- url     : https://prove2.me/theorems/30a995f8-18be-5308-a260-64cda1b1870e
-- title:
--   RectangleTilingsCompactTail

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Compact limits of stages with finite shift witnesses

The intersection of closed tails is a compact invariant set. Eventual
finite witnesses against each shift put that intersection in the free part.
A root legality test open in the product space then holds on every
sufficiently late stage if it holds on the intersection.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The closure of the union of the stages with index at least `N`. -/
def closedStageTail {A : Type*} [TopologicalSpace A] (U : ℕ → Set A) (N : ℕ) : Set A :=
  closure (⋃ m : ℕ, ⋃ _ : N ≤ m, U m)

/-- The configurations that belong to every closed tail. -/
def stageTailCluster {A : Type*} [TopologicalSpace A] (U : ℕ → Set A) : Set A :=
  ⋂ N, closedStageTail U N























end ContinuousRectangleTilings


