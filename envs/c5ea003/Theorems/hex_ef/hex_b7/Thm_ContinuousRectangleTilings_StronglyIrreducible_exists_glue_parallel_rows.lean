-- Prove2me | Theorems.hex_ef.hex_b7.Thm_ContinuousRectangleTilings_StronglyIrreducible_exists_glue_parallel_rows
-- name    : ContinuousRectangleTilings.StronglyIrreducible.exists_glue_parallel_rows
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:06:12.259824+00:00
-- url     : https://prove2.me/theorems/efb70179-8ddf-5dbb-b1fc-30aa7a0ab12b
-- title:
--   Gluing two complete parallel rows in a planar subsystem
-- statement:
--   Let $X$ be a closed, shift-invariant, strongly irreducible subset of the planar configurations over a compact Hausdorff alphabet. There is a single positive height $H$ such that for any $x,y\in X$, some $z\in X$ has the origin row of $x$ at height zero and the origin row of $y$ at height $H$.
-- source:
--   Lean project Theorems/RectangleTilingsRowGluing.lean, lines 20–87.

import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_07.hex_ca.Def_RectangleTilingsStrongIrreducibility
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Gluing parallel rows in a strongly irreducible subshift

The vertical coordinates in the finite displacement gap bound the row
separation needed for gluing. Compactness passes from finite intervals
to the two full rows at that same separation.
-/

set_option autoImplicit false

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.StronglyIrreducible.exists_glue_parallel_rows {A : Type*}
    [TopologicalSpace A] [T2Space A] [CompactSpace A] {X : Set (Site 2 → A)}
    (hSI : StronglyIrreducible X) (hclosed : IsClosed X)
    (hshift : ∀ g, Set.MapsTo (shift g) X X) :
    ∃ H : ℕ, 0 < H ∧ ∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ X,
      (∀ i : ℤ, z ![i, 0] = x ![i, 0]) ∧
      (∀ i : ℤ, z ![i, (H : ℤ)] = y ![i, 0]) := by sorry
