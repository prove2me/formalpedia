-- Prove2me | Theorems.hex_98.hex_ce.Thm_ContinuousRectangleTilings_exists_paintOwner_constant_on_cube
-- name    : ContinuousRectangleTilings.exists_paintOwner_constant_on_cube
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:35:00.213334+00:00
-- url     : https://prove2.me/theorems/98ce0942-c73d-5233-8379-52bd7dc28bf5
-- title:
--   A cube of constant owner in a lattice coloring
-- statement:
--   A properly colored lattice at a sufficiently large marker scale has a cube of radius the given size on which the painting owner is constant. The center lies within the explicit dimension-dependent distance of the origin.
-- source:
--   Lean project Theorems/RectangleTilingsPaintingSeparation.lean, lines 15–86. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_db.hex_43.Def_RectangleTilingsPainting
import Definitions.hex_02.hex_3d.Def_RectangleTilingsPaintOwnership
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_7d.hex_5e.Def_RectangleTilingsGreedyMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Eventual shift witnesses for painted marker configurations

A bounded chart contains all markers that can cover an inner cube. By
avoiding their coordinate endpoints we find a cube with constant ownership,
where the painted configuration is a translate of the seed.
-/

set_option autoImplicit false

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_paintOwner_constant_on_cube {d R n : ℕ} {c : Site d → ℕ}
    (hc : ProperLatticeColoring (2 * R) c) (hn : ∀ s, c s < n) (L : ℕ)
    (hR : 2 * 5 ^ d * (2 * L + 1) + L ≤ R) :
    ∃ t : Site d, CoordinateDistLE (2 * 5 ^ d * (2 * L + 1)) t 0 ∧
      ∀ u, CoordinateDistLE L u t → paintOwner R n c u = paintOwner R n c t := by sorry
