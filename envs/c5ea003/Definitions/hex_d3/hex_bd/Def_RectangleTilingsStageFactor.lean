-- Prove2me | Definitions.hex_d3.hex_bd.Def_RectangleTilingsStageFactor
-- name    : RectangleTilingsStageFactor
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:06:02.514356+00:00
-- url     : https://prove2.me/theorems/d3bd956a-ca2a-5a55-a24c-a21ede8d9304
-- title:
--   RectangleTilingsStageFactor

import Mathlib.Topology.Clopen
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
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
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Definitions.hex_07.hex_ca.Def_RectangleTilingsStrongIrreducibility
import Definitions.hex_3f.hex_a6.Def_RectangleTilingsLocalRules
import Definitions.hex_30.hex_a9.Def_RectangleTilingsCompactTail
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Finite-window tiling rules for sufficiently late stages

Extend the origin rule from the compact free cluster, then apply the
open legality test at the origin to all sufficiently late stages.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Apply a single rule to the window translated to each site. -/
def latticeBlockCode {d : ℕ} {A B : Type*} (W : Finset (Site d))
    (rule : (↥W → A) → B) (x : Site d → A) (u : Site d) : B :=
  rule (fun w => x (u + w.val))







/-- The compatibility condition checked at the origin of a tile labeling. -/
def IsTilingAtOrigin {d : ℕ} {P : Finset (Box d)} (x : Site d → TileLabel P) : Prop :=
  ∀ v : Offset (x 0).tile.val,
    x (0 - offsetVector (x 0).offset + offsetVector v) = ⟨(x 0).tile, v⟩











end ContinuousRectangleTilings


