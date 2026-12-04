-- Prove2me | Definitions.hex_97.hex_b6.Def_RectangleTilingsTorusGluing
-- name    : RectangleTilingsTorusGluing
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:06:08.194501+00:00
-- url     : https://prove2.me/theorems/97b683c1-72b8-5c4f-9593-608e42fd6241
-- title:
--   RectangleTilingsTorusGluing

import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_c8.hex_25.Def_RectangleTilingsTorus
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The representative of a torus site in the half-open box with lower corner zero. -/
def torusRepresentative {d m : ℕ} (u : TorusSite d m) : Site d :=
  fun i => ((u i).val : ℤ)

@[simp] theorem torusQuotient_torusRepresentative {d m : ℕ} [NeZero m]
    (u : TorusSite d m) : torusQuotient d m (torusRepresentative u) = u := by
  funext i
  change (((u i).val : ℤ) : ZMod m) = u i
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]



/-- The half-open period box, with a collar of thickness L. -/
def InTorusCollar {d : ℕ} (m L : ℕ) (u : Site d) : Prop :=
  ∀ i, -(L : ℤ) ≤ u i ∧ u i < (m : ℤ) + (L : ℤ)









end ContinuousRectangleTilings


