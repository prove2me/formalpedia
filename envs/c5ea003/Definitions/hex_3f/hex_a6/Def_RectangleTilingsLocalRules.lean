-- Prove2me | Definitions.hex_3f.hex_a6.Def_RectangleTilingsLocalRules
-- name    : RectangleTilingsLocalRules
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:04:47.923878+00:00
-- url     : https://prove2.me/theorems/3fa6db95-e859-5865-9e95-e5a0c6776173
-- title:
--   RectangleTilingsLocalRules

import Mathlib.Topology.Separation.Hausdorff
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

set_option autoImplicit false

namespace ContinuousRectangleTilings



/-- The closure of all translates in the binary product space. -/
def binaryOrbitClosure {d : ℕ} (x : Site d → Bool) : Set (Site d → Bool) :=
  closure (Set.range (fun g : Site d => shift g x))







end ContinuousRectangleTilings


