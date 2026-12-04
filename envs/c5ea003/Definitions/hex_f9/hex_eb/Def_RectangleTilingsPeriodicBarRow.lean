-- Prove2me | Definitions.hex_f9.hex_eb.Def_RectangleTilingsPeriodicBarRow
-- name    : RectangleTilingsPeriodicBarRow
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:17:58.776802+00:00
-- url     : https://prove2.me/theorems/f9eb4d0d-2b5d-5883-8580-0c3b5cb071c1
-- title:
--   RectangleTilingsPeriodicBarRow

import Mathlib.Tactic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Data.ZMod.Basic
import Init
import Mathlib.Tactic.Group
import Mathlib.Data.Int.Init
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Definitions.hex_f0.hex_13.Def_RectangleTilingsCyclicReduction
import Definitions.hex_26.hex_6b.Def_RectangleTilingsReducedWords
import Definitions.hex_19.hex_11.Def_RectangleTilingsBarPotential
import Definitions.hex_c3.hex_0a.Def_RectangleTilingsBarCocycle
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Periodic rows and powers of the bar cocycle

Only the labels on the horizontal axis must be periodic. The complete tiling
need not be periodic in either direction.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

namespace FlatGridEdges

variable {G : Type*} [Group G]



end FlatGridEdges

namespace BarCocycle

open BarFreeProduct

/-- Exact periodicity of the type-and-offset labels on the horizontal axis. -/
def RowPeriodic {p q : ℕ+} (x : TilingSpace (palette p q)) (m : ℤ) : Prop :=
  ∀ i : ℤ, x.val (![i + m, 0] : Site 2) = x.val (![i, 0] : Site 2)















end BarCocycle

end ContinuousRectangleTilings


