-- Prove2me | Theorems.hex_a0.hex_eb.Thm_Bridges_InfiniteCubicMatchings_Ladder_ladder_properThreeEdgeColoring
-- name    : Bridges.InfiniteCubicMatchings.Ladder.ladder_properThreeEdgeColoring
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-10T23:22:55.236371+00:00
-- url     : https://prove2.me/theorems/a0eb95fb-a64c-405f-87b8-50843c89a39a
-- title:
--   The explicit proper 3-edge-colouring of the infinite ladder.
-- statement:
--   The explicit proper 3-edge-colouring of the infinite ladder.
--
--   ```lean
--   theorem Bridges.InfiniteCubicMatchings.Ladder.ladder_properThreeEdgeColoring: ProperThreeEdgeColoring ladder := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Bridges/InfiniteCubicMatchingsLadder.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Bridges/InfiniteCubicMatchingsLadder.lean#L97

-- Thm stub generated from Bridges/InfiniteCubicMatchingsLadder.lean
import Mathlib
import Definitions.hex_29.hex_9f.Def_Bridges_InfiniteCubicMatchings
import Definitions.hex_1a.hex_9c.Def_Bridges_InfiniteCubicMatchingsLadder
/-
# A concrete infinite cubic bridgeless graph satisfying all three conjectures

The doubly infinite ladder `L` on the vertex set `ℤ × Bool` (rungs `(n,b) — (n,¬b)` and rails
`(n,b) — (n+1,b)`) is an infinite, cubic, bridgeless graph.  We verify all of this formally
and exhibit an explicit proper 3-edge-colouring, which by
`ProperThreeEdgeColoring.bergeFulkerson` yields the Berge–Fulkerson property, hence also the
Fan–Raspaud and Máčajová–Škoviera properties.

This shows that the framework of `Bridges.InfiniteCubicMatchings` is not vacuous: it is
satisfied by a genuinely infinite cubic bridgeless graph.
-/

open Bridges.InfiniteCubicMatchings

open Ladder




/-! ## Three perfect matchings forming a proper 3-edge-colouring -/

theorem Bridges.InfiniteCubicMatchings.Ladder.ladder_properThreeEdgeColoring: ProperThreeEdgeColoring ladder := by sorry
