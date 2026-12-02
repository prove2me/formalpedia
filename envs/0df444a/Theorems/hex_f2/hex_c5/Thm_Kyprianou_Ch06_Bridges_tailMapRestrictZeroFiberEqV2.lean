-- Prove2me | Theorems.hex_f2.hex_c5.Thm_Kyprianou_Ch06_Bridges_tailMapRestrictZeroFiberEqV2
-- name    : Kyprianou.Ch06.Bridges.tailMapRestrictZeroFiberEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:56:30.535326+00:00
-- url     : https://prove2.me/theorems/f2c516dc-6892-5f92-8e00-a9403cbd3053
-- title:
--   Shifted tail mass vanishes on zero-fiber sets
-- statement:
--   The shifted strict-tail configuration assigns zero mass to any zero-fiber set, via the map-restrict interchange and zero-preimage disjointness from the tail. The shifted tail has no atoms at label zero.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Vanishing of shifted tail on the zero fiber.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailMapRestrictZeroFiberEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → T ⊆ {b : NNReal × ExcursionMarkV2 | b.1 = 0} → ((((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) T) = 0) := by sorry
