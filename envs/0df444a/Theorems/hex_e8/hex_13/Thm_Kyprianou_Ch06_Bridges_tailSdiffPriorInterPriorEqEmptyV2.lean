-- Prove2me | Theorems.hex_e8.hex_13.Thm_Kyprianou_Ch06_Bridges_tailSdiffPriorInterPriorEqEmptyV2
-- name    : Kyprianou.Ch06.Bridges.tailSdiffPriorInterPriorEqEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:55:41.55115+00:00
-- url     : https://prove2.me/theorems/e813665e-8e74-54ab-8659-9486457dda5c
-- title:
--   Tail-minus-prior meets prior trivially
-- statement:
--   Tail minus prior is disjoint from prior, for Theorem 6.15 part 1 recombination.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Combines LINKED sdiff stability with tail-prior emptiness.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailSdiffPriorInterPriorEqEmptyV2
    (s : NNReal) :
    (({a : NNReal × ExcursionMarkV2 | s < a.1} \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = ∅) := by sorry
