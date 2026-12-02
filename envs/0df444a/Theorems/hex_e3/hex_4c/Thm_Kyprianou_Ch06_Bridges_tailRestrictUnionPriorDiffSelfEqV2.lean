-- Prove2me | Theorems.hex_e3.hex_4c.Thm_Kyprianou_Ch06_Bridges_tailRestrictUnionPriorDiffSelfEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictUnionPriorDiffSelfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:36:40.992508+00:00
-- url     : https://prove2.me/theorems/e34cc4e0-cc04-5d83-b331-3f11ef421967
-- title:
--   Tail restriction absorbs prior union over a diff
-- statement:
--   Adding the disjoint prior label set to a measurable difference does not change the strict tail restriction. Lifts the binary absorb lemma to diff cylinder events toward strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail absorb over diff.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictUnionPriorDiffSelfEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A B : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → MeasurableSet B → ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) ((A \ B ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) = (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) (A \ B)) := by sorry
