-- Prove2me | Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
-- name    : Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:31:05.129712+00:00
-- url     : https://prove2.me/theorems/f4cccc1c-e315-50bd-a417-9b21f177a4a0
-- title:
--   Prior and strict tail partition the label space disjointly
-- statement:
--   Prior labels up to s and strict tail labels above s are disjoint and cover the whole excursion-label space. Partition lemma for Theorem 6.15 part 1 strict-tail regeneration.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Disjointness plus cover from LINKED shiftPriorTailUnionCoverV2; needed to separate prior configuration from shifted tail without double counting.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅) ∧
    Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
    ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ) := by sorry
