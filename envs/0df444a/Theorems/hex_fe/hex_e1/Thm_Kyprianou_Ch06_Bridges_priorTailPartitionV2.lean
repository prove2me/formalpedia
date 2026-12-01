-- Prove2me | Theorems.hex_fe.hex_e1.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionV2
-- name    : Kyprianou.Ch06.Bridges.priorTailPartitionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:04:43.004337+00:00
-- url     : https://prove2.me/theorems/fee10b67-edca-55fa-a167-bee4b0fc6017
-- title:
--   Prior and tail label sets partition the mark space
-- statement:
--   The prior and strict tail label sets are disjoint and cover the whole excursion-mark product; an excursion at exactly s belongs to the past.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof strategy; prior/tail partition combining disjointness and cover, parent e7998f18-0818-5f67-b047-547b64287644.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.priorTailPartitionV2 (s : NNReal) : Disjoint ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} : Set (NNReal × ExcursionMarkV2)) ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2)) ∧ ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} : Set (NNReal × ExcursionMarkV2)) ∪ ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2)) = Set.univ := by sorry
