-- Prove2me | Theorems.hex_e9.hex_d7.Thm_Kyprianou_Ch06_Bridges_tailShiftedRestrictMapMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftedRestrictMapMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:13:01.713366+00:00
-- url     : https://prove2.me/theorems/e9d7913d-cf78-5b64-a2f8-529494a174eb
-- title:
--   Tail shifted restrict map is measurable
-- statement:
--   For fixed s, restricting to strict future labels r > s then shifting labels by s is measurable in the configuration. Composes restrict measurability with the proved tail shift map. Isolates tail-configuration measurability for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small measurability step composing restrict with proved shift map 38441337; prior/tail factorization and final assembly remain in parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftedRestrictMapMeasurableV2
    (s : NNReal) :
    Measurable (fun mu : Measure (NNReal × ExcursionMarkV2) => (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) := by sorry
