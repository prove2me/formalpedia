-- Prove2me | Theorems.hex_ea.hex_18.Thm_Kyprianou_Ch06_Bridges_priorTailJointMeasurableSurvivalV2
-- name    : Kyprianou.Ch06.Bridges.priorTailJointMeasurableSurvivalV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T17:50:47.696615+00:00
-- url     : https://prove2.me/theorems/ea181941-951c-5220-b13a-b73e55db977e
-- title:
--   Joint prior-tail measurability with survival event
-- statement:
--   For fixed local-time level s, the survival event {s < life} is measurable, prior restriction and shifted-tail maps are measurable in the configuration, and their joint pairing is measurable. Combines the proved prior restrict, tail shifted-restrict and survival measurability helpers as one reusable step for Theorem 6.15 part 1 strict-tail regeneration.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small measurability combination step: survivalEventMeasurableV2 plus priorRestrictMapMeasurableV2 and tailShiftedRestrictMapMeasurableV2 composed with the configuration. The probabilistic factorisation and strong-Markov stopping argument remain in the parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_29.hex_0d.Thm_Kyprianou_Ch06_Bridges_priorRestrictMapMeasurableV2
import Theorems.hex_e9.hex_d7.Thm_Kyprianou_Ch06_Bridges_tailShiftedRestrictMapMeasurableV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch06_Bridges_survivalEventMeasurableV2
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailJointMeasurableSurvivalV2
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (config : Omega → Measure (NNReal × Kyprianou.Ch06.ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) :
    MeasurableSet {w : Omega | (s : WithTop NNReal) < life w} ∧
    Measurable (fun w : Omega => (config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}) ∧
    Measurable (fun w : Omega => ((config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2))) ∧
    Measurable (fun w : Omega => ((config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s},
      ((config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2)))) := by sorry
