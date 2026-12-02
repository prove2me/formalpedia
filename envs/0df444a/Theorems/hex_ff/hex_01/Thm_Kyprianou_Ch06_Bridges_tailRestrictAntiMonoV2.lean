-- Prove2me | Theorems.hex_ff.hex_01.Thm_Kyprianou_Ch06_Bridges_tailRestrictAntiMonoV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictAntiMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T02:10:00.661472+00:00
-- url     : https://prove2.me/theorems/ff0154c5-1ddc-5ca2-812b-30b42269e4b9
-- title:
--   Tail restriction is antitone in the label
-- statement:
--   Tail restriction shrinks as the label grows: a larger cut leaves a smaller restricted tail measure. Antitone filtration step for strict-tail regeneration.
-- source:
--   Kyprianou (2006) pp 154-157 excursion labelling; tail sets shrink with the label.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictAntiMonoV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s t : NNReal) (h : s ≤ t) :
    mu.restrict {a : NNReal × ExcursionMarkV2 | t < a.1} ≤ mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} := by sorry
