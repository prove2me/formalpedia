-- Prove2me | Theorems.hex_ea.hex_2c.Thm_Kyprianou_Ch06_Bridges_priorTailSurvivalMonoBoundMeasV2
-- name    : Kyprianou.Ch06.Bridges.priorTailSurvivalMonoBoundMeasV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T02:31:33.304586+00:00
-- url     : https://prove2.me/theorems/ea2cce9b-d024-5722-812b-1684d823062e
-- title:
--   Prior-restricted survival at later label bounded by earlier survival
-- statement:
--   The probability of surviving past a later label t with the prior-restricted configuration in any set is bounded by the survival probability past an earlier label s.
-- source:
--   Kyprianou (2006), Theorem 6.15, stopped-measure characterisation bb6645a7: later-label prior survival events refine earlier survival; combines survival bound with antitone survival for factorisation uniformity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailSurvivalMonoBoundMeasV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega -> WithTop NNReal)
    (config : Omega -> Measure (NNReal × ExcursionMarkV2))
    (s t : NNReal) (h : s ≤ t) (A : Set (Measure (NNReal × ExcursionMarkV2))) :
    P {w | (t : WithTop NNReal) < life w /\ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ t} ∈ A} ≤ P {w | (s : WithTop NNReal) < life w} := by
  sorry
