-- Prove2me | Theorems.hex_e5.hex_9b.Thm_configurationAgreementBeforeStrictCrossingV9
-- name    : configurationAgreementBeforeStrictCrossingV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T09:30:22.166397+00:00
-- url     : https://prove2.me/theorems/e59baf16-38b9-50f4-897b-2a6fa453b975
-- title:
--   Prior marked configuration ignores the size of the crossing jump
-- statement:
--   If two paths agree through a fixed chronological time, both clocks strictly cross a local-time cut at that time, and the clocks agree strictly before that time, the preterminal excursion configurations restricted through the cut coincide.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, prior configuration geometry

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Filter

theorem configurationAgreementBeforeStrictCrossingV9 {Ω : Type}
    (X Y : NNReal → Ω → ℝ) (L K : NNReal → Ω → NNReal)
    (w : Ω) (s t : NNReal)
    (hY : ∀ u ≤ t, Y u w = X u w)
    (hK : ∀ u < t, K u w = L u w)
    (hLcross : s < L t w) (hKcross : s < K t w) :
    (preterminalExcursionConfigurationV2 X L w).restrict
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} =
    (preterminalExcursionConfigurationV2 Y K w).restrict
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := by sorry
