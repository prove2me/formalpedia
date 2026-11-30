-- Prove2me | Theorems.hex_f3.hex_33.Thm_Formalism_MainNotions_S_Gauge_gaugeU_eq
-- name    : Formalism.MainNotions.S.Gauge.gaugeU_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:58:52.586057+00:00
-- url     : https://prove2.me/theorems/f333c0ee-9e2b-47cd-a8f0-e0b1f42f2780
-- title:
--   Gauge: gauge U eq
-- statement:
--   The Gauge construction uses the gauge U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L28-L29

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}

theorem Formalism.MainNotions.S.Gauge.gaugeU_eq {ε : Fin n → Bool} {c : ℝ} (h : Tendsto (ratioAt ε) (𝓝[>] (0 : ℝ)) (𝓝 c)) : gaugeU ε = c := by sorry
