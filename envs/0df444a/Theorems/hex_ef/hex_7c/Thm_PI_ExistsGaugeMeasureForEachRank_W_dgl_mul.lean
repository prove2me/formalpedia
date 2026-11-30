-- Prove2me | Theorems.hex_ef.hex_7c.Thm_PI_ExistsGaugeMeasureForEachRank_W_dgl_mul
-- name    : PI.ExistsGaugeMeasureForEachRank.W.dgl_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T08:09:49.390668+00:00
-- url     : https://prove2.me/theorems/ef7ca1e1-7400-4b40-8285-5b4dbae38815
-- title:
--   W: dgl mul
-- statement:
--   The W construction uses the dgl mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CircleGaugeAction/DglApplyOff.lean#L145-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CircleGaugeAction/DglApplyOff.lean#L145-L149

import Mathlib
import Definitions.hex_97.hex_76.Def_Formalism_PeriodIntegrals_ExistsGaugeMeasureForEachRank
import Definitions.hex_21.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CircleGaugeAction_DglApplyOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.ExistsGaugeMeasureForEachRank PI.ExistsGaugeMeasureForEachRank.W
variable {r : ℕ}

theorem PI.ExistsGaugeMeasureForEachRank.W.dgl_mul (u v : ℂ) : dgl r u * dgl r v = dgl r (u * v) := by sorry
