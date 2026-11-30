-- Prove2me | Theorems.hex_ec.hex_37.Thm_qnRuleLeft
-- name    : qnRuleLeft
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:15:41.227677+00:00
-- url     : https://prove2.me/theorems/ec37b4b0-5772-55a2-a937-01d3eee599ae
-- title:
--   qn Rule Left: qn Rule Left
-- statement:
--   The qn Rule Left construction uses the qn Rule Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/QnRuleLeft.lean#L3-L3
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/QnRuleLeft.lean#L3-L3

import Definitions.hex_f2.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LeftPhaseRule_LeftMultiplicationRule
import Definitions.hex_1e.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnRuleLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem qnRuleLeft : Formalism.FourierDecayAlt.Q.RuleLeft := by sorry
