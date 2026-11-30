-- Prove2me | Theorems.hex_e9.hex_b3.Thm_PI_TermsAtPtFiniteW_resFin_holds
-- name    : PI.TermsAtPtFiniteW.resFin_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:50:53.512355+00:00
-- url     : https://prove2.me/theorems/e9b3f262-aced-5ad4-b538-73a57431c5a7
-- title:
--   Terms At Pt Finite W: res Fin holds
-- statement:
--   The Terms At Pt Finite W construction uses the res Fin holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/ResFinAlt.lean#L11-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/ResFinAlt.lean#L11-L46

import Definitions.hex_d6.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ResFin
import Definitions.hex_dc.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ResFinAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW
open NumberField

theorem PI.TermsAtPtFiniteW.resFin_holds : ResFin := by sorry
