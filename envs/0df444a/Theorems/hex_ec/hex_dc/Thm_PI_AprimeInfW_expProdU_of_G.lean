-- Prove2me | Theorems.hex_ec.hex_dc.Thm_PI_AprimeInfW_expProdU_of_G
-- name    : PI.AprimeInfW.expProdU_of_G
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:15.067898+00:00
-- url     : https://prove2.me/theorems/ecdc5d53-396c-575f-8032-03a0e9676f75
-- title:
--   Aprime Inf W: exp Prod U of G
-- statement:
--   The Aprime Inf W construction uses the exp Prod U of G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ExpTop.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ExpTop.lean#L7-L7

import Mathlib
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Definitions.hex_3d.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfW

theorem PI.AprimeInfW.expProdU_of_G (h : CayDensG) : ExpProdU := by sorry
