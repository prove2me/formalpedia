-- Prove2me | Theorems.hex_f4.hex_69.Thm_PI_IwaMeasEx_PD_unwc_mul
-- name    : PI.IwaMeasEx.PD.unwc_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:43:57.85916+00:00
-- url     : https://prove2.me/theorems/f469b6a4-7d83-5778-bb96-5438785265a0
-- title:
--   PD: unwc mul
-- statement:
--   The PD construction uses the unwc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AntiLevWittJ.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AntiLevWittJ.lean#L48-L55

import Definitions.hex_ea.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MemLeviGLOf
import Definitions.hex_c8.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AntiLevWittJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.PD
open Matrix NumberField Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs Formalism.L2.S.S7.WittLeviSubgroups
open scoped TensorProduct
variable {I : AutInst} {J : ℕ} (Fr : WittFrame I J)

theorem PI.IwaMeasEx.PD.unwc_mul (A B : Matrix (WIdx J (nz I J)) (WIdx J (nz I J)) I.E) :
    unwc Fr A * unwc Fr B = unwc Fr (A * B) := by sorry
