-- Prove2me | Theorems.hex_e2.hex_58.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_determinant_local
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.determinant_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:53:02.422451+00:00
-- url     : https://prove2.me/theorems/e258163e-5614-5df0-b398-c485223bebda
-- title:
--   R6: determinant local
-- statement:
--   The R6 construction uses the determinant local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DeterminantLocal.lean#L10-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DeterminantLocal.lean#L10-L184

import Mathlib
import Definitions.hex_fa.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CountLeOfIntegral
import Definitions.hex_dd.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DeterminantLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.determinant_local : DetLocal := by sorry
