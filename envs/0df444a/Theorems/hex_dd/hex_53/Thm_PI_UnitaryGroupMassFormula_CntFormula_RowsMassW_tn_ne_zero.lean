-- Prove2me | Theorems.hex_dd.hex_53.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_tn_ne_zero
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.tn_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:29:20.865059+00:00
-- url     : https://prove2.me/theorems/dd5335b5-a3d5-58d8-bdb0-4feadb97cbd8
-- title:
--   Rows Mass W: tn ne zero
-- statement:
--   The Rows Mass W construction uses the tn ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AnisotropicComplementDefinite.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AnisotropicComplementDefinite.lean#L14-L16

import Mathlib
import Definitions.hex_84.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ZMemPerp
import Definitions.hex_dc.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CardLeOfNonpos
import Definitions.hex_eb.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AnisotropicComplementDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.tn_ne_zero (D : D7) (u : D.what₂.Word) : (Tn u : D.host.E) ≠ 0 := by sorry
