-- Prove2me | Theorems.hex_f0.hex_98.Thm_PI_CntNotIntW_notIntAll_of_gen
-- name    : PI.CntNotIntW.notIntAll_of_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:42:25.495125+00:00
-- url     : https://prove2.me/theorems/f098c32c-a852-5a74-bffe-0256003fc212
-- title:
--   Cnt Not Int W: not Int All of gen
-- statement:
--   The Cnt Not Int W construction uses the not Int All of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/RingInverseMulEquiv.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/RingInverseMulEquiv.lean#L120-L121

import Mathlib
import Definitions.hex_75.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_Development
import Definitions.hex_34.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseMulEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.CntNotIntW.notIntAll_of_gen (hL : LocGen) (hG : IntG) : PI.CntLocalParts.NotIntAll := by sorry
