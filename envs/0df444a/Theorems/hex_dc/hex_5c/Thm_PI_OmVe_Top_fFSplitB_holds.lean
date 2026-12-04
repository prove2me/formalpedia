-- Prove2me | Theorems.hex_dc.hex_5c.Thm_PI_OmVe_Top_fFSplitB_holds
-- name    : PI.OmVe.Top.fFSplitB_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:07:10.448626+00:00
-- url     : https://prove2.me/theorems/dc5ce71d-c4f1-56d4-b136-69531f800eaa
-- title:
--   Top: f FSplit B holds
-- statement:
--   The Top construction uses the f FSplit B holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/FFInertBHolds.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/FFInertBHolds.lean#L9-L9

import Mathlib
import Definitions.hex_ab.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFInertBHoldsAlt
import Definitions.hex_ad.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFSplitBHolds
import Definitions.hex_59.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFInertBHolds
import Theorems.hex_9d.hex_84.Thm_PI_OmVe_fFSplitB_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.OmVe PI.OmVe.Top

theorem PI.OmVe.Top.fFSplitB_holds : PI.OmVd.FFSplitB := by sorry
