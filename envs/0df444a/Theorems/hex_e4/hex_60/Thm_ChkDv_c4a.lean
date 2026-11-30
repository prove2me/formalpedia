-- Prove2me | Theorems.hex_e4.hex_60.Thm_ChkDv_c4a
-- name    : ChkDv.c4a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:18:06.937925+00:00
-- url     : https://prove2.me/theorems/e4603d68-7b51-46f8-a101-cd585c510ab2
-- title:
--   Chk Dv: c4a
-- statement:
--   The Chk Dv construction uses the c4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L53-L54

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_c2.hex_f1.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_DvConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ChkDv
open Formalism.BasicNotions

theorem ChkDv.c4a : PI.Dv.Conclusion4a → Formalism.MainNotions.PrimeDegreeVariant.Conclusion4a := by sorry
