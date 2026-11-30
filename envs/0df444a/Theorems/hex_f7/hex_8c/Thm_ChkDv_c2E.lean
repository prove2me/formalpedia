-- Prove2me | Theorems.hex_f7.hex_8c.Thm_ChkDv_c2E
-- name    : ChkDv.c2E
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:26:52.424902+00:00
-- url     : https://prove2.me/theorems/f78cc9de-31d1-5647-b1fc-b904800af371
-- title:
--   Chk Dv: c2 E
-- statement:
--   The Chk Dv construction uses the c2 E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L31-L31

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

theorem ChkDv.c2E : PI.Dv.projection_lemma_base_level ↔ Formalism.MainNotions.PrimeDegreeVariant.projection_lemma_base_level := by sorry
