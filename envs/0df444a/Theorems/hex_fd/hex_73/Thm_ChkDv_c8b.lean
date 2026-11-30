-- Prove2me | Theorems.hex_fd.hex_73.Thm_ChkDv_c8b
-- name    : ChkDv.c8b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:12:33.380296+00:00
-- url     : https://prove2.me/theorems/fd7396b1-3a31-5be8-a715-c9fdc0e17d0a
-- title:
--   Chk Dv: c8b
-- statement:
--   The Chk Dv construction uses the c8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L26-L29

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

theorem ChkDv.c8b : PI.Dv.SameFormAllLevels → Formalism.MainNotions.PrimeDegreeVariant.SameFormAllLevels := by sorry
