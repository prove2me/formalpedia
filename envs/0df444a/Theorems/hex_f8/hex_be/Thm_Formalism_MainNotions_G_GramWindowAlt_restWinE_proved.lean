-- Prove2me | Theorems.hex_f8.hex_be.Thm_Formalism_MainNotions_G_GramWindowAlt_restWinE_proved
-- name    : Formalism.MainNotions.G.GramWindowAlt.restWinE_proved
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T13:11:48.021362+00:00
-- url     : https://prove2.me/theorems/f8be72d5-0329-5132-afb2-d61ff269ebd0
-- title:
--   Gram Window Alt: rest Win E proved
-- statement:
--   The Gram Window Alt construction uses the rest Win E proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow.lean#L12-L22

import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
import Definitions.hex_fa.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_WinLvl
import Definitions.hex_4b.hex_ed.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LatMin
import Definitions.hex_7c.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiagRank
import Definitions.hex_10.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks

theorem Formalism.MainNotions.G.GramWindowAlt.restWinE_proved (D : Formalism.BasicNotions.D7) : RestWinE D := by sorry
