-- Prove2me | Theorems.hex_ea.hex_d1.Thm_Formalism_FG_notLawExample
-- name    : Formalism.FG.notLawExample
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:25:13.726525+00:00
-- url     : https://prove2.me/theorems/ead1cb8c-c5a2-497e-8a00-3a80f8530c08
-- title:
--   FG: not Law Example
-- statement:
--   The FG construction uses the not Law Example property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalGroupWitt/WeightInvariance.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalGroupWitt/WeightInvariance.lean#L16-L16

import Definitions.hex_2c.hex_48.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_AdditiveLawExample
import Definitions.hex_8a.hex_aa.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_GroupV
import Definitions.hex_3c.hex_07.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_FunctionalEquationHomVector
import Definitions.hex_58.hex_e7.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_CongrV
import Definitions.hex_32.hex_31.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_ShiftFE
import Definitions.hex_90.hex_e0.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_ShiftAsm
import Definitions.hex_65.hex_ad.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_HeightV
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_d6.hex_ee.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_GaussV
import Definitions.hex_86.hex_9b.Def_Formalism_FormalGroupWitt_WeightInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FG
universe u v w

theorem Formalism.FG.notLawExample : NotLawExample := by sorry
