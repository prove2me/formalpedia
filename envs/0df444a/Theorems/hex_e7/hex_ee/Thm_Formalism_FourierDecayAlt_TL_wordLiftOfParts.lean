-- Prove2me | Theorems.hex_e7.hex_ee.Thm_Formalism_FourierDecayAlt_TL_wordLiftOfParts
-- name    : Formalism.FourierDecayAlt.TL.wordLiftOfParts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:05:57.172658+00:00
-- url     : https://prove2.me/theorems/e7ee6b38-5790-5356-bdc8-af3755f66826
-- title:
--   TL: word Lift Of Parts
-- statement:
--   The TL construction uses the word Lift Of Parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TLChoiceChk.lean#L8-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TLChoiceChk.lean#L8-L47

import Definitions.hex_b5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLPlanAsm
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Definitions.hex_8c.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLChoiceChk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr

theorem Formalism.FourierDecayAlt.TL.wordLiftOfParts : WordLiftOfParts := by sorry
