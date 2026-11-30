-- Prove2me | Theorems.hex_f5.hex_f9.Thm_Formalism_FourierDecayAlt_P_domination_text_of_systems
-- name    : Formalism.FourierDecayAlt.P.domination_text_of_systems
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T11:31:56.20284+00:00
-- url     : https://prove2.me/theorems/f5f99986-ae37-4b72-a84e-0ae937a85412
-- title:
--   P: domination text of systems
-- statement:
--   The P construction uses the domination text of systems property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RecursionWithDensities.lean#L1146-L1146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RecursionWithDensities.lean#L1146-L1146

import Definitions.hex_cf.hex_bf.Def_Formalism_HermitianCurvature_StatementTC
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_7e.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequalitySplitBySize
import Definitions.hex_2f.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AntidiagMulDiagonal
import Definitions.hex_cd.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RecursionWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open RecursionWithDensities

theorem Formalism.FourierDecayAlt.P.domination_text_of_systems : Formalism.FourierDecayAlt.TC.DomTextOfSystems := by sorry
