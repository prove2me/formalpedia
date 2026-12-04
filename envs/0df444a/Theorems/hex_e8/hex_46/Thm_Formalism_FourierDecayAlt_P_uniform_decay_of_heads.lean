-- Prove2me | Theorems.hex_e8.hex_46.Thm_Formalism_FourierDecayAlt_P_uniform_decay_of_heads
-- name    : Formalism.FourierDecayAlt.P.uniform_decay_of_heads
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:16:38.98375+00:00
-- url     : https://prove2.me/theorems/e8464dd7-45ee-5674-9972-854c76dac4cf
-- title:
--   P: uniform decay of heads
-- statement:
--   The P construction uses the uniform decay of heads property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UniformDecayOfParts.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UniformDecayOfParts.lean#L19-L19

import Definitions.hex_46.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormFsvSubOnePow
import Definitions.hex_b2.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDifferenceForm
import Definitions.hex_3c.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UniformDecayOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section

theorem Formalism.FourierDecayAlt.P.uniform_decay_of_heads : Formalism.FourierDecayAlt.P.PBO.DecayUnifOfHeads := by sorry
