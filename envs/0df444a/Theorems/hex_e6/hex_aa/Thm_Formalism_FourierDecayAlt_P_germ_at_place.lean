-- Prove2me | Theorems.hex_e6.hex_aa.Thm_Formalism_FourierDecayAlt_P_germ_at_place
-- name    : Formalism.FourierDecayAlt.P.germ_at_place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:11.345148+00:00
-- url     : https://prove2.me/theorems/e6aa8c1f-57ff-5a8c-a5ab-40be40a3d540
-- title:
--   P: germ at place
-- statement:
--   The P construction uses the germ at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermRateLowerBound.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermRateLowerBound.lean#L11-L12

import Definitions.hex_ec.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceAtApply
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
import Definitions.hex_a2.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCongrRight
import Definitions.hex_a9.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceIntegralCutoff
import Definitions.hex_10.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceGermPoints
import Definitions.hex_7a.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceOrbitalBlock
import Definitions.hex_c3.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.germ_at_place : FormNormSumIdentities.GermPlace := by sorry
