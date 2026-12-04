-- Prove2me | Theorems.hex_f2.hex_9e.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_finrank_UT_lt
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.finrank_UT_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:13:56.390644+00:00
-- url     : https://prove2.me/theorems/f29e9f9a-2ae1-5133-93a7-f499a9303c4d
-- title:
--   Form Norm Sum Identities: finrank UT lt
-- statement:
--   The Form Norm Sum Identities construction uses the finrank UT lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceGermPoints.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceGermPoints.lean#L26-L37

import Definitions.hex_73.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_YGSlice
import Definitions.hex_71.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableBlockIntegrand
import Definitions.hex_7a.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceOrbitalBlock
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_10.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceGermPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.G MeasureTheory
noncomputable section

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.finrank_UT_lt (m : ℕ) (a : ℝ) (ha : ((m : ℝ) + 1) * ((m : ℝ) + 4) < a) :
    (Module.finrank ℝ (UT (m + 1 + 1) → ℂ) : ℝ) < a := by sorry
