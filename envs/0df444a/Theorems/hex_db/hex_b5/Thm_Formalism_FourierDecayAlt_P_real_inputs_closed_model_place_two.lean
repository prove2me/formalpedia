-- Prove2me | Theorems.hex_db.hex_b5.Thm_Formalism_FourierDecayAlt_P_real_inputs_closed_model_place_two
-- name    : Formalism.FourierDecayAlt.P.real_inputs_closed_model_place_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:37:17.023237+00:00
-- url     : https://prove2.me/theorems/dbb5db5c-f23c-442b-a740-872e6f4e9370
-- title:
--   P: real inputs closed model place two
-- statement:
--   The P construction uses the real inputs closed model place two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBJoint.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBJoint.lean#L111-L112

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_da.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalisationScaledIdealMemIff
import Definitions.hex_d7.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField MeasureTheory Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt

theorem Formalism.FourierDecayAlt.P.real_inputs_closed_model_place_two : KB.RealInputsClosedAdmissibleSettings := by sorry
