-- Prove2me | Theorems.hex_fe.hex_b8.Thm_Formalism_FourierDecayAlt_TL_base_parameters_ok
-- name    : Formalism.FourierDecayAlt.TL.base_parameters_ok
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:28:12.726236+00:00
-- url     : https://prove2.me/theorems/feb8f32f-4030-5577-adb0-587cce6ab48c
-- title:
--   TL: base parameters ok
-- statement:
--   The TL construction uses the base parameters ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TLPlanAsm.lean#L139-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TLPlanAsm.lean#L139-L160

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_b5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLPlanAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Finset MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.TL.base_parameters_ok : P0.OK := by sorry
