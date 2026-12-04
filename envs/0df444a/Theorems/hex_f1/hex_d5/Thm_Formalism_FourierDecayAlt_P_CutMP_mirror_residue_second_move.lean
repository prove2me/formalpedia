-- Prove2me | Theorems.hex_f1.hex_d5.Thm_Formalism_FourierDecayAlt_P_CutMP_mirror_residue_second_move
-- name    : Formalism.FourierDecayAlt.P.CutMP.mirror_residue_second_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:28:37.414245+00:00
-- url     : https://prove2.me/theorems/f1d55b2c-453a-5f3e-853b-b462d3818210
-- title:
--   Cut MP: mirror residue second move
-- statement:
--   The Cut MP construction uses the mirror residue second move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRvStepB.lean#L243-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRvStepB.lean#L243-L318

import Definitions.hex_0c.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRvStepBRules
import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_4c.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRvStepB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBN.MC Formalism.FourierDecayAlt.P.CutMP.StepB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.mirror_residue_second_move : JDRvStepB := by sorry
