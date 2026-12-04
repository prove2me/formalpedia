-- Prove2me | Theorems.hex_f4.hex_b9.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_start_coordinates
-- name    : Formalism.FourierDecayAlt.P.CutSE.radial_start_coordinates
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:08:47.298311+00:00
-- url     : https://prove2.me/theorems/f4b97845-8681-5c95-86a2-7602f2558a9e
-- title:
--   Cut SE: radial start coordinates
-- statement:
--   The Cut SE construction uses the radial start coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDStartCoord.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDStartCoord.lean#L11-L29

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Definitions.hex_5a.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDStartCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.radial_start_coordinates : RDStartCoord := by sorry
