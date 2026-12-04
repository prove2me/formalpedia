-- Prove2me | Theorems.hex_e9.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_action_locality
-- name    : Formalism.FourierDecayAlt.P.CutSE.spectral_action_locality
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:22:44.306307+00:00
-- url     : https://prove2.me/theorems/e9bd3821-f599-5082-aff2-98190b0d0b0f
-- title:
--   Cut SE: spectral action locality
-- statement:
--   The Cut SE construction uses the spectral action locality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSALoc.lean#L44-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSALoc.lean#L44-L80

import Definitions.hex_97.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpA
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_f3.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSALoc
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
open Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.CutSE.spectral_action_locality : RDSALoc := by sorry
