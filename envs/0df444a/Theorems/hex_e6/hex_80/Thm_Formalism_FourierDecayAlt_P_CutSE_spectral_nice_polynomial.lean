-- Prove2me | Theorems.hex_e6.hex_80.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_nice_polynomial
-- name    : Formalism.FourierDecayAlt.P.CutSE.spectral_nice_polynomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:41:52.886484+00:00
-- url     : https://prove2.me/theorems/e680b3f1-97b6-531a-becc-ee316f181827
-- title:
--   Cut SE: spectral nice polynomial
-- statement:
--   The Cut SE construction uses the spectral nice polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSNicePoly.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSNicePoly.lean#L10-L34

import Definitions.hex_e1.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpRGrp
import Definitions.hex_cc.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPolyProp
import Definitions.hex_56.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSNicePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.spectral_nice_polynomial : RDSNicePoly := by sorry
