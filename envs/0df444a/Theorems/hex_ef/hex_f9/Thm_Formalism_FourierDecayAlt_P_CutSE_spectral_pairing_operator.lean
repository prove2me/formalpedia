-- Prove2me | Theorems.hex_ef.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_pairing_operator
-- name    : Formalism.FourierDecayAlt.P.CutSE.spectral_pairing_operator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:54:58.122036+00:00
-- url     : https://prove2.me/theorems/eff91a6a-70d8-5b29-b948-5566c6648cf0
-- title:
--   Cut SE: spectral pairing operator
-- statement:
--   The Cut SE construction uses the spectral pairing operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPOp.lean#L87-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPOp.lean#L87-L118

import Definitions.hex_d5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPJFMem
import Definitions.hex_50.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsTheta
import Definitions.hex_60.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjComm
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_f4.hex_3c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLJCommC
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_f1.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutSE.spectral_pairing_operator : RDSPOp := by sorry
