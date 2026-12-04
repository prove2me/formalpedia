-- Prove2me | Theorems.hex_f5.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_model_place_of_regularity
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.model_place_of_regularity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:15:30.933482+00:00
-- url     : https://prove2.me/theorems/f507396a-cf29-5ed4-9595-f0bc4f64f060
-- title:
--   Smooth Transfer Regularity: model place of regularity
-- statement:
--   The Smooth Transfer Regularity construction uses the model place of regularity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TransferSmoothOfRegularity.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TransferSmoothOfRegularity.lean#L78-L79

import Definitions.hex_56.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSDistEigen
import Definitions.hex_0a.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGradedRegFFM
import Definitions.hex_ff.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSmoothOfRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.model_place_of_regularity (hR : GRegJ) (h3 : ModelPlaceBuilt3) : Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 := by sorry
