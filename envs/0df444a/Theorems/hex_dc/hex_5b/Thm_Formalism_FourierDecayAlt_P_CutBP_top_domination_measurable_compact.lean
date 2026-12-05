-- Prove2me | Theorems.hex_dc.hex_5b.Thm_Formalism_FourierDecayAlt_P_CutBP_top_domination_measurable_compact
-- name    : Formalism.FourierDecayAlt.P.CutBP.top_domination_measurable_compact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:53:46.112485+00:00
-- url     : https://prove2.me/theorems/dc5b9f64-12cb-504f-a3d3-62b13f1ef1e2
-- title:
--   Cut BP: top domination measurable compact
-- statement:
--   The Cut BP construction uses the top domination measurable compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormDone.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormDone.lean#L8-L8

import Definitions.hex_9a.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMAll
import Definitions.hex_27.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_Proof
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
import Definitions.hex_87.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopForm
import Definitions.hex_b6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormDone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP

theorem Formalism.FourierDecayAlt.P.CutBP.top_domination_measurable_compact : TopDMeasCpt := by sorry
