-- Prove2me | Theorems.hex_ee.hex_5d.Thm_Formalism_FourierDecayAlt_P_PBO_pStdOfParts
-- name    : Formalism.FourierDecayAlt.P.PBO.pStdOfParts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:53:31.116149+00:00
-- url     : https://prove2.me/theorems/ee5da68f-86a6-5c51-831c-3dc2f93af07e
-- title:
--   PBO: p Std Of Parts
-- statement:
--   The PBO construction uses the p Std Of Parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StandardPairingOfParts.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StandardPairingOfParts.lean#L12-L19

import Definitions.hex_d8.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordCorrespondence
import Definitions.hex_aa.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousHsInner
import Definitions.hex_6e.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.FourierDecayAlt

theorem Formalism.FourierDecayAlt.P.PBO.pStdOfParts : PStdOfParts := by sorry
