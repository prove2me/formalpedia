-- Prove2me | Theorems.hex_e5.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_model_adjoint_identity_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.model_adjoint_identity_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:02.807662+00:00
-- url     : https://prove2.me/theorems/e5a10336-7a6f-5149-966c-7de28ea1ecb0
-- title:
--   SA: model adjoint identity holds
-- statement:
--   The SA construction uses the model adjoint identity holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L339-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L339-L391

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.model_adjoint_identity_holds : SAModelAdj := by sorry
