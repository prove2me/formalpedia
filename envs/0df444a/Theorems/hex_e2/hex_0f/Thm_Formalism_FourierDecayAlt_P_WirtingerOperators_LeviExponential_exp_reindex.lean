-- Prove2me | Theorems.hex_e2.hex_0f.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_exp_reindex
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.exp_reindex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:33:35.653313+00:00
-- url     : https://prove2.me/theorems/e20fbe3f-25fe-5792-bcc3-cba7e18cbad5
-- title:
--   Levi Exponential: exp reindex
-- statement:
--   The Levi Exponential construction uses the exp reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpFromBlocks.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpFromBlocks.lean#L20-L27

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
set_option backward.isDefEq.respectTransparency false

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.exp_reindex (e : m ≃ n) (M : Matrix m m ℂ) :
    NormedSpace.exp (Matrix.reindex e e M) = Matrix.reindex e e (NormedSpace.exp M) := by sorry
