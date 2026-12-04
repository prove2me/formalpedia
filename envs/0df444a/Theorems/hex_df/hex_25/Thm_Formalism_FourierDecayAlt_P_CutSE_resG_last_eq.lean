-- Prove2me | Theorems.hex_df.hex_25.Thm_Formalism_FourierDecayAlt_P_CutSE_resG_last_eq
-- name    : Formalism.FourierDecayAlt.P.CutSE.resG_last_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:20:00.83566+00:00
-- url     : https://prove2.me/theorems/df25476f-8897-51bf-bc79-7b6f5e70b51a
-- title:
--   Cut SE: res G last eq
-- statement:
--   The Cut SE construction uses the res G last eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSSection.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSSection.lean#L37-L43

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_5a.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDResRad
import Definitions.hex_74.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecFinal
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_8a.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutSE.resG_last_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (J : Mx k r → E) (c : Fin r → ℂ)
    (g : Mx k r) : resG k r (Fin.last r) J c g = secGauge k r c • J (wCell k r (Fin.last r) c * g) := by sorry
