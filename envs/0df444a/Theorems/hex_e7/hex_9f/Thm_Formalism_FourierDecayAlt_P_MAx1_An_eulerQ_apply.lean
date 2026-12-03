-- Prove2me | Theorems.hex_e7.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_An_eulerQ_apply
-- name    : Formalism.FourierDecayAlt.P.MAx1.An.eulerQ_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:12:17.975903+00:00
-- url     : https://prove2.me/theorems/e79f4a0a-dfc2-5aeb-9b18-bb49d769857b
-- title:
--   An: euler Q apply
-- statement:
--   The An construction uses the euler Q apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5964-L5965
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5964-L5965

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.MAx1.An.eulerQ_apply (v : M.Var r) (f : SmQ r TT) (q : Qp r TT) :
    ((eulerQ v f : SmQ r TT) : Qp r TT → ℂ) q = coordE v q.1 * wirt v (ext (f : Qp r TT → ℂ)) q.1 := by sorry
