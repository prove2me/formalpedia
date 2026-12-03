-- Prove2me | Theorems.hex_fc.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx1_An_cL_Idir
-- name    : Formalism.FourierDecayAlt.P.MAx1.An.cL_Idir
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:54:06.642448+00:00
-- url     : https://prove2.me/theorems/fce0f206-6105-5a16-8a3b-efaf7ba75dbb
-- title:
--   An: c L Idir
-- statement:
--   The An construction uses the c L Idir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5886-L5893
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5886-L5893

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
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

theorem Formalism.FourierDecayAlt.P.MAx1.An.cL_Idir (v w : M.Var r) :
    cL w (Complex.I • dirE v) = (if (ofLex w).2 = 0 then Complex.I else -Complex.I) * dl v w := by sorry
