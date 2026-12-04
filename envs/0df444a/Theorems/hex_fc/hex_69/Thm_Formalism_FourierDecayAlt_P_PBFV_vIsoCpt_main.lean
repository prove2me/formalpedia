-- Prove2me | Theorems.hex_fc.hex_69.Thm_Formalism_FourierDecayAlt_P_PBFV_vIsoCpt_main
-- name    : Formalism.FourierDecayAlt.P.PBFV.vIsoCpt_main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:53:31.353808+00:00
-- url     : https://prove2.me/theorems/fc69161a-ab0c-5d42-b603-c97e8fd00e6a
-- title:
--   PBFV: v Iso Cpt main
-- statement:
--   The PBFV construction uses the v Iso Cpt main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VectorIsomorphismCompactSupport.lean#L12-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VectorIsomorphismCompactSupport.lean#L12-L111

import Definitions.hex_f0.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UInvZeroAt
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_06.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorIsomorphismCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBFV
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.PBFV.vIsoCpt_main : Formalism.FourierDecayAlt.KB.VIsoCpt := by sorry
