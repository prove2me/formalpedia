-- Prove2me | Theorems.hex_e1.hex_79.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_rho_projection_existence
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.rho_projection_existence
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:58:01.763411+00:00
-- url     : https://prove2.me/theorems/e179ff5d-4a09-5f97-8dcf-bc34411ff3bf
-- title:
--   JA: rho projection existence
-- statement:
--   The JA construction uses the rho projection existence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoExists.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoExists.lean#L10-L12

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_92.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoAssembly
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Definitions.hex_32.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCapSmooth
import Definitions.hex_c3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoEigOrth
import Definitions.hex_aa.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoLagrange
import Definitions.hex_e8.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.rho_projection_existence : PRho.PRhoExists := by sorry
