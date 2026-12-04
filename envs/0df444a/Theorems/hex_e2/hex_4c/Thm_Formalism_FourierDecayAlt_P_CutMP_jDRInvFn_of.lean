-- Prove2me | Theorems.hex_e2.hex_4c.Thm_Formalism_FourierDecayAlt_P_CutMP_jDRInvFn_of
-- name    : Formalism.FourierDecayAlt.P.CutMP.jDRInvFn_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:31:35.503848+00:00
-- url     : https://prove2.me/theorems/e24c38d2-a26e-5b2e-ad9b-08cf1f19fecc
-- title:
--   Cut MP: j DRInv Fn of
-- statement:
--   The Cut MP construction uses the j DRInv Fn of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvMain.lean#L173-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvMain.lean#L173-L201

import Definitions.hex_fb.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCov
import Definitions.hex_91.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B RInvCov
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.jDRInvFn_of (hA : RInvAlphaP) (hB : RInvBetaP) (hBL : RInvBetaLeftP) : JDRInvFn := by sorry
