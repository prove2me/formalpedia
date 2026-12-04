-- Prove2me | Theorems.hex_e9.hex_45.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_mul_w_apply
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.mul_w_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:49:34.823873+00:00
-- url     : https://prove2.me/theorems/e945b155-824a-5af8-ab9b-0a73eb7f1624
-- title:
--   Levi Exponential: mul w apply
-- statement:
--   The Levi Exponential construction uses the mul w apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockTwoApply.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockTwoApply.lean#L32-L38

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_3e.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwoApply
import Theorems.hex_07.hex_72.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_mul_w_apply
import Theorems.hex_ad.hex_92.Thm_Formalism_FourierDecayAlt_P_G4_mul_w_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.mul_w_apply {d : ℕ} {ι : Type*} [Fintype ι] (M : Matrix ι (Fin d) ℂ) (a : ι) (b : Fin d) :
    (M * G.wMat d) a b = M a b.rev := by sorry
