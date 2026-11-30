-- Prove2me | Theorems.hex_f9.hex_13.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_four_normInt
-- name    : Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.four_normInt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:59.818934+00:00
-- url     : https://prove2.me/theorems/f913201f-4a0c-5dbf-8ff1-322447d0fab6
-- title:
--   Orthogonal Gauss Model Norm Lemmas: four norm Int
-- statement:
--   The Orthogonal Gauss Model Norm Lemmas construction uses the four norm Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/NormLeOneOfQuad.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/NormLeOneOfQuad.lean#L71-L77

import Definitions.hex_1f.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_GoodModelAll
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg shortW)
open Formalism.L2.Th1.D (normInt)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas

theorem Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.four_normInt {dK : ℕ} (hmod : dK % 4 = 3) (m : ℤ) :
    4 * normInt dK m 1 = (2 * m + 1) ^ 2 + (dK : ℤ) := by sorry
