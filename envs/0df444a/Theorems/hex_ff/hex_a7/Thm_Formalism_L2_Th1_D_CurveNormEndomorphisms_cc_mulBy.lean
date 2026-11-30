-- Prove2me | Theorems.hex_ff.hex_a7.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_cc_mulBy
-- name    : Formalism.L2.Th1.D.CurveNormEndomorphisms.cc_mulBy
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:18:06.610986+00:00
-- url     : https://prove2.me/theorems/ffa7e7a6-0f89-4577-8057-d8ad9c7178be
-- title:
--   Curve Norm Endomorphisms: cc mul By
-- statement:
--   The Curve Norm Endomorphisms construction uses the cc mul By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SecondLogDerivativeUnique.lean#L252-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SecondLogDerivativeUnique.lean#L252-L259

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Theorems.hex_ad.hex_72.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_mulBy
import Theorems.hex_d6.hex_e4.Thm_Formalism_L2_Th1_C_USideA_cc_mulBy
import Theorems.hex_e2.hex_a9.Thm_Formalism_L2_Th1_C_USideB_cc_mulBy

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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.A (shortW logSer expSer wpReg xS xPlus)
open Formalism.L2.Th1.C (HasSecondLogDeriv wpShift IsEndoZ IsEndoCurve wTr)
open Formalism.L2.Th1.D.CurveNormEndomorphisms

theorem Formalism.L2.Th1.D.CurveNormEndomorphisms.cc_mulBy {K : Type} [Field K] [CharZero K] (g2 g3 α : K) :
    PowerSeries.constantCoeff
      (Formalism.L2.Th1.C.mulBy (logSer (shortW g2 g3)) (expSer (shortW g2 g3)) α) = 0 := by sorry
