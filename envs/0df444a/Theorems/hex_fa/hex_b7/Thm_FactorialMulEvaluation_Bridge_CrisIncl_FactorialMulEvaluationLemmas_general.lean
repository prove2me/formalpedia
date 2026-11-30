-- Prove2me | Theorems.hex_fa.hex_b7.Thm_FactorialMulEvaluation_Bridge_CrisIncl_FactorialMulEvaluationLemmas_general
-- name    : FactorialMulEvaluation.Bridge.CrisIncl.FactorialMulEvaluationLemmas.general
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:14:46.390321+00:00
-- url     : https://prove2.me/theorems/fab7ef4d-6e73-4a43-b86d-1ce585f4a3ed
-- title:
--   Factorial Mul Evaluation Lemmas: general
-- statement:
--   The Factorial Mul Evaluation Lemmas construction uses the general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/FactorialMulTruncLog.lean#L73-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/FactorialMulTruncLog.lean#L73-L85

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FactorialMulEvaluation
open FactorialMulEvaluation.Bridge FactorialMulEvaluation.Bridge.CrisIncl FactorialMulEvaluation.Bridge.CrisIncl.FactorialMulEvaluationLemmas
open Reformulated.AutPerF

theorem FactorialMulEvaluation.Bridge.CrisIncl.FactorialMulEvaluationLemmas.general {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
    [IsAdicComplete (Ideal.span {(p : R)}) R] (u : Ainf p R)
    (hu : BdRPlus.theta p R (algebraMap (Ainf p R) (BdRPlus p R) u) = 1) (n : ℕ) :
    ((n.factorial : ℕ) : AinfInv p R ⧸ AinfInv.kerTheta p R ^ n) *
      BdRPlus.eval p R n (BdRPlus.log (algebraMap (Ainf p R) (BdRPlus p R) u) hu) =
    Ideal.Quotient.mk _ (∑ k ∈ Finset.range n, (-1) ^ k * ((n.factorial / (k + 1) : ℕ) : AinfInv p R) *
      (algebraMap (Ainf p R) (AinfInv p R) (u - 1)) ^ (k + 1)) := by sorry
