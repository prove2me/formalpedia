-- Prove2me | Theorems.hex_e3.hex_3a.Thm_LogOfPartial_Bridge_CrisIncl_LogOfPartialLemmas_eq_log
-- name    : LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas.eq_log
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:31:35.566555+00:00
-- url     : https://prove2.me/theorems/e33af53e-6e7f-4661-9a7e-f165bf082f34
-- title:
--   Log Of Partial Lemmas: eq log
-- statement:
--   The Log Of Partial Lemmas construction uses the eq log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/FactorialMulTruncLog.lean#L137-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/FactorialMulTruncLog.lean#L137-L149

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
open LogOfPartial
open LogOfPartial.Bridge LogOfPartial.Bridge.CrisIncl LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas
open Reformulated.AutPerF
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

theorem LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas.eq_log (u : Ainf p R) (hu : BdRPlus.theta p R (algebraMap (Ainf p R) (BdRPlus p R) u) = 1)
    (y : BdRPlus p R)
    (h : ∀ n : ℕ, ∃ c : AinfInv p R, ((n.factorial : ℕ) : AinfInv p R) * c =
      ∑ k ∈ Finset.range n, (-1) ^ k * ((n.factorial / (k + 1) : ℕ) : AinfInv p R) *
        (algebraMap (Ainf p R) (AinfInv p R) (u - 1)) ^ (k + 1) ∧
      BdRPlus.eval p R n y = Ideal.Quotient.mk _ c) :
    y = BdRPlus.log (algebraMap (Ainf p R) (BdRPlus p R) u) hu := by sorry
