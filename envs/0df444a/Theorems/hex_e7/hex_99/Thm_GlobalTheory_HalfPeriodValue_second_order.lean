-- Prove2me | Theorems.hex_e7.hex_99.Thm_GlobalTheory_HalfPeriodValue_second_order
-- name    : GlobalTheory.HalfPeriodValue.second_order
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:05:11.834492+00:00
-- url     : https://prove2.me/theorems/e7999bd0-20ef-4833-8b7f-2bb95f1cdb5e
-- title:
--   Half Period Value: second order
-- statement:
--   The Half Period Value construction uses the second order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddThetaHalfPeriodValueIsIntegral.lean#L14-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddThetaHalfPeriodValueIsIntegral.lean#L14-L37

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_90.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionaryStatement
import Definitions.hex_a6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniquenessStatement
import Definitions.hex_eb.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaHalfPeriodValueIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Topology
open Filter
open GlobalTheory GlobalTheory.HalfPeriodValue

theorem GlobalTheory.HalfPeriodValue.second_order {f f' a s b : ℂ → ℂ} {c : ℂ} (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (f' z) z)
    (hf' : HasDerivAt f' c 0) (h0 : f 0 = 0) (h0' : f' 0 = 0) (ha : Differentiable ℂ a)
    (hs : Differentiable ℂ s) (hb : Differentiable ℂ b) (hs0 : s 0 = 0) (hs1 : deriv s 0 = 1)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), f z * a z = s z ^ 2 * b z) : c * a 0 = 2 * b 0 := by sorry
