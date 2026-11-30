-- Prove2me | Theorems.hex_dd.hex_88.Thm_UpperTheory_Esk_UnipotentTruncatedIntegral_out_diag
-- name    : UpperTheory.Esk.UnipotentTruncatedIntegral.out_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:13:13.326492+00:00
-- url     : https://prove2.me/theorems/dd887f51-900a-50d0-9a93-ee51e285a31d
-- title:
--   Unipotent Truncated Integral: out diag
-- statement:
--   The Unipotent Truncated Integral construction uses the out diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L42-L47

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_58.hex_1a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTruncatedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentTruncatedIntegral
open UpperTheory.Esk

theorem UpperTheory.Esk.UnipotentTruncatedIntegral.out_diag {F : Type} [Field F] (γ : GL (Fin 2) F) (h01 : γ 0 1 = 0) (h10 : γ 1 0 = 0) :
    ((γ : PG F).out) 0 1 = 0 ∧ ((γ : PG F).out) 1 0 = 0 := by sorry
