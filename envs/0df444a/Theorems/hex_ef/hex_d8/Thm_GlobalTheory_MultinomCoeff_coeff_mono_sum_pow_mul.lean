-- Prove2me | Theorems.hex_ef.hex_d8.Thm_GlobalTheory_MultinomCoeff_coeff_mono_sum_pow_mul
-- name    : GlobalTheory.MultinomCoeff.coeff_mono_sum_pow_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:07:50.461537+00:00
-- url     : https://prove2.me/theorems/efd819b6-81b3-5982-8c73-65cb266baf9a
-- title:
--   Multinom Coeff: coeff mono sum pow mul
-- statement:
--   The Multinom Coeff construction uses the coeff mono sum pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSumPowMulFactorial.lean#L65-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSumPowMulFactorial.lean#L65-L85

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_69.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.MultinomCoeff

theorem GlobalTheory.MultinomCoeff.coeff_mono_sum_pow_mul {σ : Type} [DecidableEq σ] (C R : Finset σ) (k : ℕ) (ω : MvPolynomial σ ℝ) :
    coeff (mono R) ((∑ s ∈ C, X s) ^ k * ω)
      = (k.factorial : ℝ) * ∑ U ∈ (R ∩ C).powersetCard k, coeff (mono (R \ U)) ω := by sorry
