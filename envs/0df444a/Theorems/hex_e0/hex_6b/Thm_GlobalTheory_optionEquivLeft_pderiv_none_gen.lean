-- Prove2me | Theorems.hex_e0.hex_6b.Thm_GlobalTheory_optionEquivLeft_pderiv_none_gen
-- name    : GlobalTheory.optionEquivLeft_pderiv_none_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:04.30594+00:00
-- url     : https://prove2.me/theorems/e06bd05b-cf7f-5797-972f-04d0ae49a732
-- title:
--   Global Theory: option Equiv Left pderiv none gen
-- statement:
--   The Global Theory construction uses the option Equiv Left pderiv none gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OptionEquivLeftPderivNoneCoeff.lean#L6-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OptionEquivLeftPderivNoneCoeff.lean#L6-L15

import Mathlib
import Definitions.hex_a4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OptionEquivLeftPderivNoneCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory

theorem GlobalTheory.optionEquivLeft_pderiv_none_gen {τ : Type} [DecidableEq τ]
    (p : MvPolynomial (Option τ) ℂ) :
    optionEquivLeft ℂ τ (pderiv none p) = Polynomial.derivative (optionEquivLeft ℂ τ p) := by sorry
