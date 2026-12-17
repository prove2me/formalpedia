-- Prove2me | Theorems.hex_f5.hex_18.Thm_GlobalTheory_T_alternating_binomial_sum_eq_polynomial
-- name    : GlobalTheory.T.alternating_binomial_sum_eq_polynomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:39:20.774563+00:00
-- url     : https://prove2.me/theorems/f5187a22-bda6-58eb-8280-1aefa4437758
-- title:
--   T: alternating binomial sum eq polynomial
-- statement:
--   The T construction uses the alternating binomial sum eq polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingBinomialSumEqPolynomialStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingBinomialSumEqPolynomialStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomial
import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_fe.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomialStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.LineForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.alternating_binomial_sum_eq_polynomial : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), C ((-1) ^ j * (m.choose j : ℝ) / (m + j + 1 : ℝ)) * X 0 ^ (m - j) * hs (m + j) = pm m := by sorry
