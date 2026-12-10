-- Prove2me | Theorems.hex_e5.hex_a7.Thm_GlobalTheory_T_step_total_of_products
-- name    : GlobalTheory.T.step_total_of_products
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:44:44.271752+00:00
-- url     : https://prove2.me/theorems/e5a7b294-6fb5-59d3-9b54-9fde88bdb488
-- title:
--   T: step total of products
-- statement:
--   The T construction uses the step total of products property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StepTotalOfProductsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StepTotalOfProductsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e2.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StepTotalOfProducts
import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_e9.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StepTotalOfProductsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.ThTot
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.step_total_of_products : ProdTh → ProdMeas → StepTotal := by sorry
