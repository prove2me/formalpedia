-- Prove2me | Theorems.hex_ef.hex_9c.Thm_OAI_MUB6_Certificate_MixedTargetSemantics_originalReductionEval_e
-- name    : OAI.MUB6.Certificate.MixedTargetSemantics.originalReductionEval_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T05:48:21.236113+00:00
-- url     : https://prove2.me/theorems/ef9cc19b-f61e-4dfd-9c64-897d7ce02aec
-- title:
--   OAI.MUB6.Certificate.MixedTargetSemantics.originalReductionEval_e: intermediate lemma from OpenAI, The maximum number of mutually unbiased bases in dimension six
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MUB6.fourier_and_family_bound`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The maximum number of mutually unbiased bases in dimension six*, OpenAI Math Release, September 24, 2026, result family 266, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MUB6.Certificate.MixedTargetSemantics.originalReductionEval` of [lean/OAI/Analysis/MutuallyUnbiased/MixedTargets/ReductionFinal.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/MixedTargets/ReductionFinal.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MUB6.Certificate.MixedTargetSemantics`, with `open MixedSemantics`):
--
--   ```lean
--   theorem originalReductionEval_e (B : Fin 7 → Basis) (hB : IsMUBFamily B)
--       (hF : AllTransitionsFourierZero B) :
--       Integer.Combination.eval MixedData.targetRows (numericVector B) MixedData.rawCombination =
--         (37623398400 : ℝ) * Integer.Sparse.eval originalPolynomial (originalVector B)
--   ```
--
--   **Definitions.** The statement is written with `OAI.MUB6.AllTransitionsFourierZero` and `OAI.MUB6.Certificate.Integer.Sparse.eval` (definitions bundle `OAIQ106E000` of this split); `OAI.MUB6.Certificate.MixedData.rawCombination` (definitions bundle `OAIQ106E002` of this split); `OAI.MUB6.Certificate.Integer.Combination.eval` (definitions bundle `OAIQ106E051` of this split); `OAI.MUB6.Certificate.MixedData.targetRows` (definitions bundle `OAIQ106E078` of this split); `OAI.MUB6.Certificate.MixedSemantics.numericVector` (definitions bundle `OAIQ106E086` of this split); `OAI.MUB6.Certificate.MixedTargetSemantics.OriginalKey` (definitions bundle `OAIQ106E105` of this split); `OAI.MUB6.Certificate.MixedTargetSemantics.originalPolynomial` (definitions bundle `OAIQ106E135` of this split); `OAI.MUB6.Certificate.MixedTargetSemantics.originalVector` (definitions bundle `OAIQ106E137` of this split); `OAI.MUB6.Basis` and `OAI.MUB6.IsMUBFamily` (the published bundle `Def_MUBSix`).
--
--   **Used by.** The proof of `OAI.MUB6.family_size_le_five_e` of this split imports it.
-- source:
--   OpenAI, The maximum number of mutually unbiased bases in dimension six, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 266; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/MixedTargets/ReductionFinal.lean (declaration OAI.MUB6.Certificate.MixedTargetSemantics.originalReductionEval)

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_17.hex_08.Def_MUBSix
import Definitions.hex_f8.hex_e8.Def_OAIQ106E051
import Definitions.hex_84.hex_c6.Def_OAIQ106E078
import Definitions.hex_e0.hex_a7.Def_OAIQ106E135
import Definitions.hex_8b.hex_ba.Def_OAIQ106E137

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedTargetSemantics

open MixedSemantics

theorem originalReductionEval_e (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (hF : AllTransitionsFourierZero B) :
    Integer.Combination.eval MixedData.targetRows (numericVector B) MixedData.rawCombination =
      (37623398400 : ℝ) * Integer.Sparse.eval originalPolynomial (originalVector B) := by
  sorry

end MUB6.Certificate.MixedTargetSemantics

end OAI
end
