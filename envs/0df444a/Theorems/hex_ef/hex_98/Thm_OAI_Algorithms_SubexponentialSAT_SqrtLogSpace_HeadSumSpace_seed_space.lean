-- Prove2me | Theorems.hex_ef.hex_98.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLogSpace_HeadSumSpace_seed_space
-- name    : OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HeadSumSpace.seed_space
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-30T01:18:00.665927+00:00
-- url     : https://prove2.me/theorems/ef98b7a8-7ace-4927-aaee-bd52a86b1706
-- title:
--   OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HeadSumSpace.seed_space: intermediate lemma from OpenAI, The Exponential Time Hypothesis is False
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.exact_count_and_sat`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The Exponential Time Hypothesis is False*, OpenAI Math Release, October 25, 2026, result family 378, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HeadSumSpace.seed_space` of [lean/OAI/Algorithms/SubexponentialSAT/SqrtLogSpace/HeadSumSpace.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Algorithms/SubexponentialSAT/SqrtLogSpace/HeadSumSpace.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HeadSumSpace`, with `open BitProgram StructuredCalls CounterPrograms CounterForPrograms`, `open HeadEvaluationProgram.StagedGate`):
--
--   ```lean
--   theorem seed_space {a b : HeadSumProgram.Data} {steps bound : ℕ}
--       (he : Eval HeadSumProgram.seed steps a b)
--       (hcursor : a.stacks 859 = []) (hfuel : a.stacks 860 = [])
--       (hscratch : a.stacks 861 = []) (htemp : a.stacks 31 = [])
--       (hframe : ∀ j, (a.stacks j).length ≤ bound)
--       (hbudget : 5 * (a.stacks 651).length + 5 ≤ bound) :
--       ∀ q z, q ≤ steps → Trace (compiled HeadSumProgram.seed 860 860) q
--         (a.withPC (some (compiled HeadSumProgram.seed 860 860).entry)) z →
--         ∀ j, (z.stacks j).length ≤ bound
--   ```
--
--   **Definitions.** The statement is written with `OAI.Algorithms.SubexponentialSAT.BitProgram.Cfg`, `OAI.Algorithms.SubexponentialSAT.BitProgram.Trace`, `OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled`, `OAI.Algorithms.SubexponentialSAT.StructuredCalls.size`, `OAI.Algorithms.SubexponentialSAT.BitProgram.Program`, `OAI.Algorithms.SubexponentialSAT.StructuredProgram.State` and `OAI.Algorithms.SubexponentialSAT.StructuredProgram.State.withPC` (definitions bundle `OAIQ081S000` of this split); `OAI.Algorithms.SubexponentialSAT.StructuredCalls.Eval` (definitions bundle `OAIQ081S023` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HeadSumProgram.Data` (definitions bundle `OAIQ081S115` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HeadSumProgram.seed` (definitions bundle `OAIQ081S151` of this split).
--
--   **Used by.** The proof of `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HeadSumSpace.scan_resources` of this split imports it.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False, OpenAI Math Release, October 25, 2026, https://github.com/openai/math (result family 378; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Algorithms/SubexponentialSAT/SqrtLogSpace/HeadSumSpace.lean (declaration OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HeadSumSpace.seed_space)

import Mathlib
import Definitions.hex_29.hex_49.Def_OAIQ081S151

section

attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLog.IrreducibleSearch.primeThree _root_.OAI.Algorithms.SubexponentialSAT.SqrtLog.RingCore.primeThree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HeadSumSpace

open BitProgram StructuredCalls CounterPrograms CounterForPrograms

open HeadEvaluationProgram.StagedGate

theorem seed_space {a b : HeadSumProgram.Data} {steps bound : ℕ}
    (he : Eval HeadSumProgram.seed steps a b)
    (hcursor : a.stacks 859 = []) (hfuel : a.stacks 860 = [])
    (hscratch : a.stacks 861 = []) (htemp : a.stacks 31 = [])
    (hframe : ∀ j, (a.stacks j).length ≤ bound)
    (hbudget : 5 * (a.stacks 651).length + 5 ≤ bound) :
    ∀ q z, q ≤ steps → Trace (compiled HeadSumProgram.seed 860 860) q
      (a.withPC (some (compiled HeadSumProgram.seed 860 860).entry)) z →
      ∀ j, (z.stacks j).length ≤ bound := by
  sorry

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HeadSumSpace
end
