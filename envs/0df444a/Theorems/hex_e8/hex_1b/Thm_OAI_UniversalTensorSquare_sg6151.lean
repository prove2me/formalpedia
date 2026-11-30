-- Prove2me | Theorems.hex_e8.hex_1b.Thm_OAI_UniversalTensorSquare_sg6151
-- name    : OAI.UniversalTensorSquare.sg6151
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-17T22:52:06.275802+00:00
-- url     : https://prove2.me/theorems/e81b4ddb-dd2d-4eb1-9caa-2d76dae48940
-- title:
--   OAI.UniversalTensorSquare.sg6151: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg6151` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes14.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes14.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg6151 : RowSquare [5,4,3,2,1,1,1,1,1] [3,2,2,2,2,2,2,2,2]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree39_27All`, `OAI.UniversalTensorSquare.degreeTree39_45All`, `OAI.UniversalTensorSquare.sg21677`, `OAI.UniversalTensorSquare.sg21696`, `OAI.UniversalTensorSquare.sg21699`, `OAI.UniversalTensorSquare.sg21700`, `OAI.UniversalTensorSquare.sg21704`, `OAI.UniversalTensorSquare.sg21709`, `OAI.UniversalTensorSquare.sg21722`, `OAI.UniversalTensorSquare.sg21727`, `OAI.UniversalTensorSquare.sg21734`, `OAI.UniversalTensorSquare.sg21753`, `OAI.UniversalTensorSquare.sg22087`, `OAI.UniversalTensorSquare.sg22098`, `OAI.UniversalTensorSquare.sg22110`, `OAI.UniversalTensorSquare.sg22114`, `OAI.UniversalTensorSquare.sg22120`, `OAI.UniversalTensorSquare.sg22138`, `OAI.UniversalTensorSquare.sg22145`, `OAI.UniversalTensorSquare.sg22156`, `OAI.UniversalTensorSquare.sg22161`, `OAI.UniversalTensorSquare.sg22173`, `OAI.UniversalTensorSquare.sg22178` and `OAI.UniversalTensorSquare.sg22240` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes14.lean (declaration OAI.UniversalTensorSquare.sg6151)

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg6151 : RowSquare [5,4,3,2,1,1,1,1,1] [3,2,2,2,2,2,2,2,2] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
