-- Prove2me | Theorems.hex_ff.hex_72.Thm_OAI_UniversalTensorSquare_sg2371
-- name    : OAI.UniversalTensorSquare.sg2371
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T01:22:21.649278+00:00
-- url     : https://prove2.me/theorems/ff72bfb2-2b8d-4111-aa05-8212387fe188
-- title:
--   OAI.UniversalTensorSquare.sg2371: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg2371` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes4.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes4.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg2371 : RowSquare [8,2,1,1,1] [3,3,2,1,1,1,1,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree62_402All`, `OAI.UniversalTensorSquare.degreeTree62_430All`, `OAI.UniversalTensorSquare.degreeTree62_532All`, `OAI.UniversalTensorSquare.degreeTree62_550All`, `OAI.UniversalTensorSquare.degreeTree62_585All`, `OAI.UniversalTensorSquare.degreeTree62_597All`, `OAI.UniversalTensorSquare.degreeTree62_599All`, `OAI.UniversalTensorSquare.degreeTree62_637All`, `OAI.UniversalTensorSquare.degreeTree62_657All`, `OAI.UniversalTensorSquare.degreeTree62_662All`, `OAI.UniversalTensorSquare.degreeTree62_702All`, `OAI.UniversalTensorSquare.sg17428`, `OAI.UniversalTensorSquare.sg19161`, `OAI.UniversalTensorSquare.sg19169`, `OAI.UniversalTensorSquare.sg34135`, `OAI.UniversalTensorSquare.sg35753`, `OAI.UniversalTensorSquare.sg36643`, `OAI.UniversalTensorSquare.sg36645`, `OAI.UniversalTensorSquare.sg36719`, `OAI.UniversalTensorSquare.sg36746`, `OAI.UniversalTensorSquare.sg37797`, `OAI.UniversalTensorSquare.sg37813`, `OAI.UniversalTensorSquare.sg37815`, `OAI.UniversalTensorSquare.sg37835`, `OAI.UniversalTensorSquare.sg38012`, `OAI.UniversalTensorSquare.sg38111`, `OAI.UniversalTensorSquare.sg40434` and `OAI.UniversalTensorSquare.sg42720` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes4.lean (declaration OAI.UniversalTensorSquare.sg2371)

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

lemma sg2371 : RowSquare [8,2,1,1,1] [3,3,2,1,1,1,1,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
