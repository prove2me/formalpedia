-- Prove2me | Theorems.hex_eb.hex_f3.Thm_OAI_UniversalTensorSquare_sg19743
-- name    : OAI.UniversalTensorSquare.sg19743
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-17T09:12:31.275199+00:00
-- url     : https://prove2.me/theorems/ebf30f93-34ac-420d-b1dd-01b2b2a2c4f9
-- title:
--   OAI.UniversalTensorSquare.sg19743: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg19743` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes48.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes48.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg19743 : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [8,8,6,6,3]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.sg33872`, `OAI.UniversalTensorSquare.sg33873`, `OAI.UniversalTensorSquare.sg33875`, `OAI.UniversalTensorSquare.sg33876`, `OAI.UniversalTensorSquare.sg33878` and `OAI.UniversalTensorSquare.sg33880` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes48.lean (declaration OAI.UniversalTensorSquare.sg19743)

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

lemma sg19743 : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [8,8,6,6,3] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
