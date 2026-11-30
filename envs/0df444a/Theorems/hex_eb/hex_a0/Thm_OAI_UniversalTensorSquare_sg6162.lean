-- Prove2me | Theorems.hex_eb.hex_a0.Thm_OAI_UniversalTensorSquare_sg6162
-- name    : OAI.UniversalTensorSquare.sg6162
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T22:24:26.858147+00:00
-- url     : https://prove2.me/theorems/eba0f146-bd64-408a-9515-1d3c581ed0e0
-- title:
--   OAI.UniversalTensorSquare.sg6162: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg6162` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes14.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes14.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg6162 : RowSquare [5,4,3,2,1,1,1,1,1] [4,3,3,3,3,3]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree39_25All`, `OAI.UniversalTensorSquare.degreeTree39_4All`, `OAI.UniversalTensorSquare.sg21689`, `OAI.UniversalTensorSquare.sg21716`, `OAI.UniversalTensorSquare.sg21742`, `OAI.UniversalTensorSquare.sg21766`, `OAI.UniversalTensorSquare.sg21768`, `OAI.UniversalTensorSquare.sg21796` and `OAI.UniversalTensorSquare.sg21823` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes14.lean (declaration OAI.UniversalTensorSquare.sg6162)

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

lemma sg6162 : RowSquare [5,4,3,2,1,1,1,1,1] [4,3,3,3,3,3] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
