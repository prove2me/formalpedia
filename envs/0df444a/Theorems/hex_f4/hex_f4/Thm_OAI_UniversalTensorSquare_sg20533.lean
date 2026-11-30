-- Prove2me | Theorems.hex_f4.hex_f4.Thm_OAI_UniversalTensorSquare_sg20533
-- name    : OAI.UniversalTensorSquare.sg20533
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T21:52:11.556018+00:00
-- url     : https://prove2.me/theorems/f4f45891-7e61-41b8-b539-9997f183d4ce
-- title:
--   OAI.UniversalTensorSquare.sg20533: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg20533` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes49.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes49.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg20533 : RowSquare [9,7,3,2,2,1,1,1,1,1,1,1,1] [5,4,4,4,4,4,1,1,1,1,1,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree62_127All`, `OAI.UniversalTensorSquare.degreeTree62_2All`, `OAI.UniversalTensorSquare.degreeTree62_62All`, `OAI.UniversalTensorSquare.degreeTree62_73All`, `OAI.UniversalTensorSquare.degreeTree62_8All`, `OAI.UniversalTensorSquare.sg32719`, `OAI.UniversalTensorSquare.sg32723`, `OAI.UniversalTensorSquare.sg32745`, `OAI.UniversalTensorSquare.sg32813`, `OAI.UniversalTensorSquare.sg32874`, `OAI.UniversalTensorSquare.sg32948`, `OAI.UniversalTensorSquare.sg33086`, `OAI.UniversalTensorSquare.sg33588`, `OAI.UniversalTensorSquare.sg33603`, `OAI.UniversalTensorSquare.sg33613` and `OAI.UniversalTensorSquare.sg36355` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes49.lean (declaration OAI.UniversalTensorSquare.sg20533)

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

lemma sg20533 : RowSquare [9,7,3,2,2,1,1,1,1,1,1,1,1] [5,4,4,4,4,4,1,1,1,1,1,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
