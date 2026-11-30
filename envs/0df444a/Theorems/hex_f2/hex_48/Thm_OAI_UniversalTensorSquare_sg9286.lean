-- Prove2me | Theorems.hex_f2.hex_48.Thm_OAI_UniversalTensorSquare_sg9286
-- name    : OAI.UniversalTensorSquare.sg9286
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T22:53:07.8643+00:00
-- url     : https://prove2.me/theorems/f2482fa7-6c2a-420a-b5cb-0df34b5f1b04
-- title:
--   OAI.UniversalTensorSquare.sg9286: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg9286` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes21.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes21.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg9286 : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,5,5,2,2,2]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree43_251All`, `OAI.UniversalTensorSquare.degreeTree43_479All`, `OAI.UniversalTensorSquare.degreeTree43_542All`, `OAI.UniversalTensorSquare.degreeTree43_546All`, `OAI.UniversalTensorSquare.sg26844`, `OAI.UniversalTensorSquare.sg29830`, `OAI.UniversalTensorSquare.sg29839`, `OAI.UniversalTensorSquare.sg29840` and `OAI.UniversalTensorSquare.sg29841` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes21.lean (declaration OAI.UniversalTensorSquare.sg9286)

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

lemma sg9286 : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,5,5,2,2,2] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
