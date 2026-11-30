-- Prove2me | Theorems.hex_e7.hex_0d.Thm_OAI_UniversalTensorSquare_sg19620
-- name    : OAI.UniversalTensorSquare.sg19620
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-17T09:12:34.711719+00:00
-- url     : https://prove2.me/theorems/e70d694d-8fe4-4c47-8371-026cc802f8c3
-- title:
--   OAI.UniversalTensorSquare.sg19620: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg19620` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes47.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes47.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg19620 : RowSquare [8,6,3,3,2,2,1,1,1,1,1,1,1] [4,4,4,4,3,3,3,2,1,1,1,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree62_259All`, `OAI.UniversalTensorSquare.degreeTree62_273All`, `OAI.UniversalTensorSquare.degreeTree62_285All`, `OAI.UniversalTensorSquare.sg33868`, `OAI.UniversalTensorSquare.sg33908`, `OAI.UniversalTensorSquare.sg33953`, `OAI.UniversalTensorSquare.sg34348`, `OAI.UniversalTensorSquare.sg34435`, `OAI.UniversalTensorSquare.sg34518`, `OAI.UniversalTensorSquare.sg34527`, `OAI.UniversalTensorSquare.sg34573`, `OAI.UniversalTensorSquare.sg34589`, `OAI.UniversalTensorSquare.sg35016`, `OAI.UniversalTensorSquare.sg35055`, `OAI.UniversalTensorSquare.sg35081`, `OAI.UniversalTensorSquare.sg35180`, `OAI.UniversalTensorSquare.sg35201`, `OAI.UniversalTensorSquare.sg35206`, `OAI.UniversalTensorSquare.sg35226`, `OAI.UniversalTensorSquare.sg35242`, `OAI.UniversalTensorSquare.sg35316`, `OAI.UniversalTensorSquare.sg35321` and `OAI.UniversalTensorSquare.sg35428` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes47.lean (declaration OAI.UniversalTensorSquare.sg19620)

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

lemma sg19620 : RowSquare [8,6,3,3,2,2,1,1,1,1,1,1,1] [4,4,4,4,3,3,3,2,1,1,1,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
