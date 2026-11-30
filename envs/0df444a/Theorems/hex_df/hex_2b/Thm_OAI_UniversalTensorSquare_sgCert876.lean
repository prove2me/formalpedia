-- Prove2me | Theorems.hex_df.hex_2b.Thm_OAI_UniversalTensorSquare_sgCert876
-- name    : OAI.UniversalTensorSquare.sgCert876
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-18T10:31:43.89427+00:00
-- url     : https://prove2.me/theorems/df2b8e28-c528-4e1c-b2d4-5f683b94b1ce
-- title:
--   OAI.UniversalTensorSquare.sgCert876: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sgCert876` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupLeaves4.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupLeaves4.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sgCert876 : solveCompact 10 (.full [8,1,1]) (.full [3,3,3,1]) (.full [3,3,3,1])
--       (certificateEdges [3,3,3,1] [3,3,3,1] [8,1,1] (Equiv.refl (Fin 10)) sgB876 sgT876) sgFlag876 = 60
--   ```
--
--   **Definitions.** The statement is written with `OAI.Saxl.Columns.CompactDomains.full` (definitions bundle `OAIQ259US001` of this split); `OAI.UniversalTensorSquare.sgB876` and `OAI.UniversalTensorSquare.sgFlag876` (definitions bundle `OAIQ259US002` of this split); `OAI.UniversalTensorSquare.sgT876` (definitions bundle `OAIQ259US003` of this split); `OAI.Saxl.Columns.certificateEdges` and `OAI.Saxl.Columns.solveCompact` (definitions bundle `OAIQ259US006` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.sg40241`, `OAI.UniversalTensorSquare.sg40244`, `OAI.UniversalTensorSquare.sg40245`, `OAI.UniversalTensorSquare.sg40261`, `OAI.UniversalTensorSquare.sg40264`, `OAI.UniversalTensorSquare.sg40265` and `OAI.UniversalTensorSquare.sg876` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupLeaves4.lean (declaration OAI.UniversalTensorSquare.sgCert876)

import Mathlib
import Definitions.hex_3a.hex_91.Def_OAIQ259US002
import Definitions.hex_39.hex_f4.Def_OAIQ259US003
import Definitions.hex_b3.hex_02.Def_OAIQ259US006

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

lemma sgCert876 : solveCompact 10 (.full [8,1,1]) (.full [3,3,3,1]) (.full [3,3,3,1])
    (certificateEdges [3,3,3,1] [3,3,3,1] [8,1,1] (Equiv.refl (Fin 10)) sgB876 sgT876) sgFlag876 = 60 := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
