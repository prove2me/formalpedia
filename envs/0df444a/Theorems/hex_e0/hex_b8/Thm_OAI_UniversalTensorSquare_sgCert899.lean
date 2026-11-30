-- Prove2me | Theorems.hex_e0.hex_b8.Thm_OAI_UniversalTensorSquare_sgCert899
-- name    : OAI.UniversalTensorSquare.sgCert899
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-18T10:40:24.427972+00:00
-- url     : https://prove2.me/theorems/e0b89180-f7b2-4c85-8390-9943a9151b6d
-- title:
--   OAI.UniversalTensorSquare.sgCert899: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sgCert899` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupLeaves4.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupLeaves4.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sgCert899 : solveCompact 10 (.full [4,4,2]) (.full [5,1,1,1,1,1]) (.full [5,1,1,1,1,1])
--       (certificateEdges [5,1,1,1,1,1] [5,1,1,1,1,1] [4,4,2] (Equiv.refl (Fin 10)) sgB899 sgT899) sgFlag899 = 36
--   ```
--
--   **Definitions.** The statement is written with `OAI.Saxl.Columns.CompactDomains.full` (definitions bundle `OAIQ259US001` of this split); `OAI.UniversalTensorSquare.sgB899` (definitions bundle `OAIQ259US002` of this split); `OAI.UniversalTensorSquare.sgFlag899` and `OAI.UniversalTensorSquare.sgT899` (definitions bundle `OAIQ259US003` of this split); `OAI.Saxl.Columns.certificateEdges` and `OAI.Saxl.Columns.solveCompact` (definitions bundle `OAIQ259US006` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.sg24690`, `OAI.UniversalTensorSquare.sg34290`, `OAI.UniversalTensorSquare.sg34293`, `OAI.UniversalTensorSquare.sg34311`, `OAI.UniversalTensorSquare.sg34314`, `OAI.UniversalTensorSquare.sg7355`, `OAI.UniversalTensorSquare.sg7358`, `OAI.UniversalTensorSquare.sg7359`, `OAI.UniversalTensorSquare.sg7580`, `OAI.UniversalTensorSquare.sg7587`, `OAI.UniversalTensorSquare.sg7590`, `OAI.UniversalTensorSquare.sg7591`, `OAI.UniversalTensorSquare.sg7657`, `OAI.UniversalTensorSquare.sg7658` and `OAI.UniversalTensorSquare.sg899` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupLeaves4.lean (declaration OAI.UniversalTensorSquare.sgCert899)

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

lemma sgCert899 : solveCompact 10 (.full [4,4,2]) (.full [5,1,1,1,1,1]) (.full [5,1,1,1,1,1])
    (certificateEdges [5,1,1,1,1,1] [5,1,1,1,1,1] [4,4,2] (Equiv.refl (Fin 10)) sgB899 sgT899) sgFlag899 = 36 := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
