-- Prove2me | Theorems.hex_e4.hex_62.Thm_OAI_UniversalTensorSquare_smallCert13_3
-- name    : OAI.UniversalTensorSquare.smallCert13_3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-18T17:39:32.55704+00:00
-- url     : https://prove2.me/theorems/e4623861-6a87-4114-a806-504f332a85d8
-- title:
--   OAI.UniversalTensorSquare.smallCert13_3: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.smallCert13_3` of [lean/OAI/RepresentationTheory/UniversalSquare/Finite/ChoiceCertificates13.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Finite/ChoiceCertificates13.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma smallCert13_3 : solveChoices smallChoices13_3 (.full [6,1,1,1,1,1,1,1]) (.full [4,4,3,2]) (.full [4,4,3,2])
--       (certificateEdges [4,4,3,2] [4,4,3,2] [6,1,1,1,1,1,1,1] (Equiv.refl (Fin 13)) smallB13_3 smallT13_3) smallFlag13_3 = -2
--   ```
--
--   **Definitions.** The statement is written with `OAI.Saxl.Columns.CompactDomains.full` (definitions bundle `OAIQ259US001` of this split); `OAI.UniversalTensorSquare.smallB13_3` (definitions bundle `OAIQ259US003` of this split); `OAI.UniversalTensorSquare.smallFlag13_3` and `OAI.UniversalTensorSquare.smallT13_3` (definitions bundle `OAIQ259US004` of this split); `OAI.Saxl.Columns.certificateEdges` and `OAI.Saxl.Columns.solveChoices` (definitions bundle `OAIQ259US006` of this split); `OAI.UniversalTensorSquare.smallChoices13_3` (definitions bundle `OAIQ259US015` of this split).
--
--   **Used by.** The proof of `OAI.UniversalTensorSquare.smallSupport13_3` of this split imports it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Finite/ChoiceCertificates13.lean (declaration OAI.UniversalTensorSquare.smallCert13_3)

import Mathlib
import Definitions.hex_39.hex_f4.Def_OAIQ259US003
import Definitions.hex_7d.hex_31.Def_OAIQ259US004
import Definitions.hex_b3.hex_02.Def_OAIQ259US006
import Definitions.hex_73.hex_b9.Def_OAIQ259US015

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

lemma smallCert13_3 : solveChoices smallChoices13_3 (.full [6,1,1,1,1,1,1,1]) (.full [4,4,3,2]) (.full [4,4,3,2])
    (certificateEdges [4,4,3,2] [4,4,3,2] [6,1,1,1,1,1,1,1] (Equiv.refl (Fin 13)) smallB13_3 smallT13_3) smallFlag13_3 = -2 := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
