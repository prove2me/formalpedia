-- Prove2me | Theorems.hex_eb.hex_35.Thm_OAI_SharpPlanar_IntegerAlpha_bTable_contains_g
-- name    : OAI.SharpPlanar.IntegerAlpha.bTable_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-07T23:00:56.785663+00:00
-- url     : https://prove2.me/theorems/eb354ea2-a878-4be8-8c68-0eb7189b66ef
-- title:
--   OAI.SharpPlanar.IntegerAlpha.bTable_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.IntegerAlpha.bTable_contains` of [lean/OAI/Analysis/PlanarPacking/BasisIntervals.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/BasisIntervals.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.IntegerAlpha`, with `open IntegerIntervals IntegerBasis`):
--
--   ```lean
--   lemma bTable_contains_g (n : Fin 12) (j : Fin 6) : (bTable n j).Contains (basisBeta n.val j.val)
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerAlpha.bTable` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.IntegerBasis.basisBeta` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.IntegerAlpha.bLookup_contains_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/BasisIntervals.lean (declaration OAI.SharpPlanar.IntegerAlpha.bTable_contains)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma bTable_contains_g (n : Fin 12) (j : Fin 6) : (bTable n j).Contains (basisBeta n.val j.val) := by
  sorry
end SharpPlanar.IntegerAlpha

end OAI
end
