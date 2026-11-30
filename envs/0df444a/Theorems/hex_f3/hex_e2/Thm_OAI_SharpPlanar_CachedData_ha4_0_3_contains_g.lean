-- Prove2me | Theorems.hex_f3.hex_e2.Thm_OAI_SharpPlanar_CachedData_ha4_0_3_contains_g
-- name    : OAI.SharpPlanar.CachedData.ha4_0_3_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T00:14:59.437871+00:00
-- url     : https://prove2.me/theorems/f3e2b2d3-c50f-42b4-99ad-c753d3c2d61d
-- title:
--   OAI.SharpPlanar.CachedData.ha4_0_3_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.ha4_0_3_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders4.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders4.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid Numerical`):
--
--   ```lean
--   lemma ha4_0_3_contains_g (j : Fin 7) : (ha4_0_3 j).Contains (fullFactor false 4 3 ((j.val:ℝ)/6))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.fullFactor` (definitions bundle `OAIQ098G1680` of this split); `OAI.SharpPlanar.CachedData.ha4_0_3` (definitions bundle `OAIQ098G390` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.CachedData.hm4_0_0_4.atomContains_g`, `OAI.SharpPlanar.CachedData.hm4_0_0_5.atomContains_g`, `OAI.SharpPlanar.CachedData.hm4_0_0_6.atomContains_g`, `OAI.SharpPlanar.CachedData.hm4_0_0_7.atomContains_g`, `OAI.SharpPlanar.CachedData.hm4_0_0_8.atomContains_g`, `OAI.SharpPlanar.CachedData.hm4_1_0_4.atomContains_g`, `OAI.SharpPlanar.CachedData.hm4_1_0_5.atomContains_g`, `OAI.SharpPlanar.CachedData.hm4_1_0_6.atomContains_g`, `OAI.SharpPlanar.CachedData.hm4_1_0_7.atomContains_g` and `OAI.SharpPlanar.CachedData.hm4_1_0_8.atomContains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders4.lean (declaration OAI.SharpPlanar.CachedData.ha4_0_3_contains)

import Mathlib
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_72.hex_07.Def_OAIQ098G390
import Definitions.hex_1f.hex_6a.Def_OAIQ098G1680

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical
lemma ha4_0_3_contains_g (j : Fin 7) : (ha4_0_3 j).Contains (fullFactor false 4 3 ((j.val:ℝ)/6)) := by
  sorry
end SharpPlanar.CachedData

end OAI
end
