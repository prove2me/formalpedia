-- Prove2me | Theorems.hex_ea.hex_10.Thm_OAI_SharpPlanar_CachedData_hm1_0_0_17_s4_eq_g
-- name    : OAI.SharpPlanar.CachedData.hm1_0_0_17.s4_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T23:52:44.530293+00:00
-- url     : https://prove2.me/theorems/ea103a61-e917-41a4-93dd-27994eb8ec3c
-- title:
--   OAI.SharpPlanar.CachedData.hm1_0_0_17.s4_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.hm1_0_0_17.s4_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/HighMoments1_2.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighMoments1_2.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData.hm1_0_0_17`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma s4_eq_g (i : Fin 16) : chunk 4 i = s4 i
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.hm1_0_0_17.s4` (definitions bundle `OAIQ098G924` of this split); `OAI.SharpPlanar.CachedData.hm1_0_0_17.chunk` (definitions bundle `OAIQ098G936` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.CachedData.hm1_0_0_17.sums_eq_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighMoments1_2.lean (declaration OAI.SharpPlanar.CachedData.hm1_0_0_17.s4_eq)

import Mathlib
import Definitions.hex_43.hex_9f.Def_OAIQ098G924
import Definitions.hex_47.hex_27.Def_OAIQ098G936

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
namespace hm1_0_0_17
lemma s4_eq_g (i : Fin 16) : chunk 4 i = s4 i := by
  sorry
end hm1_0_0_17
end SharpPlanar.CachedData

end OAI
end
