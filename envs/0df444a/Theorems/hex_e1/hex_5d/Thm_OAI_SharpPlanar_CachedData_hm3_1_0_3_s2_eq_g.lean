-- Prove2me | Theorems.hex_e1.hex_5d.Thm_OAI_SharpPlanar_CachedData_hm3_1_0_3_s2_eq_g
-- name    : OAI.SharpPlanar.CachedData.hm3_1_0_3.s2_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T23:29:21.141675+00:00
-- url     : https://prove2.me/theorems/e15df9d4-a731-4b39-9839-b46d6df482e2
-- title:
--   OAI.SharpPlanar.CachedData.hm3_1_0_3.s2_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.hm3_1_0_3.s2_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/HighMoments3_0.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighMoments3_0.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData.hm3_1_0_3`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma s2_eq_g (i : Fin 16) : chunk 2 i = s2 i
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.hm3_1_0_3.s2` (definitions bundle `OAIQ098G1225` of this split); `OAI.SharpPlanar.CachedData.hm3_1_0_3.chunk` (definitions bundle `OAIQ098G1239` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein3.N1_left.t1_contains_g` and `OAI.SharpPlanar.Bernstein3.N1_right.t1_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighMoments3_0.lean (declaration OAI.SharpPlanar.CachedData.hm3_1_0_3.s2_eq)

import Mathlib
import Definitions.hex_d1.hex_ec.Def_OAIQ098G1225
import Definitions.hex_2e.hex_2a.Def_OAIQ098G1239

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
namespace hm3_1_0_3
lemma s2_eq_g (i : Fin 16) : chunk 2 i = s2 i := by
  sorry
end hm3_1_0_3
end SharpPlanar.CachedData

end OAI
end
