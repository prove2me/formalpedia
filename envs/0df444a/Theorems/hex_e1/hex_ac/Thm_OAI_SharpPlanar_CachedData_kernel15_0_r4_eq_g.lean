-- Prove2me | Theorems.hex_e1.hex_ac.Thm_OAI_SharpPlanar_CachedData_kernel15_0_r4_eq_g
-- name    : OAI.SharpPlanar.CachedData.kernel15_0_r4_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T05:14:24.661943+00:00
-- url     : https://prove2.me/theorems/e1ac77cc-6f09-4319-bd84-f6414067940c
-- title:
--   OAI.SharpPlanar.CachedData.kernel15_0_r4_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.kernel15_0_r4_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues20.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues20.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma kernel15_0_r4_eq_g (i k : Fin 16) : kernel15_0Expr 4 i k = kernel15_0_r4 i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.kernel15_0_r4` (definitions bundle `OAIQ098G121` of this split); `OAI.SharpPlanar.CachedData.kernel15_0Expr` (definitions bundle `OAIQ098G302` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.CachedData.hk15_1_9_contains_g`, `OAI.SharpPlanar.CachedData.hm15_0_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_0_1_2.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_0_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_0_1_4.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_0_1_7.contains_g`, `OAI.SharpPlanar.CachedData.hm15_0_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_1_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_1_1_2.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_1_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_1_1_4.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_1_1_7.contains_g`, `OAI.SharpPlanar.Residual15.bound0_0_g`, `OAI.SharpPlanar.Residual15.bound0_1_g`, `OAI.SharpPlanar.Residual15.bound1_0_g` and `OAI.SharpPlanar.Residual15.bound1_1_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues20.lean (declaration OAI.SharpPlanar.CachedData.kernel15_0_r4_eq)

import Mathlib
import Definitions.hex_d2.hex_24.Def_OAIQ098G121
import Definitions.hex_32.hex_31.Def_OAIQ098G302

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma kernel15_0_r4_eq_g (i k : Fin 16) : kernel15_0Expr 4 i k = kernel15_0_r4 i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
