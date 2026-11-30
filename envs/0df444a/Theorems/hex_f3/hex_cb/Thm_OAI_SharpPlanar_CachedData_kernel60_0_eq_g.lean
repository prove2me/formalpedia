-- Prove2me | Theorems.hex_f3.hex_cb.Thm_OAI_SharpPlanar_CachedData_kernel60_0_eq_g
-- name    : OAI.SharpPlanar.CachedData.kernel60_0_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T03:03:44.389191+00:00
-- url     : https://prove2.me/theorems/f3cbe2c0-a4c3-443d-8c8c-ef02d1380655
-- title:
--   OAI.SharpPlanar.CachedData.kernel60_0_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.kernel60_0_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues60.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues60.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma kernel60_0_eq_g (j : Fin 6) (i k : Fin 16) : kernel60_0Expr j i k = kernel60_0 j i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.kernel60_0` (definitions bundle `OAIQ098G1433` of this split); `OAI.SharpPlanar.CachedData.kernel60_0Expr` (definitions bundle `OAIQ098G1434` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Residual60.bound0_0_g` and `OAI.SharpPlanar.Residual60.bound1_1_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues60.lean (declaration OAI.SharpPlanar.CachedData.kernel60_0_eq)

import Mathlib
import Definitions.hex_5d.hex_c3.Def_OAIQ098G1433
import Definitions.hex_4b.hex_4e.Def_OAIQ098G1434

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma kernel60_0_eq_g (j : Fin 6) (i k : Fin 16) : kernel60_0Expr j i k = kernel60_0 j i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
