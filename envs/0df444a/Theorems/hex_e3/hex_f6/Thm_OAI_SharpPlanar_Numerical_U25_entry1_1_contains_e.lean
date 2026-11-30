-- Prove2me | Theorems.hex_e3.hex_f6.Thm_OAI_SharpPlanar_Numerical_U25_entry1_1_contains_e
-- name    : OAI.SharpPlanar.Numerical.U25.entry1_1_contains_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-06T22:02:51.305545+00:00
-- url     : https://prove2.me/theorems/e3f67378-d842-4228-81d6-337ae400bc2e
-- title:
--   OAI.SharpPlanar.Numerical.U25.entry1_1_contains_e: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.Numerical.U25.entry1_1_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/WUCert25.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/WUCert25.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.Numerical.U25`, with `open IntegerIntervals IntegerBasis IntegerGrid CachedData`):
--
--   ```lean
--   lemma entry1_1_contains_e : entry1_1.Contains (umat 1 1)
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.RBox.Contains` (definitions bundle `OAIQ098E028` of this split); `OAI.SharpPlanar.Numerical.U25.entry1_1` (definitions bundle `OAIQ098E125` of this split); `OAI.SharpPlanar.Numerical.U25.umat` (definitions bundle `OAIQ098E126` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Numerical.U25.wuminus_column_e` and `OAI.SharpPlanar.Numerical.U25.wuplus_column_e` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/WUCert25.lean (declaration OAI.SharpPlanar.Numerical.U25.entry1_1_contains)

import Mathlib
import Definitions.hex_c1.hex_d5.Def_OAIQ098E126

section

attribute [-instance] _root_.OAI.SharpPlanar.IntegerIntervals.instDecidableSqNormCheck
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.Numerical.U25
open IntegerIntervals IntegerBasis IntegerGrid CachedData
lemma entry1_1_contains_e : entry1_1.Contains (umat 1 1) := by
  sorry
end SharpPlanar.Numerical.U25

end OAI
end
