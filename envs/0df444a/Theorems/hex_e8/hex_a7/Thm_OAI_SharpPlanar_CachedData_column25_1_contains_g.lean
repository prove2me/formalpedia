-- Prove2me | Theorems.hex_e8.hex_a7.Thm_OAI_SharpPlanar_CachedData_column25_1_contains_g
-- name    : OAI.SharpPlanar.CachedData.column25_1_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T08:19:47.499116+00:00
-- url     : https://prove2.me/theorems/e8a775a4-234f-4cbe-9e1f-46830e119ba2
-- title:
--   OAI.SharpPlanar.CachedData.column25_1_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.column25_1_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/Columns30.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Columns30.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma column25_1_contains_g (j : Fin 6) (i k : Fin 16) :
--       (column25_1 j i k).Contains ((fejerWeight (16*i.val+k.val):ℂ)*basisFunction true 25 j.val (quadraturePoint j.val (16*i.val+k.val)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.fejerWeight`, `OAI.SharpPlanar.IntegerBasis.basisFunction` and `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.CachedData.column25_1` (definitions bundle `OAIQ098G132` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.CachedData.cm25_1_1_1.contains_g`, `OAI.SharpPlanar.CachedData.cm25_3_1_1.contains_g`, `OAI.SharpPlanar.CachedData.cm25_4_1_1.contains_g`, `OAI.SharpPlanar.Numerical.U25.entry0_1_contains_g`, `OAI.SharpPlanar.Numerical.U25.entry3_1_contains_g`, `OAI.SharpPlanar.Numerical.U25.entry4_1_contains_g` and `OAI.SharpPlanar.Numerical.U25.entry5_1_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Columns30.lean (declaration OAI.SharpPlanar.CachedData.column25_1_contains)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_d5.hex_12.Def_OAIQ098G132

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma column25_1_contains_g (j : Fin 6) (i k : Fin 16) :
    (column25_1 j i k).Contains ((fejerWeight (16*i.val+k.val):ℂ)*basisFunction true 25 j.val (quadraturePoint j.val (16*i.val+k.val))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end
