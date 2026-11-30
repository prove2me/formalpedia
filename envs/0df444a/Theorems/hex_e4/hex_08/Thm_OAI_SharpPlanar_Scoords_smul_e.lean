-- Prove2me | Theorems.hex_e4.hex_08.Thm_OAI_SharpPlanar_Scoords_smul_e
-- name    : OAI.SharpPlanar.Scoords_smul_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-04T05:48:34.675042+00:00
-- url     : https://prove2.me/theorems/e4086fc8-6422-4ba5-9e8d-cac276f7e459
-- title:
--   OAI.SharpPlanar.Scoords_smul_e: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.Scoords_smul` of [lean/OAI/Analysis/PlanarPacking/Cardinal.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Cardinal.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar`, with `open scoped BigOperators ComplexConjugate ENNReal`, `open MeasureTheory`):
--
--   ```lean
--   lemma Scoords_smul_e (r : ℝ) (x : X) (ni : Node × Bool) :
--       Scoords (r • x) ni = r * Scoords x ni
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.Node` (definitions bundle `OAIQ098E000` of this split); `OAI.SharpPlanar.Scoords` and `OAI.SharpPlanar.X` (definitions bundle `OAIQ098E001` of this split).
--
--   **Used by.** The definitions bundle `OAIQ098E003` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Cardinal.lean (declaration OAI.SharpPlanar.Scoords_smul)

import Mathlib
import Definitions.hex_9d.hex_f0.Def_OAIQ098E001

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace SharpPlanar

lemma Scoords_smul_e (r : ℝ) (x : X) (ni : Node × Bool) :
    Scoords (r • x) ni = r * Scoords x ni := by
  sorry

end SharpPlanar

end OAI
end
