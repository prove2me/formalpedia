-- Prove2me | Theorems.hex_e4.hex_10.Thm_OAI_PositiveEinsteinFour_HighestHessian_totalPlus_entry_1_3_1
-- name    : OAI.PositiveEinsteinFour.HighestHessian.totalPlus_entry_1_3_1
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-31T17:45:35.187464+00:00
-- url     : https://prove2.me/theorems/e4103d3b-2744-4de3-9c4a-f04c4bdfd27b
-- title:
--   OAI.PositiveEinsteinFour.HighestHessian.totalPlus_entry_1_3_1: intermediate lemma from OpenAI, Positively curved Einstein four-manifolds (result family 348)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.PositiveEinsteinFour.classification`, `OAI.PositiveEinsteinFour.classificationOn` and `OAI.PositiveEinsteinFour.orientedClassification`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Positively curved Einstein four-manifolds (result family 348)*, OpenAI Math Release, September 23, 2026, result family 348, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.PositiveEinsteinFour.HighestHessian.totalPlus_entry_1_3_1` of [lean/OAI/Geometry/EinsteinFour/HighestActionCoordinates.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Geometry/EinsteinFour/HighestActionCoordinates.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.PositiveEinsteinFour.HighestHessian`, with `open scoped BigOperators`, `open Bianchi TraceHessian`):
--
--   ```lean
--   theorem totalPlus_entry_1_3_1 (c : Fin 21 → ℝ) :
--       totalPlus 1 (highest c) 3 1 = highest (plusCoordinates 1 c) 3 1
--   ```
--
--   **Definitions.** The statement is written with `OAI.PositiveEinsteinFour.HighestHessian.highest` and `OAI.PositiveEinsteinFour.TraceHessian.Mat` (definitions bundle `OAIQ091C000` of this split); `OAI.PositiveEinsteinFour.HighestHessian.plusCoordinates` (definitions bundle `OAIQ091C004` of this split); `OAI.PositiveEinsteinFour.HighestHessian.totalPlus` (definitions bundle `OAIQ091C015` of this split).
--
--   **Used by.** The proof of `OAI.PositiveEinsteinFour.HighestHessian.totalPlus_highest` of this split imports it.
-- source:
--   OpenAI, Positively curved Einstein four-manifolds (result family 348), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 348; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Positively-curved-Einstein-four-manifolds-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Geometry/EinsteinFour/HighestActionCoordinates.lean (declaration OAI.PositiveEinsteinFour.HighestHessian.totalPlus_entry_1_3_1)

import Mathlib
import Definitions.hex_d8.hex_d0.Def_OAIQ091C015

section

attribute [-instance] _root_.OAI.PositiveEinsteinFour.Geometry.radialCubicMeasure_openPos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace PositiveEinsteinFour.HighestHessian

noncomputable section

open scoped BigOperators
open Bianchi TraceHessian

theorem totalPlus_entry_1_3_1 (c : Fin 21 → ℝ) :
    totalPlus 1 (highest c) 3 1 = highest (plusCoordinates 1 c) 3 1 := by
  sorry

end
end PositiveEinsteinFour.HighestHessian

end OAI
end
