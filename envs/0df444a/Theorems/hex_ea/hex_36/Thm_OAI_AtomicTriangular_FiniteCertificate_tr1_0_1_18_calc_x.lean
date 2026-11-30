-- Prove2me | Theorems.hex_ea.hex_36.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_0_1_18_calc_x
-- name    : OAI.AtomicTriangular.FiniteCertificate.tr1_0_1_18_calc_x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T05:36:51.211158+00:00
-- url     : https://prove2.me/theorems/ea36328c-d489-4711-bb8c-fa8af6f13daa
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.tr1_0_1_18_calc_x: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_atomic`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.tr1_0_1_18_calc` of [lean/OAI/Analysis/Triangular/Taylor/TaylorRows10.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorRows10.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval`):
--
--   ```lean
--   lemma tr1_0_1_18_calc_x (r : Fin 8) : taylorRowBox 1 0 1 18 r = tr1_0_1_18 r
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Interval.RI` (definitions bundle `OAIQ257X000` of this split); `OAI.AtomicTriangular.FiniteCertificate.tr1_0_1_18` (definitions bundle `OAIQ257X013` of this split); `OAI.AtomicTriangular.FiniteCertificate.taylorRowBox` (definitions bundle `OAIQ257X023` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.FiniteCertificate.tr1_0_1_mem_x` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorRows10.lean (declaration OAI.AtomicTriangular.FiniteCertificate.tr1_0_1_18_calc)

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_0_1_18_calc_x (r : Fin 8) : taylorRowBox 1 0 1 18 r = tr1_0_1_18 r := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
