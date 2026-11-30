-- Prove2me | Theorems.hex_e5.hex_56.Thm_OAI_AtomicTriangular_FiniteCertificate_periodExpC_calc_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.periodExpC_calc_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T11:42:27.269205+00:00
-- url     : https://prove2.me/theorems/e5561533-7491-4cf9-8e49-c0af646a761d
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.periodExpC_calc_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.periodExpC_calc` of [lean/OAI/Analysis/Triangular/Envelope/EnvelopeSums.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Envelope/EnvelopeSums.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval`):
--
--   ```lean
--   lemma periodExpC_calc_eu (j : Fin 31) : (CI.ofReal ((envelopePhase10 j).re.mul (RI.point 36))).exp.re=periodExpC j
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Interval.RI`, `OAI.AtomicTriangular.Interval.CI.exp`, `OAI.AtomicTriangular.Interval.CI.ofReal`, `OAI.AtomicTriangular.Interval.CI`, `OAI.AtomicTriangular.Interval.RI.mul` and `OAI.AtomicTriangular.Interval.RI.point` (definitions bundle `OAIQ334E000` of this split); `OAI.AtomicTriangular.FiniteCertificate.envelopePhase10` and `OAI.AtomicTriangular.FiniteCertificate.periodExpC` (definitions bundle `OAIQ334E005` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.Construction.tail_finite_column_bound_eu` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Envelope/EnvelopeSums.lean (declaration OAI.AtomicTriangular.FiniteCertificate.periodExpC_calc)

import Mathlib
import Definitions.hex_7e.hex_ea.Def_OAIQ334E005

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
lemma periodExpC_calc_eu (j : Fin 31) : (CI.ofReal ((envelopePhase10 j).re.mul (RI.point 36))).exp.re=periodExpC j := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
