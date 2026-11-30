-- Prove2me | Theorems.hex_de.hex_61.Thm_OAI_AtomicTriangular_FiniteCertificate_envelopeExpB16_calc_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.envelopeExpB16_calc_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T11:38:50.826197+00:00
-- url     : https://prove2.me/theorems/de615620-d457-4ed6-9e11-e09c063a8dbd
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.envelopeExpB16_calc_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.envelopeExpB16_calc` of [lean/OAI/Analysis/Triangular/Envelope/EnvelopePsiB.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Envelope/EnvelopePsiB.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma envelopeExpB16_calc_eu (j : Fin 31) : (CI.ofReal (((envelopePhase01 j).re.neg).neg.mul (RI.point 16))).exp.re=envelopeExpB16 j
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.FiniteCertificate.envelopeExpB16`, `OAI.AtomicTriangular.FiniteCertificate.envelopePhase01`, `OAI.AtomicTriangular.Interval.RI`, `OAI.AtomicTriangular.Interval.CI.exp`, `OAI.AtomicTriangular.Interval.CI.ofReal`, `OAI.AtomicTriangular.Interval.CI`, `OAI.AtomicTriangular.Interval.RI.mul`, `OAI.AtomicTriangular.Interval.RI.neg` and `OAI.AtomicTriangular.Interval.RI.point` (definitions bundle `OAIQ334E000` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.FiniteCertificate.envelopeExpB16_mem_eu` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Envelope/EnvelopePsiB.lean (declaration OAI.AtomicTriangular.FiniteCertificate.envelopeExpB16_calc)

import Mathlib
import Definitions.hex_f0.hex_c9.Def_OAIQ334E000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma envelopeExpB16_calc_eu (j : Fin 31) : (CI.ofReal (((envelopePhase01 j).re.neg).neg.mul (RI.point 16))).exp.re=envelopeExpB16 j := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
