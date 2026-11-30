-- Prove2me | Theorems.hex_dd.hex_71.Thm_OAI_Laughlin_Fock_vectorCreate_adjoint_s50
-- name    : OAI.Laughlin.Fock.vectorCreate_adjoint_s50
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-31T18:44:32.482367+00:00
-- url     : https://prove2.me/theorems/dd71081a-dfb3-4a8f-872e-3253e5c33233
-- title:
--   OAI.Laughlin.Fock.vectorCreate_adjoint_s50: intermediate lemma from OpenAI, A Fock-space inequality and the Laughlin spectral gap
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Laughlin.planar_gap`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A Fock-space inequality and the Laughlin spectral gap*, OpenAI Math Release, September 24, 2026, result family 269, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Laughlin.Fock.vectorCreate_adjoint` of [lean/OAI/Analysis/Laughlin/Exterior/VectorAdjoint.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Laughlin/Exterior/VectorAdjoint.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Laughlin.Fock`, with `open scoped BigOperators Matrix`, `open Rotation`):
--
--   ```lean
--   theorem vectorCreate_adjoint_s50 (Q : ℕ) (v : Orbital Q) (x y : Space Q) :
--       occupationInner Q (ExteriorAlgebra.ι ℂ v*x) y =
--         occupationInner Q x (vectorAnnihilate Q v y)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Laughlin.Fock.occupationInner` (definitions bundle `OAIQ050L006` of this split); `OAI.Laughlin.Fock.vectorAnnihilate` (definitions bundle `OAIQ050L007` of this split); `OAI.Laughlin.Fock.Orbital` and `OAI.Laughlin.Fock.Space` (the published bundle `Def_LaughlinPlanar`).
--
--   **Used by.** The proofs of `OAI.Laughlin.Fock.exteriorRotation_unitary_s50` and `OAI.Laughlin.Fock.occupationInner_scalar_wedge_zero_s50` of this split import it.
-- source:
--   OpenAI, A Fock-space inequality and the Laughlin spectral gap, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 269; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Laughlin/Exterior/VectorAdjoint.lean (declaration OAI.Laughlin.Fock.vectorCreate_adjoint)

import Mathlib
import Definitions.hex_cb.hex_ef.Def_LaughlinPlanar
import Definitions.hex_54.hex_5f.Def_OAIQ050L006
import Definitions.hex_27.hex_d7.Def_OAIQ050L007

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Fock
open scoped BigOperators Matrix
open Rotation

theorem vectorCreate_adjoint_s50 (Q : ℕ) (v : Orbital Q) (x y : Space Q) :
    occupationInner Q (ExteriorAlgebra.ι ℂ v*x) y =
      occupationInner Q x (vectorAnnihilate Q v y) := by
  sorry

end Laughlin.Fock

end OAI
end
