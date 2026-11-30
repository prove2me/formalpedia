-- Prove2me | Theorems.hex_de.hex_8a.Thm_OAI_KaplanskyConsequences_simple_stablyFinite_traceless_exists
-- name    : OAI.KaplanskyConsequences.simple_stablyFinite_traceless_exists
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-26T15:26:09.979051+00:00
-- url     : https://prove2.me/theorems/de8a8cee-851f-4cad-b79a-9ea625b214e3
-- title:
--   OAI.KaplanskyConsequences.simple_stablyFinite_traceless_exists: intermediate lemma from OpenAI, A counterexample to Kaplansky's quasitrace conjecture and failure of tensor-product stable finiteness
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.KaplanskyConsequences.stable_finiteness_bundle`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A counterexample to Kaplansky's quasitrace conjecture and failure of tensor-product stable finiteness*, OpenAI Math Release, September 23, 2026, result family 294, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.KaplanskyConsequences.simple_stablyFinite_traceless_exists` of [lean/OAI/Analysis/Kaplansky/Kaplansky/StableFiniteness/SimpleAmbient.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Kaplansky/Kaplansky/StableFiniteness/SimpleAmbient.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.KaplanskyConsequences`, with `open Filter Topology`, `open Kaplansky`):
--
--   ```lean
--   theorem simple_stablyFinite_traceless_exists :
--       ∃ (M : Type) (inst : CStarAlgebra M),
--         letI := inst
--         Nontrivial M ∧ CStarSimple M ∧ StablyFinite M ∧ IsEmpty (TracialState M)
--   ```
--
--   **Definitions.** The statement is written with `OAI.KaplanskyConsequences.CStarSimple`, `OAI.KaplanskyConsequences.StablyFinite` and `OAI.KaplanskyConsequences.TracialState` (the published bundle `Def_KaplanskyStableFiniteness`).
--
--   **Used by.** The proof of `OAI.KaplanskyConsequences.simple_stable_tensor_counterexample_exists` of this split imports it.
-- source:
--   OpenAI, A counterexample to Kaplansky's quasitrace conjecture and failure of tensor-product stable finiteness, OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 294; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-counterexample-to-Kaplanskys-quasitrace-conjecture-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Kaplansky/Kaplansky/StableFiniteness/SimpleAmbient.lean (declaration OAI.KaplanskyConsequences.simple_stablyFinite_traceless_exists)

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_6d.hex_8f.Def_KaplanskyStableFiniteness

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace KaplanskyConsequences

open Filter Topology
open Kaplansky
attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

universe u

theorem simple_stablyFinite_traceless_exists :
    ∃ (M : Type) (inst : CStarAlgebra M),
      letI := inst
      Nontrivial M ∧ CStarSimple M ∧ StablyFinite M ∧ IsEmpty (TracialState M) := by
  sorry

end KaplanskyConsequences

end

end OAI
end
