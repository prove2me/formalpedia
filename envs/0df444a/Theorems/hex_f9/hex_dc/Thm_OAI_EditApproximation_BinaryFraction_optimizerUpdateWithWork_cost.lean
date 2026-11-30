-- Prove2me | Theorems.hex_f9.hex_dc.Thm_OAI_EditApproximation_BinaryFraction_optimizerUpdateWithWork_cost
-- name    : OAI.EditApproximation.BinaryFraction.optimizerUpdateWithWork_cost
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-17T17:23:07.857936+00:00
-- url     : https://prove2.me/theorems/f9dc5bc3-2352-4074-b260-90f84edcaa0d
-- title:
--   OAI.EditApproximation.BinaryFraction.optimizerUpdateWithWork_cost: intermediate lemma from OpenAI, An Almost-Linear Approximation Scheme for Edit Distance
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.EditApproximation.almostLinearEditDistanceRawBandV3`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An Almost-Linear Approximation Scheme for Edit Distance*, OpenAI Math Release, September 24, 2026, result family 121, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.EditApproximation.BinaryFraction.optimizerUpdateWithWork_cost` of [lean/OAI/Combinatorics/EditApproximation/Binary/BinaryUpdateWork.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Combinatorics/EditApproximation/Binary/BinaryUpdateWork.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.EditApproximation.BinaryFraction`):
--
--   ```lean
--   theorem optimizerUpdateWithWork_cost {d : ℕ} (j K P : ℕ) (hj : j ≤ K)
--       (previous selected : Vector BinaryFraction d)
--       (hp : ∀ i, (previous.get i).width ≤ P) (hs : ∀ i, (selected.get i).width ≤ P) :
--       (optimizerUpdateWithWork j previous selected).2 ≤ optimizerUpdateBitBudget d K P
--   ```
--
--   **Definitions.** The statement is written with `OAI.EditApproximation.BinaryFraction.optimizerUpdateBitBudget` (definitions bundle `OAIQ361V3Ea000` of this split); `OAI.EditApproximation.BinaryFraction` (the published bundle `Def_EditApproxScheme_01`); `OAI.EditApproximation.BinaryFraction.width` (the published bundle `Def_EditApproxScheme_03`); `OAI.EditApproximation.BinaryFraction.optimizerUpdateWithWork` (the published bundle `Def_EditApproxScheme_05`).
--
--   **Used by.** The proof of `OAI.EditApproximation.BinaryFraction.preparedBandActionWithWork_cost` of this split imports it.
-- source:
--   OpenAI, An Almost-Linear Approximation Scheme for Edit Distance, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 121; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-Almost-Linear-Approximation-Scheme-for-Edit-Distance-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Combinatorics/EditApproximation/Binary/BinaryUpdateWork.lean (declaration OAI.EditApproximation.BinaryFraction.optimizerUpdateWithWork_cost)

import Mathlib
import Mathlib.Data.Nat.Size
import Mathlib.Tactic
import Definitions.hex_ec.hex_7e.Def_EditApproxScheme_01
import Definitions.hex_93.hex_24.Def_EditApproxScheme_03
import Definitions.hex_3f.hex_bb.Def_EditApproxScheme_05
import Definitions.hex_ae.hex_1b.Def_OAIQ361V3Ea000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace EditApproximation
namespace BinaryFraction

theorem optimizerUpdateWithWork_cost {d : ℕ} (j K P : ℕ) (hj : j ≤ K)
    (previous selected : Vector BinaryFraction d)
    (hp : ∀ i, (previous.get i).width ≤ P) (hs : ∀ i, (selected.get i).width ≤ P) :
    (optimizerUpdateWithWork j previous selected).2 ≤ optimizerUpdateBitBudget d K P := by
  sorry

end BinaryFraction
end EditApproximation

end OAI
end
