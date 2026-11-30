-- Prove2me | Theorems.hex_f3.hex_d5.Thm_OAI_ThorpNine_Adaptive_Thorp_Specht_spectral_regimes_q77
-- name    : OAI.ThorpNine.Adaptive.Thorp.Specht.spectral_regimes_q77
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-28T09:54:50.964523+00:00
-- url     : https://prove2.me/theorems/f3d5ac97-14be-4e9b-b4ca-f37a6f5f1c4c
-- title:
--   OAI.ThorpNine.Adaptive.Thorp.Specht.spectral_regimes_q77: intermediate lemma from OpenAI, Optimal logarithmic mixing of the Thorp shuffle (routing densities)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.ThorpNine.main`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Optimal logarithmic mixing of the Thorp shuffle (routing densities)*, OpenAI Math Release, September 26, 2026, result family 238, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.ThorpNine.Adaptive.Thorp.Specht.spectral_regimes` of [lean/OAI/Probability/ThorpRouting/Adaptive/TailShapes.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Probability/ThorpRouting/Adaptive/TailShapes.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.ThorpNine.Adaptive.Thorp.Specht`, with `open scoped BigOperators Classical`, `open Filter UnitaryFinite DimensionEstimates`):
--
--   ```lean
--   theorem spectral_regimes_q77 :
--       ∃ a h : ℝ, 0<a ∧ 0<h ∧ ∀ᶠ d : ℕ in atTop,
--         ∀ (μ : YoungDiagram) (e : Card d ≃ Cell μ), 0<μ.card-μ.rowLen 0 →
--           (μ.colLen 0:ℝ)≤(μ.card:ℝ)/2 →
--           ‖sampleOperator (V := hilbertSpace μ) (relabelledUnitary μ e) (palindromePerm d)‖≤
--             Real.exp (-a*Real.log (Module.finrank ℂ (space μ))) ∧
--           1≤Real.log (Module.finrank ℂ (space μ)) ∧
--           (((1/2:ℝ)*Real.log μ.card≤Real.log (Module.finrank ℂ (space μ)) ∧
--             (μ.card-μ.rowLen 0:ℕ)≤Real.log (Module.finrank ℂ (space μ))) ∨
--             h*(2:ℝ)^d≤Real.log (Module.finrank ℂ (space μ)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.ThorpNine.Adaptive.Thorp.BenesCoins` and `OAI.ThorpNine.Adaptive.Thorp.palindromePerm` (definitions bundle `OAIQ077T000` of this split); `OAI.ThorpNine.Adaptive.Thorp.Card`, `OAI.ThorpNine.Adaptive.Thorp.SwitchIndex`, `OAI.ThorpNine.Adaptive.Thorp.instDecidableEqSwitchIndex`, `OAI.ThorpNine.Adaptive.Thorp.instFintypeSwitchIndex`, `OAI.ThorpNine.Adaptive.Thorp.PermutationHilbert.H`, `OAI.ThorpNine.Adaptive.Thorp.Specht.Cell`, `OAI.ThorpNine.Adaptive.Thorp.Specht.Tabloid`, `OAI.ThorpNine.Adaptive.Thorp.Specht.hilbertSpace`, `OAI.ThorpNine.Adaptive.Thorp.Specht.instFintypeTabloid`, `OAI.ThorpNine.Adaptive.Thorp.Specht.relabelledUnitary`, `OAI.ThorpNine.Adaptive.Thorp.Specht.rowIndex`, `OAI.ThorpNine.Adaptive.Thorp.Specht.space` and `OAI.ThorpNine.Adaptive.Thorp.UnitaryFinite.sampleOperator` (the published bundle `Def_ThorpRouting`).
--
--   **Used by.** The proofs of `OAI.ThorpNine.Adaptive.Thorp.AdaptiveBounds.adaptive_main_q77` and `OAI.ThorpNine.Adaptive.Thorp.Casimir.eventual_level_contraction_q77` of this split import it.
-- source:
--   OpenAI, Optimal logarithmic mixing of the Thorp shuffle (routing densities), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 238; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Routing-densities-and-representation-contraction-for-Thorp-sweeps-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Probability/ThorpRouting/Adaptive/TailShapes.lean (declaration OAI.ThorpNine.Adaptive.Thorp.Specht.spectral_regimes)

import Mathlib
import Definitions.hex_4b.hex_69.Def_ThorpRouting
import Definitions.hex_34.hex_fa.Def_OAIQ077T000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace ThorpNine.Adaptive

namespace Thorp.Specht
open scoped BigOperators Classical
open Filter UnitaryFinite DimensionEstimates

theorem spectral_regimes_q77 :
    ∃ a h : ℝ, 0<a ∧ 0<h ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (μ : YoungDiagram) (e : Card d ≃ Cell μ), 0<μ.card-μ.rowLen 0 →
        (μ.colLen 0:ℝ)≤(μ.card:ℝ)/2 →
        ‖sampleOperator (V := hilbertSpace μ) (relabelledUnitary μ e) (palindromePerm d)‖≤
          Real.exp (-a*Real.log (Module.finrank ℂ (space μ))) ∧
        1≤Real.log (Module.finrank ℂ (space μ)) ∧
        (((1/2:ℝ)*Real.log μ.card≤Real.log (Module.finrank ℂ (space μ)) ∧
          (μ.card-μ.rowLen 0:ℕ)≤Real.log (Module.finrank ℂ (space μ))) ∨
          h*(2:ℝ)^d≤Real.log (Module.finrank ℂ (space μ))) := by
  sorry

end Thorp.Specht

end ThorpNine.Adaptive

end OAI
end
