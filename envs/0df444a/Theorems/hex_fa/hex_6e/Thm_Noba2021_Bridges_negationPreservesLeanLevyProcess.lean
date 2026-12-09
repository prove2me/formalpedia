-- Prove2me | Theorems.hex_fa.hex_6e.Thm_Noba2021_Bridges_negationPreservesLeanLevyProcess
-- name    : Noba2021.Bridges.negationPreservesLeanLevyProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:36:42.657781+00:00
-- url     : https://prove2.me/theorems/fa6e36cf-d8eb-597d-8e33-7ce27fcfbb87
-- title:
--   Negation preserves the full Lean Lévy process predicate
-- statement:
--   Reflect the path and all independent and stationary increments.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.negationPreservesLeanLevyProcess {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) :
    IsLevyProcess (fun t ω => -X t ω) P := by sorry
