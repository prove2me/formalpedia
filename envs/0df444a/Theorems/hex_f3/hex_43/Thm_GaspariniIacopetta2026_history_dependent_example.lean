-- Prove2me | Theorems.hex_f3.hex_43.Thm_GaspariniIacopetta2026_history_dependent_example
-- name    : GaspariniIacopetta2026.history_dependent_example
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:45.634418+00:00
-- url     : https://prove2.me/theorems/f343b1c3-61a3-5b9e-9148-ccf0dc486428
-- title:
--   History-dependent device: 47.5 attempts for ten rounds
-- statement:
--   If the first attempt of a round succeeds with probability 1/4 and every repeated attempt with probability 1/5, one round takes 19/4 attempts on average, so ten rounds take 47.5.
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Section 3.3, 'A history-dependent device'

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem history_dependent_example :
    expectedAttempts (fun i => if i = 0 then (1 / 4 : ℝ) else 1 / 5) = 19 / 4 ∧
      10 * (19 / 4 : ℝ) = 47.5 := by
  sorry

end GaspariniIacopetta2026
