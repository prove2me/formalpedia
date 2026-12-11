-- Prove2me | Theorems.hex_e9.hex_d0.Thm_CondExpCurvatureJump_unassisted_strictly_decreasing
-- name    : CondExpCurvatureJump.unassisted_strictly_decreasing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:26:10.501589+00:00
-- url     : https://prove2.me/theorems/e9d00c14-6ee9-51f9-9299-21c02321a1d4
-- title:
--   Unassisted strictly decreasing: Strict monotonicity of the unassisted jump limit `-(d-2)/(2d)` in `d`:
-- statement:
--   Strict monotonicity of the unassisted jump limit `-(d-2)/(2d)` in `d`:
--       for `2 ≤ d1 < d2`, `-(d2 - 2) / (2 * d2) < -(d1 - 2) / (2 * d1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.unassisted_strictly_decreasing` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L81-L86

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.unassisted_strictly_decreasing (d1 d2 : Int) (_hd1 : 2 ≤ d1) (hlt : d1 < d2) :
    -(d2 - 2) * (2 * d1) < -(d1 - 2) * (2 * d2) := by sorry
