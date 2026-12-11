-- Prove2me | Theorems.hex_e0.hex_f7.Thm_CondExpCurvatureJump_cm_scaling_exact
-- name    : CondExpCurvatureJump.cm_scaling_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:27:30.033125+00:00
-- url     : https://prove2.me/theorems/e0f7667c-d99b-597c-bf81-755f12b5181f
-- title:
--   Cm scaling exact: Exact cleared-denominator arithmetic consistency of the `L = 173239488000` scalings
-- statement:
--   Exact cleared-denominator arithmetic consistency of the `L = 173239488000` scalings.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.cm_scaling_exact` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L311-L318

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.cm_scaling_exact :
    (36091560 * 4800 = (173239488000 : Int)) ∧
    (974472120 * 1600 = 9 * (173239488000 : Int)) ∧
    (40782565 * 7718400 = 1817 * (173239488000 : Int)) ∧
    (241181910 * 28729600 = 39997 * (173239488000 : Int)) ∧
    (240964227 * 287296000 = 399609 * (173239488000 : Int)) := by sorry
