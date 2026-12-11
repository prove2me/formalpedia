-- Prove2me | Theorems.hex_ff.hex_df.Thm_CondExpCurvatureJump_fast_mode_monotonicity
-- name    : CondExpCurvatureJump.fast_mode_monotonicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:25:51.470655+00:00
-- url     : https://prove2.me/theorems/ffdfaaff-33d7-5057-8d85-bbc5dd290f06
-- title:
--   Fast mode monotonicity: Fast-mode decoupling monotonicity: adding any fast-mode pair `(g1Z, g2Z)`
-- statement:
--   Fast-mode decoupling monotonicity: adding any fast-mode pair `(g1Z, g2Z)`
--       satisfying `2 * g2Z ≥ g1Z` (i.e. curvature `≥ 1/2`) strictly cannot decrease
--       the curvature ratio below `κ_mix(R) = (1 - R)/(2*(1+R))` whenever `R ≥ 0`.
--       Cleared denominators: `(g2Y + g2Z)/(g1Y + g1Z) ≥ (1 - R)/(2*(1+R))`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.fast_mode_monotonicity` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L50-L67

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.fast_mode_monotonicity (R g1Y g2Y g1Z g2Z : Int)
    (hR : 0 ≤ R) (hg1Z : 0 ≤ g1Z)
    (hY : 2 * (1 + R) * g2Y = (1 - R) * g1Y)
    (hZ : g1Z ≤ 2 * g2Z) :
    (1 - R) * (g1Y + g1Z) ≤ 2 * (1 + R) * (g2Y + g2Z) := by sorry
