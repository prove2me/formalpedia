-- Prove2me | Theorems.hex_e7.hex_95.Thm_CondExpCurvatureJump_bell_attainment_g1_pos
-- name    : CondExpCurvatureJump.bell_attainment_g1_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:26:36.839415+00:00
-- url     : https://prove2.me/theorems/e795e586-bb9e-58ed-9545-1db64e33ce83
-- title:
--   Bell attainment g1 pos: Exact positivity of the denominator `G1_2(d, p, a*, b*, c*) > 0` for all `d ≥ 2`:
-- statement:
--   Exact positivity of the denominator `G1_2(d, p, a*, b*, c*) > 0` for all `d ≥ 2`:
--       the scaled linear factor `(d-1)*aNum + d*D = 2*d^2*(d-1)` is strictly positive.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.bell_attainment_g1_pos` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L169-L177

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.bell_attainment_g1_pos (d : Int) (hd : 2 ≤ d) :
    0 < 2 * d * d * (d - 1) := by sorry
