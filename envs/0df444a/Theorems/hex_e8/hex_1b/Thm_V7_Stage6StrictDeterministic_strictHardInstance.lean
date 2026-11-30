-- Prove2me | Theorems.hex_e8.hex_1b.Thm_V7_Stage6StrictDeterministic_strictHardInstance
-- name    : V7.Stage6StrictDeterministic.strictHardInstance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:27:51.1979+00:00
-- url     : https://prove2.me/theorems/e81b54cb-180c-46fc-ac9d-edb4fab85e10
-- title:
--   Stage6 Strict Deterministic: strict Hard Instance
-- statement:
--   Full frozen hard-instance package with the exact choices `L=2 eps/H`,
--   `R=2H`, and normalization four.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean#L162-L173
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean#L162-L173

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.strictHardInstance (eps : ℝ) (x0 : StrictPoint) (H : ℝ)
    (heps : 0 < eps) (hH : 0 < H) :
    StrictHardInstance eps x0 H ((2 * eps) / H) (2 * H)
      (hardOracle eps x0 H) (hardMinimizer x0 H) := by sorry
