-- Prove2me | Theorems.hex_e9.hex_14.Thm_NRR_EMP_VariableBody_WeightBox_ext
-- name    : NRR.EMP.VariableBody.WeightBox.ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:40.290397+00:00
-- url     : https://prove2.me/theorems/e9142e37-c4c1-5322-947a-197b0cb65f6e
-- title:
--   Weight Box: ext
-- statement:
--   Extensionality for the weight box: elements are equal when their coordinate vectors agree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBox.lean#L73-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBox.lean#L73-L76

import Mathlib
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
open NRR.EMP.VariableBody.WeightBox
variable {n : ℕ} {M : ℝ}

theorem NRR.EMP.VariableBody.WeightBox.ext {u v : WeightBox n M}
    (h : (u : Fin n → ℝ) = (v : Fin n → ℝ)) :
    u = v := by sorry
