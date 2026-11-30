-- Prove2me | Theorems.hex_fb.hex_4a.Thm_NRR_EMP_weightSum_zero
-- name    : NRR.EMP.weightSum_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:52:40.21502+00:00
-- url     : https://prove2.me/theorems/fb4af1ef-8f7b-4b18-bfaa-3738283a3718
-- title:
--   EMP: weight Sum zero
-- statement:
--   The all‑zero weight has zero total.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L63-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L63-L65

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.weightSum_zero :
    EMP.weightSum (fun _ : Fin n => 0) = 0 := by sorry
