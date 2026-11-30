-- Prove2me | Theorems.hex_ee.hex_5a.Thm_NRR_Config_continuous_pts
-- name    : NRR.Config.continuous_pts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:20:17.820551+00:00
-- url     : https://prove2.me/theorems/ee5af73b-ab20-55e9-a22d-31acf5fc7b64
-- title:
--   Config: continuous pts
-- statement:
--   The projection `Config.pts` is continuous for the induced topology (the induced-topology
--   domain theorem).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L55-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L55-L56

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR
open NRR
open NRR.Config

theorem NRR.Config.continuous_pts {n : ℕ} : Continuous fun s : Config n => s.pts := by sorry
