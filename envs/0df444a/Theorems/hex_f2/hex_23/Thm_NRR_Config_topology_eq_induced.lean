-- Prove2me | Theorems.hex_f2.hex_23.Thm_NRR_Config_topology_eq_induced
-- name    : NRR.Config.topology_eq_induced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:24:36.925694+00:00
-- url     : https://prove2.me/theorems/f2233149-3354-5571-9139-9568901098d0
-- title:
--   Config: topology eq induced
-- statement:
--   The metric topology on `Config n` is definitionally the topology induced by the point map
--   `Config.pts`; equivalently, the subspace topology from `Fin n → E2`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L35-L37
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L35-L37

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR
open NRR
open NRR.Config

theorem NRR.Config.topology_eq_induced (n : ℕ) :
    (inferInstance : TopologicalSpace (Config n)) =
      TopologicalSpace.induced Config.pts inferInstance := by sorry
